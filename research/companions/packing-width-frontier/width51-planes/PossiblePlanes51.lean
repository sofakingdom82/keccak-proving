import Rows51
import PlaneOccupancy51
import FinitePlanes51
namespace PossiblePlanes51
noncomputable section
open CountProfiles
open ProfileReduction51 (retained)
open PlaneOccupancy51 (large)
open PlaneWords50 (permitted eligible)
def param (i : Fin 36) := total (retained i) CountProfiles.weight-89
def Small (i : Fin 36) := total (retained i) (fun j => j.val+1)=40
instance (i : Fin 36) : Decidable (Small i) := by unfold Small; infer_instance
theorem sizes : ∀ i : Fin 36,Small i →
    (param i=2 ∨ param i=5 ∨ param i=6 ∨ param i=7 ∨ param i=8) ∧
    total (retained i) CountProfiles.weight=87+param i+2 ∧
    param i<total (retained i) (fun _ => 1) ∧ ∀ j : Fin 16,0<retained i j → CountProfiles.weight j≤21 := by decide +kernel
def Found (i : Fin 36) (a b c : Nat) : Prop :=
  (i=1 ∧ FrontierPlane51.p5_0_4_2 a b c=true) ∨
  (i=2 ∧ FrontierPlane51.p5_0_4_1 a b c=true) ∨
  (i=7 ∧ FrontierPlane51.p6_0_6_1 a b c=true) ∨
  (i=13 ∧ FrontierPlane51.p5_1_3_3 a b c=true) ∨
  (i=26 ∧ FrontierPlane51.p6_3_2_3 a b c=true)

theorem remaining {i : Fin 36} {a b c : Nat} (sm : Small i) (deg : param i=5 ∨ param i=6)
    (ok : permitted (eligible (param i) a b c) (retained i 0) (retained i 1) (total (retained i) large)=true)
    (no : FrontierPlane51.test (param i) a b c=false) : Found i a b c := by
  fin_cases i
  · exact ((by decide +kernel : ¬(Small 0 ∧ (param 0=5 ∨ param 0=6))) ⟨sm,deg⟩).elim
  · have dm : param 1=5 := by decide +kernel
    have nc : retained 1 0=0 := by decide +kernel
    have nq : retained 1 1=4 := by decide +kernel
    have nh : total (retained 1) large=2 := by decide +kernel
    change permitted (eligible (param 1) a b c) (retained 1 0) (retained 1 1) (total (retained 1) large)=true at ok
    change FrontierPlane51.test (param 1) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    cases h : FrontierPlane51.p5_0_4_2 a b c
    · simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok,h] at no
    · simpa [Found] using h
  · have dm : param 2=5 := by decide +kernel
    have nc : retained 2 0=0 := by decide +kernel
    have nq : retained 2 1=4 := by decide +kernel
    have nh : total (retained 2) large=1 := by decide +kernel
    change permitted (eligible (param 2) a b c) (retained 2 0) (retained 2 1) (total (retained 2) large)=true at ok
    change FrontierPlane51.test (param 2) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    cases h : FrontierPlane51.p5_0_4_1 a b c
    · simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok,h] at no
    · simpa [Found] using h
  · have dm : param 3=5 := by decide +kernel
    have nc : retained 3 0=0 := by decide +kernel
    have nq : retained 3 1=5 := by decide +kernel
    have nh : total (retained 3) large=3 := by decide +kernel
    change permitted (eligible (param 3) a b c) (retained 3 0) (retained 3 1) (total (retained 3) large)=true at ok
    change FrontierPlane51.test (param 3) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 4=5 := by decide +kernel
    have nc : retained 4 0=0 := by decide +kernel
    have nq : retained 4 1=5 := by decide +kernel
    have nh : total (retained 4) large=2 := by decide +kernel
    change permitted (eligible (param 4) a b c) (retained 4 0) (retained 4 1) (total (retained 4) large)=true at ok
    change FrontierPlane51.test (param 4) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 5=5 := by decide +kernel
    have nc : retained 5 0=0 := by decide +kernel
    have nq : retained 5 1=5 := by decide +kernel
    have nh : total (retained 5) large=1 := by decide +kernel
    change permitted (eligible (param 5) a b c) (retained 5 0) (retained 5 1) (total (retained 5) large)=true at ok
    change FrontierPlane51.test (param 5) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 6=6 := by decide +kernel
    have nc : retained 6 0=0 := by decide +kernel
    have nq : retained 6 1=5 := by decide +kernel
    have nh : total (retained 6) large=0 := by decide +kernel
    change permitted (eligible (param 6) a b c) (retained 6 0) (retained 6 1) (total (retained 6) large)=true at ok
    change FrontierPlane51.test (param 6) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 7=6 := by decide +kernel
    have nc : retained 7 0=0 := by decide +kernel
    have nq : retained 7 1=6 := by decide +kernel
    have nh : total (retained 7) large=1 := by decide +kernel
    change permitted (eligible (param 7) a b c) (retained 7 0) (retained 7 1) (total (retained 7) large)=true at ok
    change FrontierPlane51.test (param 7) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    cases h : FrontierPlane51.p6_0_6_1 a b c
    · simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok,h] at no
    · simpa [Found] using h
  · have dm : param 8=6 := by decide +kernel
    have nc : retained 8 0=0 := by decide +kernel
    have nq : retained 8 1=7 := by decide +kernel
    have nh : total (retained 8) large=2 := by decide +kernel
    change permitted (eligible (param 8) a b c) (retained 8 0) (retained 8 1) (total (retained 8) large)=true at ok
    change FrontierPlane51.test (param 8) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 9=6 := by decide +kernel
    have nc : retained 9 0=0 := by decide +kernel
    have nq : retained 9 1=7 := by decide +kernel
    have nh : total (retained 9) large=1 := by decide +kernel
    change permitted (eligible (param 9) a b c) (retained 9 0) (retained 9 1) (total (retained 9) large)=true at ok
    change FrontierPlane51.test (param 9) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · exact ((by decide +kernel : ¬(Small 10 ∧ (param 10=5 ∨ param 10=6))) ⟨sm,deg⟩).elim
  · exact ((by decide +kernel : ¬(Small 11 ∧ (param 11=5 ∨ param 11=6))) ⟨sm,deg⟩).elim
  · exact ((by decide +kernel : ¬(Small 12 ∧ (param 12=5 ∨ param 12=6))) ⟨sm,deg⟩).elim
  · have dm : param 13=5 := by decide +kernel
    have nc : retained 13 0=1 := by decide +kernel
    have nq : retained 13 1=3 := by decide +kernel
    have nh : total (retained 13) large=3 := by decide +kernel
    change permitted (eligible (param 13) a b c) (retained 13 0) (retained 13 1) (total (retained 13) large)=true at ok
    change FrontierPlane51.test (param 13) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    cases h : FrontierPlane51.p5_1_3_3 a b c
    · simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok,h] at no
    · simpa [Found] using h
  · have dm : param 14=5 := by decide +kernel
    have nc : retained 14 0=1 := by decide +kernel
    have nq : retained 14 1=3 := by decide +kernel
    have nh : total (retained 14) large=2 := by decide +kernel
    change permitted (eligible (param 14) a b c) (retained 14 0) (retained 14 1) (total (retained 14) large)=true at ok
    change FrontierPlane51.test (param 14) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 15=5 := by decide +kernel
    have nc : retained 15 0=1 := by decide +kernel
    have nq : retained 15 1=4 := by decide +kernel
    have nh : total (retained 15) large=4 := by decide +kernel
    change permitted (eligible (param 15) a b c) (retained 15 0) (retained 15 1) (total (retained 15) large)=true at ok
    change FrontierPlane51.test (param 15) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 16=5 := by decide +kernel
    have nc : retained 16 0=1 := by decide +kernel
    have nq : retained 16 1=4 := by decide +kernel
    have nh : total (retained 16) large=3 := by decide +kernel
    change permitted (eligible (param 16) a b c) (retained 16 0) (retained 16 1) (total (retained 16) large)=true at ok
    change FrontierPlane51.test (param 16) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 17=5 := by decide +kernel
    have nc : retained 17 0=1 := by decide +kernel
    have nq : retained 17 1=4 := by decide +kernel
    have nh : total (retained 17) large=2 := by decide +kernel
    change permitted (eligible (param 17) a b c) (retained 17 0) (retained 17 1) (total (retained 17) large)=true at ok
    change FrontierPlane51.test (param 17) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 18=5 := by decide +kernel
    have nc : retained 18 0=1 := by decide +kernel
    have nq : retained 18 1=4 := by decide +kernel
    have nh : total (retained 18) large=2 := by decide +kernel
    change permitted (eligible (param 18) a b c) (retained 18 0) (retained 18 1) (total (retained 18) large)=true at ok
    change FrontierPlane51.test (param 18) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 19=5 := by decide +kernel
    have nc : retained 19 0=1 := by decide +kernel
    have nq : retained 19 1=4 := by decide +kernel
    have nh : total (retained 19) large=1 := by decide +kernel
    change permitted (eligible (param 19) a b c) (retained 19 0) (retained 19 1) (total (retained 19) large)=true at ok
    change FrontierPlane51.test (param 19) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 20=6 := by decide +kernel
    have nc : retained 20 0=1 := by decide +kernel
    have nq : retained 20 1=4 := by decide +kernel
    have nh : total (retained 20) large=1 := by decide +kernel
    change permitted (eligible (param 20) a b c) (retained 20 0) (retained 20 1) (total (retained 20) large)=true at ok
    change FrontierPlane51.test (param 20) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 21=6 := by decide +kernel
    have nc : retained 21 0=2 := by decide +kernel
    have nq : retained 21 1=3 := by decide +kernel
    have nh : total (retained 21) large=2 := by decide +kernel
    change permitted (eligible (param 21) a b c) (retained 21 0) (retained 21 1) (total (retained 21) large)=true at ok
    change FrontierPlane51.test (param 21) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 22=6 := by decide +kernel
    have nc : retained 22 0=2 := by decide +kernel
    have nq : retained 22 1=4 := by decide +kernel
    have nh : total (retained 22) large=3 := by decide +kernel
    change permitted (eligible (param 22) a b c) (retained 22 0) (retained 22 1) (total (retained 22) large)=true at ok
    change FrontierPlane51.test (param 22) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 23=6 := by decide +kernel
    have nc : retained 23 0=2 := by decide +kernel
    have nq : retained 23 1=4 := by decide +kernel
    have nh : total (retained 23) large=2 := by decide +kernel
    change permitted (eligible (param 23) a b c) (retained 23 0) (retained 23 1) (total (retained 23) large)=true at ok
    change FrontierPlane51.test (param 23) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 24=6 := by decide +kernel
    have nc : retained 24 0=2 := by decide +kernel
    have nq : retained 24 1=4 := by decide +kernel
    have nh : total (retained 24) large=1 := by decide +kernel
    change permitted (eligible (param 24) a b c) (retained 24 0) (retained 24 1) (total (retained 24) large)=true at ok
    change FrontierPlane51.test (param 24) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · exact ((by decide +kernel : ¬(Small 25 ∧ (param 25=5 ∨ param 25=6))) ⟨sm,deg⟩).elim
  · have dm : param 26=6 := by decide +kernel
    have nc : retained 26 0=3 := by decide +kernel
    have nq : retained 26 1=2 := by decide +kernel
    have nh : total (retained 26) large=3 := by decide +kernel
    change permitted (eligible (param 26) a b c) (retained 26 0) (retained 26 1) (total (retained 26) large)=true at ok
    change FrontierPlane51.test (param 26) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    cases h : FrontierPlane51.p6_3_2_3 a b c
    · simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok,h] at no
    · simpa [Found] using h
  · have dm : param 27=6 := by decide +kernel
    have nc : retained 27 0=3 := by decide +kernel
    have nq : retained 27 1=3 := by decide +kernel
    have nh : total (retained 27) large=4 := by decide +kernel
    change permitted (eligible (param 27) a b c) (retained 27 0) (retained 27 1) (total (retained 27) large)=true at ok
    change FrontierPlane51.test (param 27) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 28=6 := by decide +kernel
    have nc : retained 28 0=3 := by decide +kernel
    have nq : retained 28 1=3 := by decide +kernel
    have nh : total (retained 28) large=3 := by decide +kernel
    change permitted (eligible (param 28) a b c) (retained 28 0) (retained 28 1) (total (retained 28) large)=true at ok
    change FrontierPlane51.test (param 28) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 29=6 := by decide +kernel
    have nc : retained 29 0=3 := by decide +kernel
    have nq : retained 29 1=3 := by decide +kernel
    have nh : total (retained 29) large=2 := by decide +kernel
    change permitted (eligible (param 29) a b c) (retained 29 0) (retained 29 1) (total (retained 29) large)=true at ok
    change FrontierPlane51.test (param 29) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · have dm : param 30=6 := by decide +kernel
    have nc : retained 30 0=3 := by decide +kernel
    have nq : retained 30 1=3 := by decide +kernel
    have nh : total (retained 30) large=2 := by decide +kernel
    change permitted (eligible (param 30) a b c) (retained 30 0) (retained 30 1) (total (retained 30) large)=true at ok
    change FrontierPlane51.test (param 30) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · exact ((by decide +kernel : ¬(Small 31 ∧ (param 31=5 ∨ param 31=6))) ⟨sm,deg⟩).elim
  · exact ((by decide +kernel : ¬(Small 32 ∧ (param 32=5 ∨ param 32=6))) ⟨sm,deg⟩).elim
  · exact ((by decide +kernel : ¬(Small 33 ∧ (param 33=5 ∨ param 33=6))) ⟨sm,deg⟩).elim
  · have dm : param 34=6 := by decide +kernel
    have nc : retained 34 0=4 := by decide +kernel
    have nq : retained 34 1=1 := by decide +kernel
    have nh : total (retained 34) large=4 := by decide +kernel
    change permitted (eligible (param 34) a b c) (retained 34 0) (retained 34 1) (total (retained 34) large)=true at ok
    change FrontierPlane51.test (param 34) a b c=false at no
    rw [dm,nc,nq,nh] at ok
    rw [dm] at no
    simp [FrontierPlane51.test,FrontierPlane51.equivalent,ok] at no
  · exact ((by decide +kernel : ¬(Small 35 ∧ (param 35=5 ∨ param 35=6))) ⟨sm,deg⟩).elim
#print axioms remaining
end
end PossiblePlanes51
