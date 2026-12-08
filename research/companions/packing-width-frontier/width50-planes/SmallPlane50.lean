import Rows50
import PlaneOccupancy50

namespace SmallPlane50
noncomputable section
open B_85b3c2ad56893e48b93cf8960bc73f7160acd4b0ee2f1ffe647236004d304914
open B_f92aa205b2ad56460959617f60433002950fe2b1d4d67c73f8a3565669296299.CubicPacking
open Apolar Polynomial Module LinearMap Packing37 ExactBlocks BlockCapacity NineQuintics RelativeCuts DivisorAmbient
open BoundaryBlocks BoundaryReaders BoundaryCuts BoundarySlots CountProfiles AssignedReaders50
open PlaceMaskModel (Site slots)
open FourQuinticCubic (Space)
open BinaryPlaneBasis (word)
open PlaneWords49 (points bits)
open PlaneWords50 (eligible permitted)

open ProfileReduction50 (retained)
open PlaneOccupancy50 (large)
open PlaneWords50 (test fivePlane sevenPlane)
def param (i : Fin 17) := total (retained i) CountProfiles.weight-87
def Small (i : Fin 17) := total (retained i) (fun j => j.val+1)=39
instance (i : Fin 17) : Decidable (Small i) := by unfold Small; infer_instance

theorem sizes : ∀ i : Fin 17,Small i →
    (param i=5 ∨ param i=6 ∨ param i=7) ∧ total (retained i) CountProfiles.weight=85+param i+2 ∧
    param i<total (retained i) (fun _ => 1) ∧ ∀ j : Fin 15,0<retained i j → CountProfiles.weight j≤21 := by decide +kernel

theorem shapes {i : Fin 17} {x y z : Nat} (small : Small i)
    (ok : permitted (eligible (param i) x y z) (retained i 0) (retained i 1) (total (retained i) large)=true)
    (no : test (param i) x y z=false) :
    (i=0 ∧ param i=5 ∧ fivePlane x y z=true) ∨
    (param i=7 ∧ retained i 0=3 ∧ sevenPlane x y z=true) := by
  fin_cases i
  · have deg : param 0=5 := by decide +kernel
    have cub : retained 0 0=0 := by decide +kernel
    have quin : retained 0 1=4 := by decide +kernel
    have high : total (retained 0) large=1 := by decide +kernel
    change permitted (eligible (param 0) x y z) (retained 0 0) (retained 0 1) (total (retained 0) large)=true at ok
    change test (param 0) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    apply Or.inl
    refine ⟨rfl,deg,?_⟩
    cases h : fivePlane x y z
    · simp [PlaneWords50.test,ok,h] at no
    · rfl
  · have deg : param 1=5 := by decide +kernel
    have cub : retained 1 0=0 := by decide +kernel
    have quin : retained 1 1=5 := by decide +kernel
    have high : total (retained 1) large=2 := by decide +kernel
    change permitted (eligible (param 1) x y z) (retained 1 0) (retained 1 1) (total (retained 1) large)=true at ok
    change test (param 1) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 2=5 := by decide +kernel
    have cub : retained 2 0=0 := by decide +kernel
    have quin : retained 2 1=5 := by decide +kernel
    have high : total (retained 2) large=1 := by decide +kernel
    change permitted (eligible (param 2) x y z) (retained 2 0) (retained 2 1) (total (retained 2) large)=true at ok
    change test (param 2) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 3=6 := by decide +kernel
    have cub : retained 3 0=0 := by decide +kernel
    have quin : retained 3 1=6 := by decide +kernel
    have high : total (retained 3) large=0 := by decide +kernel
    change permitted (eligible (param 3) x y z) (retained 3 0) (retained 3 1) (total (retained 3) large)=true at ok
    change test (param 3) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 4=6 := by decide +kernel
    have cub : retained 4 0=0 := by decide +kernel
    have quin : retained 4 1=7 := by decide +kernel
    have high : total (retained 4) large=1 := by decide +kernel
    change permitted (eligible (param 4) x y z) (retained 4 0) (retained 4 1) (total (retained 4) large)=true at ok
    change test (param 4) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · exact ((by decide +kernel : ¬Small 5) small).elim
  · exact ((by decide +kernel : ¬Small 6) small).elim
  · exact ((by decide +kernel : ¬Small 7) small).elim
  · have deg : param 8=5 := by decide +kernel
    have cub : retained 8 0=1 := by decide +kernel
    have quin : retained 8 1=3 := by decide +kernel
    have high : total (retained 8) large=2 := by decide +kernel
    change permitted (eligible (param 8) x y z) (retained 8 0) (retained 8 1) (total (retained 8) large)=true at ok
    change test (param 8) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 9=5 := by decide +kernel
    have cub : retained 9 0=1 := by decide +kernel
    have quin : retained 9 1=4 := by decide +kernel
    have high : total (retained 9) large=3 := by decide +kernel
    change permitted (eligible (param 9) x y z) (retained 9 0) (retained 9 1) (total (retained 9) large)=true at ok
    change test (param 9) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 10=5 := by decide +kernel
    have cub : retained 10 0=1 := by decide +kernel
    have quin : retained 10 1=4 := by decide +kernel
    have high : total (retained 10) large=2 := by decide +kernel
    change permitted (eligible (param 10) x y z) (retained 10 0) (retained 10 1) (total (retained 10) large)=true at ok
    change test (param 10) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 11=5 := by decide +kernel
    have cub : retained 11 0=1 := by decide +kernel
    have quin : retained 11 1=4 := by decide +kernel
    have high : total (retained 11) large=1 := by decide +kernel
    change permitted (eligible (param 11) x y z) (retained 11 0) (retained 11 1) (total (retained 11) large)=true at ok
    change test (param 11) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 12=6 := by decide +kernel
    have cub : retained 12 0=2 := by decide +kernel
    have quin : retained 12 1=4 := by decide +kernel
    have high : total (retained 12) large=2 := by decide +kernel
    change permitted (eligible (param 12) x y z) (retained 12 0) (retained 12 1) (total (retained 12) large)=true at ok
    change test (param 12) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 13=6 := by decide +kernel
    have cub : retained 13 0=2 := by decide +kernel
    have quin : retained 13 1=4 := by decide +kernel
    have high : total (retained 13) large=1 := by decide +kernel
    change permitted (eligible (param 13) x y z) (retained 13 0) (retained 13 1) (total (retained 13) large)=true at ok
    change test (param 13) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 14=6 := by decide +kernel
    have cub : retained 14 0=3 := by decide +kernel
    have quin : retained 14 1=3 := by decide +kernel
    have high : total (retained 14) large=3 := by decide +kernel
    change permitted (eligible (param 14) x y z) (retained 14 0) (retained 14 1) (total (retained 14) large)=true at ok
    change test (param 14) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 15=6 := by decide +kernel
    have cub : retained 15 0=3 := by decide +kernel
    have quin : retained 15 1=3 := by decide +kernel
    have high : total (retained 15) large=2 := by decide +kernel
    change permitted (eligible (param 15) x y z) (retained 15 0) (retained 15 1) (total (retained 15) large)=true at ok
    change test (param 15) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    simp [PlaneWords50.test,ok] at no
  · have deg : param 16=7 := by decide +kernel
    have cub : retained 16 0=3 := by decide +kernel
    have quin : retained 16 1=4 := by decide +kernel
    have high : total (retained 16) large=1 := by decide +kernel
    change permitted (eligible (param 16) x y z) (retained 16 0) (retained 16 1) (total (retained 16) large)=true at ok
    change test (param 16) x y z=false at no
    rw [deg,cub,quin,high] at ok
    rw [deg] at no
    apply Or.inr
    refine ⟨deg,cub,?_⟩
    cases h : sevenPlane x y z
    · simp [PlaneWords50.test,ok,h] at no
    · rfl

end
end SmallPlane50
