import DiagonalWitness

namespace Grid62
noncomputable section
open CountProfiles DiagonalWitness
structure Certificate where
  p : Profile 4
  e : Evidence 4
  ok : Valid 62 107 p e

def r0 : Certificate := ⟨![0,4,14,0],.weighted 4,by decide +kernel⟩
def r1 : Certificate := ⟨![0,1,16,0],.weighted 4,by decide +kernel⟩
def r2 : Certificate := ⟨![0,0,9,5],.cut,by decide +kernel⟩
def r3 : Certificate := ⟨![0,0,1,11],.cut,by decide +kernel⟩
def r4 : Certificate := ⟨![0,0,5,8],.cut,by decide +kernel⟩
def r5 : Certificate := ⟨![0,4,1,9],.cut,by decide +kernel⟩
def r6 : Certificate := ⟨![0,7,12,0],.weighted 4,by decide +kernel⟩
def r7 : Certificate := ⟨![0,0,14,2],.lift 3 1 ![0,0,14,0],by decide +kernel⟩
def r8 : Certificate := ⟨![0,1,7,6],.cut,by decide +kernel⟩
def r9 : Certificate := ⟨![0,1,3,9],.cut,by decide +kernel⟩
def r10 : Certificate := ⟨![1,3,0,10],.cut,by decide +kernel⟩
def r11 : Certificate := ⟨![0,2,5,7],.cut,by decide +kernel⟩
def r12 : Certificate := ⟨![0,3,3,8],.cut,by decide +kernel⟩
def r13 : Certificate := ⟨![0,1,12,3],.lift 3 1 ![0,0,12,0],by decide +kernel⟩
def r14 : Certificate := ⟨![0,0,0,12],.cut,by decide +kernel⟩
def r15 : Certificate := ⟨![0,2,14,1],.weighted 4,by decide +kernel⟩
def r16 : Certificate := ⟨![1,5,6,5],.mirror 3 ![1,5,6,5],by decide +kernel⟩
def r17 : Certificate := ⟨![1,5,10,2],.mirror 3 ![1,5,10,2],by decide +kernel⟩
def r18 : Certificate := ⟨![1,6,4,6],.mirror 3 ![1,6,4,6],by decide +kernel⟩
def r19 : Certificate := ⟨![1,6,8,3],.mirror 3 ![1,6,8,3],by decide +kernel⟩
def r20 : Certificate := ⟨![1,0,2,10],.cut,by decide +kernel⟩
def r21 : Certificate := ⟨![0,7,1,8],.lift 2 1 ![0,7,0,0],by decide +kernel⟩
def r22 : Certificate := ⟨![1,0,11,4],.mirror 4 ![1,0,11,4],by decide +kernel⟩
def r23 : Certificate := ⟨![0,3,12,2],.weighted 4,by decide +kernel⟩
def r24 : Certificate := ⟨![0,6,3,7],.lift 2 1 ![0,6,0,0],by decide +kernel⟩
def r25 : Certificate := ⟨![4,2,8,4],.mirror 2 ![4,2,8,4],by decide +kernel⟩
def r26 : Certificate := ⟨![0,8,7,3],.mirror 3 ![0,8,7,3],by decide +kernel⟩
def r27 : Certificate := ⟨![0,8,10,1],.weighted 4,by decide +kernel⟩
def r28 : Certificate := ⟨![1,0,6,7],.cut,by decide +kernel⟩
def r29 : Certificate := ⟨![1,0,15,1],.weighted 4,by decide +kernel⟩
def r30 : Certificate := ⟨![1,5,13,0],.weighted 4,by decide +kernel⟩
def r31 : Certificate := ⟨![1,7,6,4],.mirror 3 ![1,7,6,4],by decide +kernel⟩
def r32 : Certificate := ⟨![2,4,12,1],.weighted 4,by decide +kernel⟩
def r33 : Certificate := ⟨![0,4,10,3],.weighted 4,by decide +kernel⟩
def r34 : Certificate := ⟨![0,7,0,9],.mirror 4 ![0,7,0,9],by decide +kernel⟩
def r35 : Certificate := ⟨![0,8,3,6],.mirror 3 ![0,8,3,6],by decide +kernel⟩
def r36 : Certificate := ⟨![4,0,12,2],.mirror 2 ![4,0,12,2],by decide +kernel⟩
def r37 : Certificate := ⟨![4,4,4,6],.mirror 2 ![4,4,4,6],by decide +kernel⟩
def r38 : Certificate := ⟨![0,5,8,4],.weighted 4,by decide +kernel⟩
def r39 : Certificate := ⟨![1,6,11,1],.weighted 4,by decide +kernel⟩
def r40 : Certificate := ⟨![1,8,4,5],.mirror 3 ![1,8,4,5],by decide +kernel⟩
def r41 : Certificate := ⟨![1,8,8,2],.mirror 3 ![0,8,8,2],by decide +kernel⟩
def r42 : Certificate := ⟨![4,1,10,3],.mirror 2 ![4,1,10,3],by decide +kernel⟩
def r43 : Certificate := ⟨![0,2,10,4],.mirror 4 ![0,2,10,4],by decide +kernel⟩
def r44 : Certificate := ⟨![0,8,2,7],.weighted 4,by decide +kernel⟩
def r45 : Certificate := ⟨![0,8,11,0],.mirror 3 ![0,8,11,0],by decide +kernel⟩
def r46 : Certificate := ⟨![1,5,2,8],.mirror 3 ![1,5,2,8],by decide +kernel⟩
def r47 : Certificate := ⟨![4,3,6,5],.mirror 2 ![4,3,6,5],by decide +kernel⟩
def r48 : Certificate := ⟨![0,3,8,5],.mirror 4 ![0,3,8,5],by decide +kernel⟩
def r49 : Certificate := ⟨![0,9,5,4],.mirror 3 ![0,9,5,4],by decide +kernel⟩
def r50 : Certificate := ⟨![2,5,7,4],.mirror 3 ![1,5,7,4],by decide +kernel⟩
def r51 : Certificate := ⟨![3,3,11,2],.weighted 4,by decide +kernel⟩
def r52 : Certificate := ⟨![3,4,9,3],.weighted 4,by decide +kernel⟩
def r53 : Certificate := ⟨![0,2,0,11],.cut,by decide +kernel⟩
def r54 : Certificate := ⟨![0,4,6,6],.mirror 4 ![0,4,6,6],by decide +kernel⟩
def r55 : Certificate := ⟨![1,2,15,0],.weighted 4,by decide +kernel⟩
def r56 : Certificate := ⟨![2,6,5,5],.mirror 3 ![1,6,5,5],by decide +kernel⟩
def r57 : Certificate := ⟨![4,0,4,8],.weighted 2,by decide +kernel⟩
def r58 : Certificate := ⟨![0,9,0,8],.weighted 4,by decide +kernel⟩
def r59 : Certificate := ⟨![0,9,9,1],.mirror 3 ![0,9,9,1],by decide +kernel⟩
def r60 : Certificate := ⟨![1,2,2,9],.cut,by decide +kernel⟩
def r61 : Certificate := ⟨![1,2,11,3],.weighted 4,by decide +kernel⟩
def r62 : Certificate := ⟨![1,3,9,4],.weighted 4,by decide +kernel⟩
def r63 : Certificate := ⟨![1,3,13,1],.weighted 4,by decide +kernel⟩
def r64 : Certificate := ⟨![2,5,3,7],.weighted 3,by decide +kernel⟩
def r65 : Certificate := ⟨![3,5,0,9],.weighted 3,by decide +kernel⟩
def r66 : Certificate := ⟨![3,6,9,2],.weighted 4,by decide +kernel⟩
def r67 : Certificate := ⟨![0,0,13,3],.weighted 5,by decide +kernel⟩
def r68 : Certificate := ⟨![0,2,1,10],.cut,by decide +kernel⟩
def r69 : Certificate := ⟨![0,2,13,2],.weighted 5,by decide +kernel⟩
def r70 : Certificate := ⟨![0,5,12,1],.weighted 4,by decide +kernel⟩
def r71 : Certificate := ⟨![0,6,6,5],.weighted 4,by decide +kernel⟩
def r72 : Certificate := ⟨![0,9,1,7],.weighted 3,by decide +kernel⟩
def r73 : Certificate := ⟨![2,6,12,0],.weighted 4,by decide +kernel⟩
def r74 : Certificate := ⟨![3,0,8,6],.weighted 5,by decide +kernel⟩
def r75 : Certificate := ⟨![3,6,2,7],.weighted 3,by decide +kernel⟩
def r76 : Certificate := ⟨![0,0,4,9],.cut,by decide +kernel⟩
def r77 : Certificate := ⟨![0,0,17,0],.weighted 5,by decide +kernel⟩
def r78 : Certificate := ⟨![0,5,11,2],.weighted 5,by decide +kernel⟩
def r79 : Certificate := ⟨![0,6,5,6],.weighted 5,by decide +kernel⟩
def r80 : Certificate := ⟨![0,6,9,3],.weighted 5,by decide +kernel⟩
def r81 : Certificate := ⟨![1,4,7,5],.weighted 4,by decide +kernel⟩
def r82 : Certificate := ⟨![1,5,5,6],.weighted 4,by decide +kernel⟩
def r83 : Certificate := ⟨![2,6,1,8],.weighted 3,by decide +kernel⟩
def r84 : Certificate := ⟨![2,7,10,1],.weighted 4,by decide +kernel⟩
def r85 : Certificate := ⟨![3,5,11,1],.weighted 4,by decide +kernel⟩
def r86 : Certificate := ⟨![5,3,13,0],.weighted 4,by decide +kernel⟩
def r87 : Certificate := ⟨![0,0,8,7],.mirror 6 ![0,0,8,7],by decide +kernel⟩
def r88 : Certificate := ⟨![0,0,12,4],.weighted 6,by decide +kernel⟩
def r89 : Certificate := ⟨![0,1,11,4],.weighted 5,by decide +kernel⟩
def r90 : Certificate := ⟨![0,3,11,3],.weighted 5,by decide +kernel⟩
def r91 : Certificate := ⟨![0,4,9,4],.weighted 5,by decide +kernel⟩
def r92 : Certificate := ⟨![0,4,13,1],.weighted 5,by decide +kernel⟩
def r93 : Certificate := ⟨![0,5,4,7],.mirror 4 ![0,5,4,7],by decide +kernel⟩
def r94 : Certificate := ⟨![0,5,7,5],.weighted 5,by decide +kernel⟩
def r95 : Certificate := ⟨![0,6,0,10],.weighted 6,by decide +kernel⟩
def r96 : Certificate := ⟨![0,6,10,2],.weighted 4,by decide +kernel⟩
def r97 : Certificate := ⟨![0,6,13,0],.weighted 4,by decide +kernel⟩
def r98 : Certificate := ⟨![0,7,7,4],.weighted 5,by decide +kernel⟩
def r99 : Certificate := ⟨![0,7,11,1],.weighted 4,by decide +kernel⟩
def r100 : Certificate := ⟨![0,8,5,5],.weighted 5,by decide +kernel⟩
def r101 : Certificate := ⟨![0,8,9,2],.weighted 4,by decide +kernel⟩
def r102 : Certificate := ⟨![0,9,4,5],.weighted 4,by decide +kernel⟩
def r103 : Certificate := ⟨![0,9,8,2],.weighted 4,by decide +kernel⟩
def r104 : Certificate := ⟨![0,10,2,6],.weighted 4,by decide +kernel⟩
def r105 : Certificate := ⟨![0,10,6,3],.weighted 4,by decide +kernel⟩
def r106 : Certificate := ⟨![0,10,10,0],.weighted 4,by decide +kernel⟩
def r107 : Certificate := ⟨![1,1,0,11],.cut,by decide +kernel⟩
def r108 : Certificate := ⟨![1,1,4,8],.cut,by decide +kernel⟩
def r109 : Certificate := ⟨![1,4,11,2],.weighted 4,by decide +kernel⟩
def r110 : Certificate := ⟨![1,5,9,3],.weighted 4,by decide +kernel⟩
def r111 : Certificate := ⟨![1,7,9,2],.weighted 4,by decide +kernel⟩
def r112 : Certificate := ⟨![1,8,0,8],.weighted 3,by decide +kernel⟩
def r113 : Certificate := ⟨![2,1,10,4],.weighted 4,by decide +kernel⟩
def r114 : Certificate := ⟨![2,2,8,5],.weighted 4,by decide +kernel⟩
def r115 : Certificate := ⟨![2,3,6,6],.weighted 4,by decide +kernel⟩
def r116 : Certificate := ⟨![2,3,10,3],.weighted 4,by decide +kernel⟩
def r117 : Certificate := ⟨![2,4,4,7],.weighted 4,by decide +kernel⟩
def r118 : Certificate := ⟨![2,4,8,4],.weighted 4,by decide +kernel⟩
def r119 : Certificate := ⟨![2,7,3,6],.weighted 3,by decide +kernel⟩
def r120 : Certificate := ⟨![3,4,2,8],.weighted 3,by decide +kernel⟩
def r121 : Certificate := ⟨![3,6,6,4],.weighted 3,by decide +kernel⟩
def r122 : Certificate := ⟨![3,7,7,3],.weighted 4,by decide +kernel⟩
def r123 : Certificate := ⟨![3,7,11,0],.weighted 4,by decide +kernel⟩
def r124 : Certificate := ⟨![4,0,8,5],.mirror 2 ![4,0,8,5],by decide +kernel⟩
def r125 : Certificate := ⟨![4,1,6,6],.mirror 2 ![4,1,6,6],by decide +kernel⟩
def r126 : Certificate := ⟨![4,2,4,7],.mirror 2 ![4,2,4,7],by decide +kernel⟩
def r127 : Certificate := ⟨![4,4,10,2],.weighted 4,by decide +kernel⟩
def r128 : Certificate := ⟨![4,5,8,3],.weighted 4,by decide +kernel⟩
def r129 : Certificate := ⟨![4,5,12,0],.weighted 4,by decide +kernel⟩
def r130 : Certificate := ⟨![4,6,10,1],.weighted 4,by decide +kernel⟩

def minimum (a b c z : ℕ) : Profile 4 :=
  let e := max ((62-11-a-2*b-3*c-5*z+3)/4) ((62-6-a-3*b-3*c-6*z+4)/5)
  ![a,b,c,e]

end
end Grid62
