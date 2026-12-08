import FourthWitness

namespace Grid59
noncomputable section
open CountProfiles FourthWitness
structure Certificate where
  p : Profile 6
  e : Evidence 6
  ok : Valid 59 102 p e

def minimum (a b c z t : ℕ) : Profile 6 :=
  let e := max (max ((59-11-a-2*b-3*c-5*z-6*t+3)/4)
    ((59-6-a-3*b-3*c-6*z-7*t+4)/5)) ((59-9-a-3*b-3*c-6*z-7*t+3)/4)
  ![a,b,c,e,z,t]

end
end Grid59
