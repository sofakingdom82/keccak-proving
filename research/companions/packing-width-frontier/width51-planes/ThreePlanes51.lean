import PlaneEndpoint51
import SlotFilter51

namespace ThreePlanes51
open PlaneEndpoint51

/-- Only the four-quintic, eight-septic, two-nonic profile survives the two
resource catalogues, and only at three explicit binary relation planes. -/
theorem remaining (p : OriginalTrack.Packing32.PolyRMFE 51 88) :
    (∃ a b c : Nat,PlaneWords50.fivePlane a b c=true ∧ Nonempty (Model 1 5 a b c)) ∨ Large := by
  rcases PlaneEndpoint51.remaining p with ⟨i,m,a,b,c,degree,dim,ha,hb,hc,found,slots,model⟩|big
  · obtain ⟨rfl,rfl,plane⟩ := SlotFilter51.narrow degree dim ha hb hc found slots
    exact Or.inl ⟨a,b,c,plane,model⟩
  · exact Or.inr big

#print axioms remaining
end ThreePlanes51
