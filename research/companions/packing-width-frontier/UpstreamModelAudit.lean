import TrackWidth32
import OriginalTrack
namespace UpstreamModelAudit
open OriginalTrack.Packing32
theorem exact32 (d : ℕ) : PolyRMFE 32 d ↔ 52≤d :=
  (bundled_iff 32 d).symm.trans (TrackWidth32.exact32 d)
theorem frontier : ¬ PolyRMFE 32 51 := fun p => by have h := (exact32 51).1 p; omega
#print axioms frontier
end UpstreamModelAudit
