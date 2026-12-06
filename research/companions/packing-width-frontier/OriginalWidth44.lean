import UpstreamModelAudit
import PackingWidth44

namespace OriginalWidth44
open OriginalTrack.Packing32

theorem exact44 (d : ℕ) : PolyRMFE 44 d ↔ 75≤d :=
  ((bundled_iff 44 d).symm.trans (TrackWidth32.model 44 d)).trans (Width74.exact44 d)

theorem width64 (d : ℕ) (pack : PolyRMFE 64 d) : 110≤d :=
  Width74.width64 (((bundled_iff 64 d).symm.trans (TrackWidth32.model 64 d)).mp pack)

theorem bracket64 : (∀ d,PolyRMFE 64 d → 110≤d) ∧ PolyRMFE 64 115 := by
  refine ⟨width64,?_⟩
  apply ((bundled_iff 64 115).symm.trans (TrackWidth32.model 64 115)).mpr
  obtain ⟨e,p,ae,ap,degree,prod⟩ := WideFamily.upper 64 (by decide) (by decide)
  exact ⟨e,p,⟨ae,degree,prod⟩,ap⟩

#print axioms exact44
#print axioms bracket64
end OriginalWidth44
