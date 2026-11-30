import PEqualNP.Research.L_meta_8101.L_meta_8101_OwnerSaturation
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSharedNineEdge
namespace Cached8101.Matching
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices eligible

/-- An unpaired opposite owner inside a tight Hall set has a two-point
label, so it can route at most one client of this color. -/
theorem insideCapacity (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : TightSet K (paired f).card S) {c w}
    (ww : w ∈ extraOwners K f (!c)) (ws : w ∈ S) :
    (Split.clients K f c (f w)).card ≤ 1 := by
  classical
  obtain ⟨q,_,_,_,_,shape⟩ := tight.closed w ws (f w) (memEligible.mpr ⟨ho w,pref w⟩)
  have wc := (coreMem.mp (Finset.mem_sdiff.mp ww).1).1
  have sub : Split.clients K f c (f w) ⊆ {q} := by
    intro p hp
    have seen : p ∈ core K.A K.B c ∧ Split.routes K f c (f w) p := Finset.mem_filter.mp hp
    have pc := seen.1
    have ps := seen.2.1
    have ph := (Finset.mem_inter.mp ps).1
    rw [shape,Finset.mem_insert] at ph
    exact ph.resolve_left (fun eq => negFlip c (wc.symm.trans ((congrArg color eq).symm.trans (coreMem.mp pc).1)))
  simpa only [Finset.card_singleton] using Finset.card_le_card sub

/-- Any client of an inside owner is itself inside the witness and has
a second eligible sign. This rules out both exterior vertices and leaves. -/
theorem internalClient (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : TightSet K (paired f).card S) {c w p}
    (ww : w ∈ extraOwners K f (!c)) (ws : w ∈ S) (cl : p ∈ Split.clients K f c (f w)) :
    p ∈ S ∧ p ∉ leaves K S := by
  classical
  obtain ⟨q,qs,_,_,_,shape⟩ := tight.closed w ws (f w) (memEligible.mpr ⟨ho w,pref w⟩)
  have seen : p ∈ core K.A K.B c ∧ Split.routes K f c (f w) p := Finset.mem_filter.mp cl
  have pd := seen.1
  have ps := seen.2.1
  have pc := (coreMem.mp pd).1
  have wc := (coreMem.mp (Finset.mem_sdiff.mp ww).1).1
  have hit := (Finset.mem_inter.mp ps).1
  have hh : p ∈ ({w,q} : Finset V) := shape ▸ hit
  have eq : p = q := Finset.mem_singleton.mp ((Finset.mem_insert.mp hh).resolve_left
    (fun e => negFlip c (wc.symm.trans ((congrArg color e).symm.trans pc))))
  refine ⟨eq ▸ qs,fun leaf => ?_⟩
  have sep := leafExternal K ho pref tight leaf
  rw [pc] at sep
  exact Finset.disjoint_left.mp sep (Finset.mem_filter.mpr ⟨ww,hit⟩) ws

end Cached8101.Matching
#print axioms Cached8101.Matching.internalClient
