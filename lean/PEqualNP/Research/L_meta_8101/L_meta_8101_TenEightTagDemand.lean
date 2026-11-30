import PEqualNP.Research.L_meta_8101.L_meta_8101_LocalOmissionDemand
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixMatePencil
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near omissions
theorem widePoolTagBackup (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (six : 6≤(paired f).card)
    {c} (small : (core K.A K.B (!c)).card=8) (fr : SmallFrame K f c) (wide : ∀ s∈activePool K f c,2≤(sector K c s).card) {p} (tag : p∈tagged f (!c)) :
    1≤(backupsOf K f (!c) p).card := by
  classical
  by_contra! none
  let D := core K.A K.B (!c)
  let j := fr.j
  let T := ((positions K.A K.B p).erase (f p)).erase j
  let O := omissions K (!c)
  have pd := taggedInCore ho pref (!c) tag
  have pc := (coreMem.mp pd).1
  have jp : j∈positions K.A K.B p := mem_positions.mpr (fr.big pd)
  have fj : f p≠j := memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 p
  have count : T.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) jp fj
  obtain ⟨m,mc,owner,_⟩ := tagPartner ho tag
  have mt : m∈tagged f (!(!c)) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,owner ▸ (Finset.mem_filter.mp tag).2⟩
  have line := Plane21.matchedPencilThreeSix K ho pref tight six fr.unique mt
  have localCap (s) (sm : s∈T) : (O s).card≤1 := by
    obtain ⟨sj,sm'⟩ := Finset.mem_erase.mp sm
    obtain ⟨nf,sp⟩ := Finset.mem_erase.mp sm'
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) nf) with free|extra
    · have np : s∉pureSigns K f (!c) := fun h => sj (Finset.mem_singleton.mp (fr.unique ▸ h))
      have sz := wide s (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp free).1,np⟩))
      exact doubleOmitCap K (by simpa only [Bool.not_not] using sz)
    · obtain ⟨w,wm,ws⟩ := Finset.mem_image.mp extra
      have hit : w∈backupsOf K f (!c) p := Finset.mem_filter.mpr ⟨wm,ws ▸ mem_positions.mp sp⟩
      have := Finset.card_pos.mpr (show (backupsOf K f (!c) p).Nonempty from ⟨w,hit⟩)
      omega
  have sub : D.erase p ⊆ (near m ∩ D) ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have nj : s≠j := fun e => (omissionAbsent om) (e ▸ fr.big qd)
    by_cases own : s=f p
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨omissionPencil mc (own ▸ owner ▸ (ho m).1) om,qd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨own,sp⟩⟩,om⟩)
  have ub := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have spare := Finset.card_biUnion_le_card_mul T O 1 localCap
  have rem := Finset.card_erase_add_one (show p∈D from pd)
  change D.card=8 at small
  change (near m ∩ D).card≤3 at line
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.widePoolTagBackup
