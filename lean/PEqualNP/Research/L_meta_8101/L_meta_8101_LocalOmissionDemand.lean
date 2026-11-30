import PEqualNP.Research.L_meta_8101.L_meta_8101_ElevenEightLoads
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near omissions
theorem localOmission (K : Candidate) {d p q} (pc : color p=d) (qm : q∈core K.A K.B d) (ne : q≠p) :
    ∃ s∈positions K.A K.B p, q∈omissions K d s := by
  have qc := (coreMem.mp qm).1
  have present : p∈nearCover q := mem_nearCover.mpr (.inl ⟨pc.trans qc.symm,ne.symm⟩)
  obtain ⟨s,sp,ok⟩ := mem_realized K.covers (nearCovers q) (nearMinimal q) present
  refine ⟨s,sp,?_⟩
  unfold omissions
  refine Finset.mem_filter.mpr ⟨qm,⟨p,Finset.mem_inter.mpr ⟨mem_positions.mp sp,mem_sameColor.mpr pc⟩⟩,?_,?_⟩
  · intro hit; have bad := mem_nearCover.mp (ok hit); simp at bad
  · intro w wm
    exact near_mem.mpr ((mem_nearCover.mp (ok (Finset.mem_inter.mp wm).1)).resolve_left
      (fun h => negFlip d ((mem_sameColor.mp (Finset.mem_inter.mp wm).2).symm.trans (h.1.trans qc))))
theorem omissionAbsent {K : Candidate} {c s q} (h : q∈omissions K c s) : q∉vertices K.A K.B s := by
  unfold omissions at h
  exact (Finset.mem_filter.mp h).2.2.1
theorem twoSpares (K : Candidate) {p i j} (im : i∈positions K.A K.B p) (jm : j∈positions K.A K.B p) (ne : i≠j) :
    (((positions K.A K.B p).erase i).erase j).card≤2 := by
  have e := Finset.card_erase_add_one im
  have t := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ne.symm,jm⟩)
  have := positions_card K.disjoint K.width p
  omega
theorem omissionPencil {K : Candidate} {d s m} (mc : color m=(!d)) (hit : m∈vertices K.A K.B s) :
    omissions K d s ⊆ near m := by
  intro q qm
  unfold omissions at qm
  have incl := (Finset.mem_filter.mp qm).2.2.2
  exact near_mem.mpr (near_mem.mp (incl (Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr mc⟩))).symm

theorem taggedBackupRequired (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (seven : 7≤(paired f).card)
    {c} (small : (core K.A K.B (!c)).card=8) (L : ElevenLoads K f c) {p} (tag : p∈tagged f (!c)) :
    1≤(backupsOf K f (!c) p).card := by
  classical
  by_contra! none
  let D := core K.A K.B (!c)
  let j := L.frame.j
  let T := ((positions K.A K.B p).erase (f p)).erase j
  let O := omissions K (!c)
  have pd := taggedInCore ho pref (!c) tag
  have pc := (coreMem.mp pd).1
  have jp : j∈positions K.A K.B p := mem_positions.mpr (L.frame.big pd)
  have fj : f p≠j := memUnused.mp (Finset.mem_sdiff.mp L.frame.dest).1 p
  have count : T.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) jp fj
  obtain ⟨m,mc,owner,_⟩ := tagPartner ho tag
  have mt : m∈tagged f (!(!c)) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,owner ▸ (Finset.mem_filter.mp tag).2⟩
  have line := Plane21.matchedPencilThree K ho pref tight seven L.frame.unique mt
  have localCap (s) (sm : s∈T) : (O s).card≤1 := by
    obtain ⟨sj,sm'⟩ := Finset.mem_erase.mp sm
    obtain ⟨nf,sp⟩ := Finset.mem_erase.mp sm'
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) nf) with free|extra
    · have np : s∉pureSigns K f (!c) := fun h => sj (Finset.mem_singleton.mp (L.frame.unique ▸ h))
      have sz := L.wide s (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp free).1,np⟩))
      exact doubleOmitCap K (by simpa only [Bool.not_not] using sz)
    · obtain ⟨w,wm,ws⟩ := Finset.mem_image.mp extra
      have hit : w∈backupsOf K f (!c) p := Finset.mem_filter.mpr ⟨wm,ws ▸ mem_positions.mp sp⟩
      have := Finset.card_pos.mpr (show (backupsOf K f (!c) p).Nonempty from ⟨w,hit⟩)
      omega
  have sub : D.erase p ⊆ (near m ∩ D) ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have nj : s≠j := fun e => (omissionAbsent om) (e ▸ L.frame.big qd)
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
#print axioms Cached8101.Restricted.taggedBackupRequired
