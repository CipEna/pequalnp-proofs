import PEqualNP.Research.L_meta_8101.L_meta_8101_TenEightPencilPool
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixMatePencil
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near omissions
theorem wideExtraBackup (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (six : 6≤(paired f).card)
    {c} (small : (core K.A K.B (!c)).card=8) (fr : SmallFrame K f c) (wide : ∀ s∈activePool K f c,2≤(sector K c s).card) {p} (pd : p∈core K.A K.B (!c)) (noTag : p∉tagged f (!c)) :
    1≤(backupsOf K f (!c) p).card := by
  classical
  by_contra! none
  let D := core K.A K.B (!c)
  let j := fr.j
  let T := ((positions K.A K.B p).erase (f p)).erase j
  let O := omissions K (!c)
  have pc := (coreMem.mp pd).1
  have jp : j∈positions K.A K.B p := mem_positions.mpr (fr.big pd)
  have fj : f p≠j := memUnused.mp (Finset.mem_sdiff.mp fr.dest).1 p
  have count : T.card≤2 := twoSpares K (mem_positions.mpr (ho p).1) jp fj
  have owned : f p∈activePool K f c := Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_sdiff.mpr ⟨pd,noTag⟩))
  have width := wide (f p) owned
  have ownCap : (O (f p)).card≤1 := doubleOmitCap K (by simpa only [Bool.not_not] using width)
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
  have sub : D.erase p ⊆ (O (f p)) ∪ T.biUnion O := by
    intro q qm
    obtain ⟨qp,qd⟩ := Finset.mem_erase.mp qm
    obtain ⟨s,sp,om⟩ := localOmission K pc qd qp
    have nj : s≠j := fun e => (omissionAbsent om) (e ▸ fr.big qd)
    by_cases own : s=f p
    · exact Finset.mem_union_left _ (own ▸ om)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨nj,Finset.mem_erase.mpr ⟨own,sp⟩⟩,om⟩)
  have ub := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have spare := Finset.card_biUnion_le_card_mul T O 1 localCap
  have rem := Finset.card_erase_add_one (show p∈D from pd)
  change D.card=8 at small
  omega
theorem totalBackupsMass (K : Candidate) {f : V → OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (demand : ∀p∈core K.A K.B (!c),1≤(backupsOf K f (!c) p).card) :
    (paired f).card+(core K.A K.B (!c)).card≤∑w∈core K.A K.B c,(coreClients K f (!c) w).card := by
  classical
  let D := core K.A K.B c
  let T := tagged f c
  let U := D\T
  let C := coreClients K f (!c)
  have cv : core K.A K.B (!c) ⊆ U.biUnion C := by
    intro p pm
    obtain ⟨w,wm⟩ := Finset.card_pos.mp (demand p pm)
    obtain ⟨ex,hit⟩ := Finset.mem_filter.mp wm
    exact Finset.mem_biUnion.mpr ⟨w,by simpa only [extraOwners,Bool.not_not] using ex,Finset.mem_filter.mpr ⟨pm,hit⟩⟩
  have lb := (Finset.card_le_card cv).trans Finset.card_biUnion_le
  have tg (w) (wm : w∈T) : 1≤(C w).card := by
    obtain ⟨p,pc,pe,_⟩ := tagPartner ho wm
    have pt : p∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pe ▸ (Finset.mem_filter.mp wm).2⟩
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) pt,pe ▸ (ho p).1⟩⟩
  have tb := Finset.sum_le_sum (s:=T) tg
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at tb
  have eq := Finset.sum_sdiff (taggedInCore ho pref c) (f:=fun w => (C w).card)
  change (∑w∈U,(C w).card)+(∑w∈T,(C w).card)=(∑w∈D,(C w).card) at eq
  have ts : T.card=(paired f).card := taggedCount ho c
  change (paired f).card+(core K.A K.B (!c)).card≤∑w∈D,(C w).card
  omega


theorem tenAlwaysNarrow (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) {c}
    (a : (core K.A K.B c).card=10) (b : (core K.A K.B (!c)).card=8) :
    ∃t∈activePool K f c,(sector K c t).card≤2 := by
  classical
  by_contra! wide
  have all (s) (sm : s∈activePool K f c) : 3≤(sector K c s).card := wide s sm
  have two (s) (sm : s∈activePool K f c) : 2≤(sector K c s).card := by have := all s sm; omega
  have k := allAtLeastSix K ho pref
  obtain ⟨T⟩ := tenEightPool K ho pref tight a b
  have demand (p) (pd : p∈core K.A K.B (!c)) : 1≤(backupsOf K f (!c) p).card := by
    by_cases tag : p∈tagged f (!c)
    · exact widePoolTagBackup K ho pref tight k b T.frame two tag
    · exact wideExtraBackup K ho pref tight k b T.frame two pd tag
  have mass := (totalBackupsMass K ho pref demand).trans (wideLaneMass K ho pref all)
  let R := activePool K f c
  let n (s) := (Split.clients K f c s).card
  have size : R.card=5 := T.five
  have empty : n T.idle=0 := T.empty
  have lim := oneDefect R n 3 (fun s _ => Split.clientsCapacity K ho c s) T.member
  change (paired f).card+(core K.A K.B (!c)).card≤∑s∈R,n s at mass
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.tenAlwaysNarrow
