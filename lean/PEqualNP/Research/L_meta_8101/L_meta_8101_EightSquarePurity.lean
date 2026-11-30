import PEqualNP.Research.L_meta_8101.L_meta_8101_EightExceptionalDeletion
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem eightBackupMass (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (om : Split.Omissions K f c) (tags : 4 ≤ (tagged f c).card) (eight : 8 ≤ (core K.A K.B c).card) :
    2 * (core K.A K.B c).card ≤ 1 + ∑ p ∈ core K.A K.B c, (backupsOf K f c p).card := by
  classical
  let D := core K.A K.B c
  let n (p) := (backupsOf K f c p).card
  let Z := D.filter fun p => n p ≤ 1
  have tz : Z ⊆ D := Finset.filter_subset _ _
  have clean : Clean K f c D := ⟨Finset.Subset.rfl,om,by rw [Finset.inter_eq_right.mpr (taggedInCore ho pref c)]; exact tags⟩
  have one : Z.card ≤ 1 := sparseRowsAtEight K ho pref clean eight tz (fun p hp => om p (tz hp)) (fun _ hp => (Finset.mem_filter.mp hp).2)
  have low (p) (pz : p ∈ Z) : 1 ≤ n p := Split.sevenBackup K ho om (tz pz) (by omega)
  have high (p) (pr : p ∈ D \ Z) : 2 ≤ n p := by
    obtain ⟨pd,no⟩ := Finset.mem_sdiff.mp pr
    by_contra! lt
    exact no (Finset.mem_filter.mpr ⟨pd,by omega⟩)
  have a := Finset.sum_le_sum low
  have b := Finset.sum_le_sum high
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at a b
  have totals := Finset.sum_sdiff tz (f := n)
  have sizes := Finset.card_sdiff_add_card_eq_card tz
  change 2*D.card ≤ 1 + ∑ p ∈ D, n p
  omega

theorem activeFive (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c w p}
    (om : Split.Omissions K f c) (tags : 4 ≤ (tagged f c).card)
    (cl : p ∈ Split.clients K f c (f w)) : (coreClients K f c w).card ≤ 5 := by
  classical
  let D := core K.A K.B c
  let U := coreClients K f c w
  obtain ⟨pd,ps,y,yc,hit,loc⟩ := Finset.mem_filter.mp cl
  have pp : p ∈ U := Finset.mem_filter.mpr ⟨pd,(Finset.mem_inter.mp ps).1⟩
  have er := Finset.card_erase_add_one pp
  have sub : U.erase p ⊆ near y ∩ D := by
    intro x hx
    obtain ⟨xp,xu⟩ := Finset.mem_erase.mp hx
    obtain ⟨xd,xt⟩ := Finset.mem_filter.mp xu
    exact Finset.mem_inter.mpr ⟨loc (Finset.mem_erase.mpr ⟨xp,Finset.mem_inter.mpr ⟨xt,mem_sameColor.mpr (coreMem.mp xd).1⟩⟩),xd⟩
  have le := Finset.card_le_card sub
  have b := Split.corePencilsAtMostFour K ho pref c om tags y
  change (near y ∩ D).card ≤ 4 at b
  change U.card ≤ 5
  omega

theorem noOwnedEightSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f c) (only : OnlyOwned K f c) (a : (core K.A K.B c).card = 8)
    (b : (core K.A K.B (!c)).card = 8) : False := by
  classical
  let W := extraOwners K f (!c)
  let D := core K.A K.B c
  let T := tagged f c
  let L (w) := Split.clients K f c (f w)
  let n (w) := (coreClients K f c w).card
  let M (w : V) := T ∩ L w
  have tn : T.card = 5 := (taggedCount ho c).trans five
  have tags : 4 ≤ (tagged f c).card := by change 4 ≤ T.card; omega
  have on := (taggedCount ho (!c)).trans five
  have ec : W.card + (tagged f (!c)).card = _ := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have wc : W.card = 3 := by omega
  have all : D ⊆ W.biUnion L := ownedCover K ho pref only
  have active (w) (wu : w ∈ W) : (L w).Nonempty := by
    by_contra dead
    have eq : W.biUnion L = L w ∪ (W.erase w).biUnion L := by conv_lhs => rw [← Finset.insert_erase wu,Finset.biUnion_insert]
    have sub : D ⊆ (W.erase w).biUnion L := by simpa only [eq,Finset.not_nonempty_iff_eq_empty.mp dead,Finset.empty_union] using all
    have lim := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ L 3 (fun j _ => Split.clientsCapacity K ho c (f j)))
    have er := Finset.card_erase_add_one wu
    change D.card = 8 at a
    omega
  have tsub : T ⊆ W.biUnion M := by
    intro p pt
    obtain ⟨w,wu,cl⟩ := Finset.mem_biUnion.mp (all (taggedInCore ho pref c pt))
    exact Finset.mem_biUnion.mpr ⟨w,wu,Finset.mem_inter.mpr ⟨pt,cl⟩⟩
  obtain ⟨w,wu,two⟩ : ∃ w ∈ W, 2 ≤ (M w).card := by
    by_contra! allOne
    have le := (Finset.card_le_card tsub).trans (Finset.card_biUnion_le_card_mul W M 1 (fun w wu => by have := allOne w wu; omega))
    omega
  have tiny : n w ≤ 3 := twoTagsSmallOwner K ho two
  have cap (v) (vu : v ∈ W.erase w) : n v ≤ 5 := by
    obtain ⟨p,pc⟩ := active v (Finset.mem_erase.mp vu).2
    exact activeFive K ho pref om tags pc
  have bound := incidenceCap (W.erase w) n 5 cap
  have sum := Finset.sum_erase_add W n wu
  have er := Finset.card_erase_add_one wu
  have lo := eightBackupMass K ho pref om tags a.ge
  have flip := unpairedOverlap K f c D
  change (∑ p ∈ D, (backupsOf K f c p).card) = ∑ v ∈ W, n v at flip
  change 2*D.card ≤ 1 + ∑ p ∈ D, (backupsOf K f c p).card at lo
  change D.card = 8 at a
  omega

theorem uniqueEightSquare (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (five : (paired f).card = 5) {c}
    (a : (core K.A K.B c).card = 8) (b : (core K.A K.B (!c)).card = 8) :
    (pureSigns K f (!c)).card = 1 := by
  have pos := Finset.card_pos.mpr (pureNonempty K ho pref five (!c))
  by_contra ne
  have total : (unusedSigns f).card + 2 = (paired f).card := sharedUnusedCount ho
  have parts := freePartition K f c
  obtain ⟨t,tp⟩ := pureNonempty K ho pref five c
  have fp := Finset.card_pos.mpr (show (freeFor K f c).Nonempty from ⟨t,pureSubsetFree tp⟩)
  obtain ⟨s,one⟩ := Finset.card_eq_one.mp (show (freeFor K f c).card = 1 by omega)
  exact noOwnedEightSquare K ho pref five (Split.omissions K ho pref one) (onlyOwnedOfSingle K ho one (by omega)) a b
end Cached8101.Restricted
#print axioms Cached8101.Restricted.uniqueEightSquare

