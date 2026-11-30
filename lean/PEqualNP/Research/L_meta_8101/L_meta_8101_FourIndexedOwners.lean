import PEqualNP.Research.L_meta_8101.L_meta_8101_ExchangeUnpaired
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

theorem eightOnlyOwned (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (a : (core K.A K.B c).card = 8) (b : 9 ≤ (core K.A K.B (!c)).card) :
    Split.Omissions K f c ∧ OnlyOwned K f c := by
  classical
  obtain ⟨j,k,h,fr,fo⟩ := frames K ho pref five c
  have sep := smallCoreDisjoint K ho pref five fr fo a b
  have broad := broadOf K ho fr (fun _ hp _ => Finset.disjoint_left.mp sep hp)
  refine ⟨fullOmissionOfDisjoint K ho pref fr sep,?_⟩
  intro s sf
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p pc
  obtain ⟨pd,ps,_⟩ := Finset.mem_filter.mp pc
  rcases fr.free s sf with rfl|rfl
  · have sub : core K.A K.B c ⊆ sector K c s := fun q qd =>
        Finset.mem_inter.mpr ⟨broad.broad qd,mem_sameColor.mpr (coreMem.mp qd).1⟩
    have cap := (Finset.card_le_card sub).trans (activeSix K f c s (Finset.card_pos.mpr ⟨p,pc⟩))
    omega
  · exact Finset.disjoint_left.mp sep pd (Finset.mem_inter.mp ps).1

noncomputable def indexedOwners (K : Candidate) (f : V → OperandId 20) (c : Bool) : Finset V := by
  classical
  exact (core K.A K.B c).filter fun w => (coreClients K f (!c) w).Nonempty

theorem fourExtraTargets (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    {c} (om : Split.Omissions K f c) (only : OnlyOwned K f c) (a : (core K.A K.B c).card = 8) :
    9 ≤ (indexedOwners K f (!c)).card ∧
    20 ≤ ∑ w ∈ core K.A K.B (!c), (coreClients K f c w).card := by
  classical
  let E := extraOwners K f (!c)
  let W := E.filter fun w => (coreClients K f c w).Nonempty
  let D := core K.A K.B c
  let T := tagged f c
  let L (w) := Split.clients K f c (f w)
  let n (w) := (coreClients K f c w).card
  let M (w : V) := T ∩ L w
  have tn : T.card = 5 := (taggedCount ho c).trans five
  have tags : 4 ≤ (tagged f c).card := by change 4 ≤ T.card; omega
  have all : D ⊆ W.biUnion L := by
    intro p pd
    obtain ⟨w,wu,pc⟩ := Finset.mem_biUnion.mp (ownedCover K ho pref only pd)
    have hit := (Finset.mem_inter.mp (Finset.mem_filter.mp pc).2.1).1
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨wu,⟨p,Finset.mem_filter.mpr ⟨pd,hit⟩⟩⟩,pc⟩
  have total := unpairedOverlap K f c D
  change (∑ p ∈ D, (backupsOf K f c p).card) = ∑ w ∈ E, n w at total
  have same : (∑ w ∈ W, n w) = ∑ w ∈ E, n w := by
    apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _)
    · intro w we
      have hp := Finset.mem_sdiff.mp we
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp (fun pos => hp.2 (Finset.mem_filter.mpr ⟨hp.1,pos⟩)))
    · exact fun _ _ => rfl
  have lo := eightBackupMass K ho pref om tags a.ge
  change 2*D.card ≤ 1 + ∑ p ∈ D, (backupsOf K f c p).card at lo
  change D.card = 8 at a
  have wc : 4 ≤ W.card := by
    by_contra! small
    have active (w) (wu : w ∈ W) : (L w).Nonempty := by
      by_contra dead
      have eq : W.biUnion L = L w ∪ (W.erase w).biUnion L := by conv_lhs => rw [← Finset.insert_erase wu,Finset.biUnion_insert]
      have sub : D ⊆ (W.erase w).biUnion L := by simpa only [eq,Finset.not_nonempty_iff_eq_empty.mp dead,Finset.empty_union] using all
      have lim := (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ L 3 (fun j _ => Split.clientsCapacity K ho c (f j)))
      have er := Finset.card_erase_add_one wu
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
    omega
  let Z := tagged f (!c)
  have zc : Z.card = 5 := (taggedCount ho (!c)).trans five
  have zpos (w) (hw : w ∈ Z) : (coreClients K f c w).Nonempty := by
    obtain ⟨p,pc,eq,_⟩ := tagPartner ho hw
    simp only [Bool.not_not] at pc
    have pt : p ∈ tagged f c := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,eq ▸ (Finset.mem_filter.mp hw).2⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref c pt,eq ▸ (ho p).1⟩⟩
  have cover : Z ∪ W ⊆ indexedOwners K f (!c) := by
    intro w hw
    rcases Finset.mem_union.mp hw with z|x
    · exact Finset.mem_filter.mpr ⟨taggedInCore ho pref (!c) z,by simpa only [Bool.not_not] using zpos w z⟩
    · obtain ⟨we,pos⟩ := Finset.mem_filter.mp x
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp we).1,by simpa only [Bool.not_not] using pos⟩
  have dis : Disjoint Z W := Finset.disjoint_left.mpr (fun _ z w => (Finset.mem_sdiff.mp (Finset.mem_filter.mp w).1).2 z)
  have le := Finset.card_le_card cover
  rw [Finset.card_union_of_disjoint dis] at le
  have zsum := Finset.sum_le_sum (s := Z) (f := fun _ => 1) (g := n) (fun w wz => Finset.card_pos.mpr (zpos w wz))
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at zsum
  have parts := Finset.sum_sdiff (taggedInCore ho pref (!c)) (f := n)
  change (∑ w ∈ E, n w) + (∑ w ∈ Z, n w) = _ at parts
  exact ⟨by omega,by change 20 ≤ ∑ w ∈ core K.A K.B (!c), n w; omega⟩
end Cached8101.Restricted
#print axioms Cached8101.Restricted.fourExtraTargets

