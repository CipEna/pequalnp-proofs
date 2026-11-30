import PEqualNP.Research.L_meta_8101.L_meta_8101_SharedSizeEnumeration
namespace Cached8101.Split
open SixCore (core coreMem taggedInCore)
theorem fourSecantOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c a} (om : Omissions K f c) (tags : 4 ≤ (tagged f c).card) (large : 9 ≤ (core K.A K.B c).card)
    (sec : (near a ∩ core K.A K.B c).card = 4) :
    a ∈ core K.A K.B (!c) \ tagged f (!c) := by
  classical
  by_contra out
  let D := core K.A K.B c
  let R := D \ near a
  have cap := distinctClientWidth K ho (a := a) (F := R) (c := c)
    (fun q hq => mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp hq).1).1) (by
      intro p hp
      obtain ⟨pd,pa⟩ := Finset.mem_sdiff.mp hp
      apply outsidePencilClients K ho pref om tags out pd
      have sub : near a ∩ D ⊆ near a ∩ D.erase p := by
        intro q hq
        obtain ⟨qa,qd⟩ := Finset.mem_inter.mp hq
        exact Finset.mem_inter.mpr ⟨qa,Finset.mem_erase.mpr ⟨fun e => pa (e ▸ qa),qd⟩⟩
      exact sec ▸ Finset.card_le_card sub)
  have cnt := Finset.card_sdiff_add_card_inter D (near a)
  rw [Finset.inter_comm D] at cnt
  change R.card + (near a ∩ D).card = D.card at cnt
  change 9 ≤ D.card at large
  change (near a ∩ D).card = 4 at sec
  omega

theorem nineArbitraryPair (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c} (om : Omissions K f c) (tags : 4 ≤ (tagged f c).card) (large : 9 ≤ (core K.A K.B c).card)
    {X : Finset V} (cap : X.card ≤ 2) : (core K.A K.B c ∩ X.biUnion near).card ≤ 7 := by
  by_contra! eight
  obtain ⟨a,_,b,_,ab,ac,bc,sep⟩ := twoFourLines cap (by omega : 8 ≤ (core K.A K.B c ∩ X.biUnion near).card)
    (fun w _ => corePencilsAtMostFour K ho pref c om tags w)
  exact noDisjointFourSecants K ho pref om tags (Finset.mem_sdiff.mp (fourSecantOwner K ho pref om tags large ac)).2
    (Finset.mem_sdiff.mp (fourSecantOwner K ho pref om tags large bc)).2 ab ac bc sep

theorem nineHasTwoBackups (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c p} (om : Omissions K f c) (tags : 4 ≤ (tagged f c).card) (pd : p ∈ core K.A K.B c)
    (large : 9 ≤ (core K.A K.B c).card) : (backupsOf K f c p).card = 2 := by
  classical
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho pd
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,hx,_,attends,uses⟩ := om p pd
  have incl : X ⊆ backupsOf K f c p := fun w hw => Finset.mem_filter.mpr ⟨hx hw,attends w hw⟩
  have le := Finset.card_le_card incl
  have cap := actualBackupWidth K ho pd
  by_contra ne
  have ins := Finset.card_insert_le y X
  have bound := nineArbitraryPair K ho pref om tags large (X := insert y X) (by omega)
  have sub : (core K.A K.B c).erase p ⊆ core K.A K.B c ∩ (insert y X).biUnion near := by
    intro q hq
    refine Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hq).2,?_⟩
    rcases uses q hq with all | ⟨w,wx,qw,_⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y hy yc).symm⟩
    · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wx,qw⟩
  have b := (Finset.card_le_card sub).trans bound
  have erased := Finset.card_erase_add_one pd
  omega

theorem sevenBackup (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c p} (om : Omissions K f c)
    (pd : p ∈ core K.A K.B c) (large : 7 ≤ (core K.A K.B c).card) :
    1 ≤ (backupsOf K f c p).card := by
  classical
  by_contra! zero
  obtain ⟨X,hx,_,att,uses⟩ := om p pd
  have incl : X ⊆ backupsOf K f c p := fun w hw => Finset.mem_filter.mpr ⟨hx hw,att w hw⟩
  have empty : X = ∅ := Finset.card_eq_zero.mp (by have := Finset.card_le_card incl; omega)
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho pd
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  have sub : (core K.A K.B c).erase p ⊆ near y := by
    intro q hq
    have all := (uses q hq).resolve_right (fun ⟨w,hw,_⟩ => by simpa [empty] using hw)
    exact near_mem.mpr (all y hy yc).symm
  have le := (Finset.card_le_card sub).trans_eq (nearFive y)
  have er := Finset.card_erase_add_one pd
  omega

/-- The total incidences from opposite owned operands to this core count the
tag mates once and the unpaired backup incidences once each. -/
theorem demandLower (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (c : Bool) (r : Nat) (demand : ∀ p ∈ core K.A K.B c, r ≤ (backupsOf K f c p).card) :
    (paired f).card + (core K.A K.B c).card*r ≤
      ∑ w ∈ core K.A K.B (!c), (coreClients K f c w).card := by
  classical
  let U := extraOwners K f (!c)
  let T := tagged f (!c)
  let C := coreClients K f c
  have cap : (core K.A K.B c).card*r ≤ ∑ w ∈ U, (C w).card := calc
    _ = ∑ _p ∈ core K.A K.B c, r := by simp
    _ ≤ ∑ p ∈ core K.A K.B c, (backupsOf K f c p).card := Finset.sum_le_sum demand
    _ = ∑ w ∈ U, (C w).card := by
      simp only [U,C,coreClients,backupsOf,Finset.card_eq_sum_ones,Finset.sum_filter]
      exact Finset.sum_comm
  have tagHit (w) (hw : w ∈ T) : 1 ≤ (C w).card := by
    obtain ⟨p,pc,eq,_⟩ := tagPartner ho hw
    simp only [Bool.not_not] at pc
    have pt : p ∈ tagged f c := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,eq ▸ (Finset.mem_filter.mp hw).2⟩
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨taggedInCore ho pref c pt,eq ▸ (ho p).1⟩⟩
  have tcap : T.card ≤ ∑ w ∈ T, (C w).card := by
    simpa using (Finset.sum_le_sum (s := T) (f := fun _ => 1) tagHit)
  have both := Finset.sum_sdiff (taggedInCore ho pref (!c)) (f := fun w => (C w).card)
  change (∑ w ∈ U, (C w).card) + (∑ w ∈ T, (C w).card) = _ at both
  change _ ≤ ∑ w ∈ core K.A K.B (!c), (C w).card
  have tags : T.card = (paired f).card := taggedCount ho (!c)
  omega
end Cached8101.Split
#print axioms Cached8101.Split.nineHasTwoBackups
#print axioms Cached8101.Split.demandLower
