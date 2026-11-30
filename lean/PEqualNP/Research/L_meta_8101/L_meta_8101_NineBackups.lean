import PEqualNP.Research.L_meta_8101.L_meta_8101_TenCoreExclusion
namespace Cached8101
open SixCore (core coreMem taggedInCore)

noncomputable def extraOwners (K : Candidate) (f : V → OperandId 20) (c : Bool) : Finset V :=
  core K.A K.B c \ tagged f c

noncomputable def coreClients (K : Candidate) (f : V → OperandId 20) (c : Bool) (w : V) : Finset V :=
  (core K.A K.B c).filter fun p => p ∈ vertices K.A K.B (f w)

noncomputable def backupsOf (K : Candidate) (f : V → OperandId 20) (c : Bool) (p : V) : Finset V :=
  (extraOwners K f (!c)).filter fun w => p ∈ vertices K.A K.B (f w)

theorem sharedFromBoth {f : V → OperandId 20} {c i}
    (one : i ∈ ownerSides f c) (two : i ∈ ownerSides f (!c)) : i ∈ paired f := by
  cases c
  · exact Finset.mem_inter.mpr ⟨two,one⟩
  · exact Finset.mem_inter.mpr ⟨one,two⟩

theorem actualBackupWidth (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c p} (pd : p ∈ core K.A K.B c) :
    (backupsOf K f c p).card ≤ 2 := by
  classical
  let F := backupsOf K f c p
  let P := positions K.A K.B p
  obtain ⟨j,pj,_,ju⟩ := unusedPure K.covers ho (coreMem.mp pd).2
  have cd := (coreMem.mp pd).1
  have xc {w} (hw : w ∈ F) : color w = !c :=
    (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1).1
  have sub : F.image f ⊆ (P.erase j).erase (f p) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨wu,pw⟩ := Finset.mem_filter.mp hw
    have wc := xc hw
    have ne : f w ≠ f p := by
      intro e
      have cp : f w ∈ ownerSides f c := Finset.mem_image.mpr ⟨p,mem_sameColor.mpr cd,e.symm⟩
      have cw : f w ∈ ownerSides f (!c) := Finset.mem_image.mpr ⟨w,mem_sameColor.mpr wc,rfl⟩
      have pair : f w ∈ paired f := sharedFromBoth cp cw
      exact (Finset.mem_sdiff.mp wu).2 (Finset.mem_filter.mpr ⟨mem_sameColor.mpr wc,pair⟩)
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_erase.mpr ⟨ju w,mem_positions.mpr pw⟩⟩
  have eq := Finset.card_image_of_injOn (f := f) (s := F)
    (fun w hw z hz e => sameOwnerInjective ho ((xc hw).trans (xc hz).symm) e)
  have b := Finset.card_le_card sub
  have first := Finset.card_erase_add_one (mem_positions.mpr pj : j ∈ P)
  have second := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ju p,mem_positions.mpr (ho p).1⟩ : f p ∈ P.erase j)
  change (P.erase j).card + 1 = P.card at first
  change ((P.erase j).erase (f p)).card + 1 = (P.erase j).card at second
  have cap : P.card ≤ 4 := positions_card K.disjoint K.width p
  change F.card ≤ 2
  omega

theorem nineArbitraryPair (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c} (large : 9 ≤ (core K.A K.B c).card)
    {X : Finset V} (cap : X.card ≤ 2) : (core K.A K.B c ∩ X.biUnion near).card ≤ 7 := by
  by_contra! eight
  obtain ⟨a,_,b,_,ab,ac,bc,sep⟩ := twoFourLines cap (by omega : 8 ≤ (core K.A K.B c ∩ X.biUnion near).card)
    (fun w _ => corePencilsAtMostFour K ho pref four c w)
  exact noDisjointFourSecants K ho pref four (Finset.mem_sdiff.mp (fourSecantOwner K ho pref four large ac)).2
    (Finset.mem_sdiff.mp (fourSecantOwner K ho pref four large bc)).2 ab ac bc sep

theorem nineHasTwoBackups (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c p} (pd : p ∈ core K.A K.B c)
    (large : 9 ≤ (core K.A K.B c).card) : (backupsOf K f c p).card = 2 := by
  classical
  obtain ⟨y,hy,opp⟩ := otherOnOwned ho pd
  have yc : color y = !c := by revert opp; cases c <;> cases color y <;> decide
  obtain ⟨X,hx,_,attends,uses⟩ := usableBackupOwners K ho pref four pd
  have incl : X ⊆ backupsOf K f c p := fun w hw => Finset.mem_filter.mpr ⟨hx hw,attends w hw⟩
  have le := Finset.card_le_card incl
  have cap := actualBackupWidth K ho pd
  by_contra ne
  have ins := Finset.card_insert_le y X
  have bound := nineArbitraryPair K ho pref four large (X := insert y X) (by omega)
  have sub : (core K.A K.B c).erase p ⊆ core K.A K.B c ∩ (insert y X).biUnion near := by
    intro q hq
    refine Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hq).2,?_⟩
    rcases uses q hq with all | ⟨w,wx,qw,_⟩
    · exact Finset.mem_biUnion.mpr ⟨y,Finset.mem_insert_self _ _,near_mem.mpr (all y hy yc).symm⟩
    · exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_insert_of_mem wx,qw⟩
  have b := (Finset.card_le_card sub).trans bound
  have erased := Finset.card_erase_add_one pd
  omega

theorem nineClientBound (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (four : (paired f).card = 4) {c w} (wd : w ∈ core K.A K.B (!c))
    (large : 9 ≤ (core K.A K.B (!c)).card) : (coreClients K f c w).card ≤ 4 := by
  obtain ⟨q,_,all⟩ := nineOwnedPencil K ho pref four wd large
  have sub : coreClients K f c w ⊆ near q ∩ core K.A K.B c := by
    intro p hp
    obtain ⟨pd,pw⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_inter.mpr ⟨near_mem.mpr (all p pw (by simpa using (coreMem.mp pd).1)),pd⟩
  exact (Finset.card_le_card sub).trans (corePencilsAtMostFour K ho pref four c q)

end Cached8101
#print axioms Cached8101.nineHasTwoBackups
#print axioms Cached8101.nineClientBound
