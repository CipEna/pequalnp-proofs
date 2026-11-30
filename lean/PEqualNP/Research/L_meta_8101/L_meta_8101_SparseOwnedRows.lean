import PEqualNP.Research.L_meta_8101.L_meta_8101_FiveSharedTenCeiling
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
def OnlyOwned (K : Candidate) (f : V → OperandId 20) (c : Bool) :=
  ∀ s ∈ freeFor K f c, Split.clients K f c s = ∅

theorem ownedWitness (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c} (only : OnlyOwned K f c)
    {p y} (pd : p ∈ core K.A K.B c) (yc : color y = !c) (yp : y ∈ vertices K.A K.B (f p)) :
    ∃ w ∈ extraOwners K f (!c), p ∈ Split.clients K f c (f w) ∧ (sector K c (f w)).erase p ⊆ near y := by
  classical
  obtain ⟨s,sp,ps,loc⟩ := localizedOwnerDestination K ho pref (coreMem.mp pd).1 yc yp
  have cl : p ∈ Split.clients K f c s := Finset.mem_filter.mpr ⟨pd,ps,y,yc,yp,loc⟩
  rcases Finset.mem_union.mp (Finset.mem_filter.mp sp).1 with sf|su
  · exact (Finset.notMem_empty p (only s sf ▸ cl)).elim
  · obtain ⟨w,wu,rfl⟩ := Finset.mem_image.mp su
    exact ⟨w,wu,cl,loc⟩

theorem ownedCover (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c} (only : OnlyOwned K f c) :
    core K.A K.B c ⊆ (extraOwners K f (!c)).biUnion (fun w => Split.clients K f c (f w)) := by
  intro p pd
  obtain ⟨y,hit,opp⟩ := otherOnOwned ho pd
  obtain ⟨w,wu,cl,_⟩ := ownedWitness K ho pref only pd (boolOpposite (Ne.symm opp)) hit
  exact Finset.mem_biUnion.mpr ⟨w,wu,cl⟩

theorem onlyOwnedOfSingle (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c j} (single : freeFor K f c = {j})
    (big : 7 ≤ (core K.A K.B c).card) : OnlyOwned K f c := by
  intro s sf
  have eq := Finset.mem_singleton.mp (single ▸ sf)
  have cover : core K.A K.B c ⊆ sector K c s := by
    intro v vd
    obtain ⟨t,_,tf,hit⟩ := corePureSign K ho vd
    exact ((Finset.mem_singleton.mp (single ▸ tf)).trans eq.symm) ▸ hit
  by_contra ne
  have bound := (Finset.card_le_card cover).trans (activeSix K f c s (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)))
  omega

theorem activeOwnerClients (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c w p}
    (om : Split.Omissions K f c) (tags : 4 ≤ (tagged f c).card) (nine : 9 ≤ (core K.A K.B c).card)
    (cl : p ∈ Split.clients K f c (f w)) :
    (coreClients K f c w).card ≤ 5 ∧ (p ∈ tagged f c → (coreClients K f c w).card ≤ 4) := by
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
  change U.card ≤ 5 ∧ (_ → U.card ≤ 4)
  refine ⟨by omega,?_⟩
  intro pt
  obtain ⟨m,mc,mp,sh⟩ := tagPartner ho pt
  rw [sh,Finset.mem_insert,Finset.mem_singleton] at hit
  have ym := hit.resolve_left (fun e => negFlip c (yc.symm.trans ((congrArg color e).trans (coreMem.mp pd).1)))
  have yt : y ∈ tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr yc,(ym ▸ mp) ▸ (Finset.mem_filter.mp pt).2⟩
  have weak : (near y ∩ D).card ≠ 4 := fun four => (Finset.mem_sdiff.mp (Split.fourSecantOwner K ho pref om tags nine four)).2 yt
  omega

theorem twoTagsSmallOwner (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) {c w}
    (two : 2 ≤ (tagged f c ∩ Split.clients K f c (f w)).card) : (coreClients K f c w).card ≤ 3 := by
  classical
  have sub : tagged f c ∩ Split.clients K f c (f w) ⊆ localizedTags K f c (f w) :=
    fun p hp => taggedClientLocalization K ho (Finset.mem_inter.mp hp).1 (Finset.mem_inter.mp hp).2
  have localCap := twoTagsBoundSector K ho (two.trans (Finset.card_le_card sub))
  have inc : coreClients K f c w ⊆ sector K c (f w) := fun p hp => Finset.mem_inter.mpr
    ⟨(Finset.mem_filter.mp hp).2,mem_sameColor.mpr (coreMem.mp (Finset.mem_filter.mp hp).1).1⟩
  exact (Finset.card_le_card inc).trans localCap

end Cached8101.Restricted
#print axioms Cached8101.Restricted.activeOwnerClients
