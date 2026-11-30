import PEqualNP.Research.L_meta_8101.L_meta_8101_NineElevenRoutes
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)

theorem activeOwnedLane (K : Candidate) (f : V → OperandId 20) {c s p}
    (dst : s ∈ freeFor K f c ∪ unpairedCoreSigns K f c) (cl : p ∈ Split.clients K f c s) :
    s ∈ pencilDestinations K f c := by
  classical
  obtain ⟨_,y,yc,_,loc⟩ := (show Split.routes K f c s p from (Finset.mem_filter.mp cl).2)
  refine Finset.mem_filter.mpr ⟨dst,p,y,yc,?_⟩
  intro q qs
  by_cases eq : q = p
  · exact Finset.mem_insert.mpr (.inl eq)
  · exact Finset.mem_insert_of_mem (loc (Finset.mem_erase.mpr ⟨eq,qs⟩))

theorem nineElevenFalse (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5)
    (c : Bool) (eleven : (core K.A K.B c).card = 11) (nine : (core K.A K.B (!c)).card = 9) : False := by
  classical
  obtain ⟨j,h,lay⟩ := nineElevenRouting K ho pref five c eleven nine
  let U := unpairedCoreSigns K f c
  let P := pencilDestinations K f c
  let W := extraOwners K f c
  let J := sector K c j
  let S := core K.A K.B c \ J
  let L := Split.clients K f c
  let T := tagged f c
  have tags := (taggedCount ho c).trans five
  have oppTags := (taggedCount ho (!c)).trans five
  have opCount : (extraOwners K f (!c)).card + (tagged f (!c)).card = _ := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref (!c))
  have uc : U.card ≤ 4 := Finset.card_image_le.trans (by change (extraOwners K f (!c)).card ≤ 4; omega)
  have jp : j ∈ P := by
    by_contra out
    have sub : P ⊆ U := fun s sp => (Finset.mem_insert.mp (lay.routes sp)).resolve_left (fun e => out (e ▸ sp))
    have need := (liftedDemand K ho pref c sub).1
    have cap := incidenceCap U (fun s => (L s).card) 2 (fun s su => (lay.two s su).le)
    change _ ≤ ∑ s ∈ U, (L s).card at need
    omega
  have clientSector (s) : L s ⊆ sector K c s := fun p hp => (Finset.mem_filter.mp hp).2.1
  have small {s p} (sp : s ∈ P) (pc : p ∈ L s) (pu : p ∈ W) : (sector K c s).card ≤ 2 := by
    by_contra! many
    have low := threeUnpairedTargets K ho pref five lay eleven nine pu
    have route := Split.allOnUniqueLane K ho pref (Split.memLanes.mpr ⟨sp,pc⟩) (lay.unique p (Finset.mem_filter.mp pc).1)
    have er := Finset.card_erase_add_one (clientSector s pc)
    have up := (Finset.card_le_card route).trans (Split.targetsSmall K f c s p (by omega))
    omega
  have localizedCap (s) (two : 2 ≤ (L s).card) (all : L s ⊆ T) : (sector K c s).card ≤ 3 := by
    have sub : L s ⊆ localizedTags K f c s := fun p hp => taggedClientLocalization K ho (all hp) hp
    exact twoTagsBoundSector K ho (two.trans (Finset.card_le_card sub))
  have j3 : (L j).card = 3 := lay.three
  have jtag : L j ⊆ T := by
    intro p pc
    by_contra nt
    have pu : p ∈ W := Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp pc).1,nt⟩
    have b := small jp pc pu
    have le := Finset.card_le_card (clientSector j)
    omega
  have js : J.card ≤ 3 := localizedCap j (by omega) jtag
  have eq : L j = J := Finset.eq_of_subset_of_card_le (clientSector j) (by omega)
  have jt : J ⊆ T := eq ▸ jtag
  have sc : 8 ≤ S.card := by
    have low := Finset.card_le_card_sdiff_add_card (s := core K.A K.B c) (t := J)
    change 8 ≤ (core K.A K.B c \ J).card
    omega
  have broad : S ⊆ vertices K.A K.B h := by
    intro p ps
    obtain ⟨pd,out⟩ := Finset.mem_sdiff.mp ps
    obtain ⟨s,_,sf,has⟩ := corePureSign K ho pd
    rcases lay.free s sf with sj|sh
    · exact (out (show p ∈ sector K c j from sj ▸ has)).elim
    · exact sh ▸ (Finset.mem_inter.mp has).1
  have need (p) (pu : p ∈ W) : 2 ≤ (backupsOf K f c p).card := by
    obtain ⟨pd,nt⟩ := Finset.mem_sdiff.mp pu
    have ps : p ∈ S := Finset.mem_sdiff.mpr ⟨pd,fun pj => nt (jt pj)⟩
    have row := rowOnFreeBlock K ho pref (Finset.sdiff_subset : S ⊆ core K.A K.B c) ps (by
      intro s sf hit
      rcases lay.free s sf with sj|sh
      · exact (nt (jt (Finset.mem_inter.mpr ⟨sj ▸ hit,mem_sameColor.mpr (coreMem.mp pd).1⟩))).elim
      · exact sh ▸ broad)
    by_contra! few
    have thin := eightRowThin K row sc (by omega)
    have sub : coreClients K f (!c) p ⊆ sector K (!c) (f p) := by
      intro z hz
      obtain ⟨zd,hit⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (coreMem.mp zd).1⟩
    have cap := (Finset.card_le_card sub).trans thin
    have big := threeUnpairedTargets K ho pref five lay eleven nine pu
    omega
  have maxTwo (w) (wu : w ∈ extraOwners K f (!c)) : (W.filter fun p => p ∈ vertices K.A K.B (f w)).card ≤ 2 := by
    let s := f w
    let R := W.filter fun p => p ∈ vertices K.A K.B s
    have su : s ∈ U := Finset.mem_image.mpr ⟨w,wu,rfl⟩
    have inc : R ⊆ sector K c s := by
      intro p hp
      obtain ⟨pu,hit⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_inter.mpr ⟨hit,mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp pu).1).1⟩
    change R.card ≤ 2
    by_cases all : L s ⊆ T
    · have two : (L s).card = 2 := lay.two s su
      have cap := localizedCap s two.ge all
      obtain ⟨p,pc⟩ := Finset.card_pos.mp (show 0 < (L s).card by omega)
      have sub : R ⊆ (sector K c s).erase p := by
        intro q hq
        exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2 (e ▸ all pc),inc hq⟩
      have er := Finset.card_erase_add_one (clientSector s pc)
      exact (Finset.card_le_card sub).trans (by omega)
    · obtain ⟨p,pc,nt⟩ := Finset.not_subset.mp all
      have dst := activeOwnedLane K f (Finset.mem_union_right _ su) pc
      exact (Finset.card_le_card inc).trans (small dst pc (Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp pc).1,nt⟩))
  have cnt : W.card + (tagged f c).card = (core K.A K.B c).card := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  have a := Finset.sum_le_sum (s := W) need
  simp only [Finset.sum_const,smul_eq_mul] at a
  have b := incidenceCap (extraOwners K f (!c)) (fun w => (W.filter fun p => p ∈ vertices K.A K.B (f w)).card) 2 maxTwo
  have flip := unpairedOverlap K f c W
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.nineElevenFalse
