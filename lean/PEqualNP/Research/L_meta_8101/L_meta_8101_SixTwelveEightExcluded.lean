import PEqualNP.Research.L_meta_8101.L_meta_8101_ThreePositionPencil
import PEqualNP.Research.L_meta_8101.L_meta_8101_UniquePureEleven
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core paired vertices near
theorem sixTwelveEight (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (six : (paired f).card=6) {c} (a : (core K.A K.B c).card=12) (b : (core K.A K.B (!c)).card=8) : False := by
  classical
  obtain ⟨tr⟩ := twelveRouting K ho pref a b
  let F := freeFor K f (!c)
  let W := unpairedCoreSigns K f (!c)
  let Q := pureSigns K f c
  let P := pureSigns K f (!c)
  have nonempty (d) (pos : 0<(core K.A K.B d).card) : (pureSigns K f d).Nonempty := by
    obtain ⟨p,pm⟩ := Finset.card_pos.mp pos
    obtain ⟨j,h,_⟩ := corePureSign K ho pm
    exact ⟨j,h⟩
  have qp : 0<Q.card := Finset.card_pos.mpr (nonempty c (by omega))
  have pp : 0<P.card := Finset.card_pos.mpr (nonempty (!c) (by omega))
  have qtwo : 2≤Q.card := by
    by_contra! few
    obtain ⟨j,one⟩ := Finset.card_eq_one.mp (show Q.card=1 by omega)
    have tags := taggedCount ho c
    have hi := uniquePureEleven K ho pref one (by omega)
    omega
  have pb := poolSizeBound K ho pref c
  change (activePool K f c).card + P.card + 2 ≤ _ at pb
  have trade := productivePoolBudget K ho pref c
  obtain ⟨j,one⟩ := Finset.card_eq_one.mp (show P.card=1 by omega)
  have jp : j∈P := one ▸ Finset.mem_singleton_self j
  have jf : j∈F := pureSubsetFree jp
  have broad : core K.A K.B (!c) ⊆ sector K (!c) j := by
    have cv := pureCovers K ho (!c)
    change _ ⊆ P.biUnion _ at cv
    simpa only [one,Finset.singleton_biUnion] using cv
  have part := freePartition K f (!c)
  simp only [Bool.not_not] at part
  change F.card+Q.card=_ at part
  have holes : (unusedSigns f).card+2=(paired f).card := sharedUnusedCount ho
  have twoF : F.card≤2 := by omega
  have wc : W.card≤6 := by
    have sub := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    have tags := taggedCount ho c
    simp only [W,unpairedCoreSigns,Bool.not_not]
    exact Finset.card_image_le.trans (by omega)
  have small (s) (sm : s∈W) : (sector K (!c) s).card≤1 := by
    change s∈(core K.A K.B (!(!c)) \ tagged f (!(!c))).image f at sm
    simp only [Bool.not_not] at sm
    obtain ⟨w,wm,rfl⟩ := Finset.mem_image.mp sm
    exact tr.thin w (Finset.mem_sdiff.mp wm).1
  let B := W.biUnion (sector K (!c))
  have lim : B.card≤6 := (Finset.card_biUnion_le_card_mul W _ 1 small).trans (by omega)
  obtain ⟨p,pd,miss⟩ := Finset.exists_mem_notMem_of_card_lt_card (show B.card<(core K.A K.B (!c)).card by omega)
  have pc := (coreMem.mp pd).1
  have dest (s) (ps : p∈vertices K.A K.B s) (ne : s≠f p) : s∈F := by
    have pool := backupSignDestination K ho pref pc ps ne
    exact (Finset.mem_union.mp pool).resolve_right (fun sw => miss (Finset.mem_biUnion.mpr ⟨s,sw,Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr pc⟩⟩))
  obtain ⟨h,hm,ph⟩ := routedMember K ho pref pd
  have hsec : p∈sector K (!c) h := (Finset.mem_filter.mp ph).2.1
  have hmem := (Finset.mem_inter.mp hsec).1
  have hf : h∈F := by
    have pool : h ∈ F ∪ W := (Finset.mem_filter.mp hm).1
    exact (Finset.mem_union.mp pool).resolve_right (fun sw => miss (Finset.mem_biUnion.mpr ⟨h,sw,hsec⟩))
  have hj : h≠j := by
    intro e
    have npos := Finset.card_pos.mpr (show (Split.clients K f (!c) h).Nonempty from ⟨p,ph⟩)
    have s6 := activeSix K f (!c) h npos
    have v := Finset.card_le_card broad
    rw [e] at s6
    omega
  have only (s) (sp : s∈positions K.A K.B p) : s=f p ∨ s=j ∨ s=h := by
    by_cases e : s=f p
    · exact .inl e
    by_cases sj : s=j
    · exact .inr (.inl sj)
    have er := Finset.card_erase_add_one jf
    exact .inr (.inr (Finset.card_le_one.mp (show (F.erase j).card≤1 by omega) s
      (Finset.mem_erase.mpr ⟨sj,dest s (mem_positions.mp sp) e⟩) h (Finset.mem_erase.mpr ⟨hj,hf⟩)))
  have onlyThin := (spareMustBeThin K ho pd b.ge (broad.trans Finset.inter_subset_left) only).2
  simp only [Bool.not_not] at onlyThin
  have notPureB : h∉pureSigns K f (!c) := fun hp => hj (Finset.mem_singleton.mp (one ▸ hp))
  have hu := (Finset.mem_sdiff.mp hf).1
  have hpool : h∈activePool K f c := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,notPureB⟩)
  have thinC : Split.clients K f c h ⊆ sector K c h := fun v hv => (Finset.mem_filter.mp hv).2.1
  have nc := (Finset.card_le_card thinC).trans onlyThin
  have eq : h=tr.idle := by by_contra e; have := tr.others h hpool e; omega
  have bigQ (s) (sm : s∈Q) : (sector K c s).card≤5 := by
    have ne : s≠h := fun e => negFlip c (pc.symm.trans (mem_sameColor.mp ((Finset.mem_filter.mp sm).2.2 (e ▸ hmem))))
    have active := tr.others s (Finset.mem_union_left _ (pureSubsetFree sm)) (ne ∘ (fun t => t.trans eq.symm))
    exact sectorFiveOfTwo K f c s (by omega)
  have pureCap := (Finset.card_le_card (pureCovers K ho c)).trans (Finset.card_biUnion_le_card_mul Q _ 5 bigQ)
  have two : 2≤F.card := Finset.one_lt_card.mpr ⟨h,hf,j,jf,hj⟩
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.sixTwelveEight
