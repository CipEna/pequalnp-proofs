import PEqualNP.Research.L_meta_8101.L_meta_8101_NineDoubleDemand
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixSharedNineEdge
namespace Cached8101.Restricted
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near

theorem ordinaryOwnedCover (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c D j h} (broad : Broad K f c j h)
    (seven : 7 ≤ (core K.A K.B c).card) (sub : D ⊆ core K.A K.B c) (sep : Disjoint D (vertices K.A K.B h)) :
    D ⊆ (extraOwners K f (!c)).biUnion (fun w => Split.clients K f c (f w)) := by
  classical
  have all (p) (pd : p ∈ D) : ∃ w ∈ extraOwners K f (!c), p ∈ Split.clients K f c (f w) := by
    obtain ⟨s,sp,pc⟩ := routedMember K ho pref (sub pd)
    have hit := (Finset.mem_inter.mp (Finset.mem_filter.mp pc).2.1).1
    rcases Finset.mem_union.mp (Finset.mem_filter.mp sp).1 with sf|su
    · rcases broad.free s sf with rfl|rfl
      · have cover : core K.A K.B c ⊆ sector K c s := fun v vd => Finset.mem_inter.mpr
          ⟨broad.broad vd,mem_sameColor.mpr (coreMem.mp vd).1⟩
        have le := (Finset.card_le_card cover).trans (activeSix K f c s (Finset.card_pos.mpr ⟨p,pc⟩))
        omega
      · exact (Finset.disjoint_left.mp sep pd hit).elim
    · obtain ⟨w,ww,eq⟩ := Finset.mem_image.mp su
      exact ⟨w,ww,eq ▸ pc⟩
  intro p pd
  exact Finset.mem_biUnion.mpr (all p pd)

theorem normalNineTenFalse (K : Candidate) {c} (small : (core K.A K.B c).card = 9)
    (big : (core K.A K.B (!c)).card = 10) : ¬ NormalNineTen K c := by
  classical
  rintro ⟨f,j,k,h,p,q,ho,pref,five,fr,fo,pd,qd,pair⟩
  let E := (core K.A K.B c).erase p
  let D := (core K.A K.B (!c)).erase q
  let W := extraOwners K f c
  let H := vertices K.A K.B h
  let n (w : V) := (Split.clients K f (!c) (f w)).card
  have pc := (coreMem.mp pd).1
  have qc := (coreMem.mp qd).1
  have ph : p ∈ vertices K.A K.B h := pair ▸ Finset.mem_insert_self _ _
  have qh : q ∈ vertices K.A K.B h := pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have op : Owns K.A K.B p h := by
    refine ⟨ph,fun v vh vc => ?_⟩
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at vh
    exact vh.resolve_right (fun eq => negFlip c (qc.symm.trans ((congrArg color eq).symm.trans (vc.trans pc))))
  have noTag : p ∉ tagged f c := fun pt => fiveTagCannotOwnUnused K ho pref five pt (memUnused.mp fr.hu) op
  have eSep : Disjoint E H := by
    apply Finset.disjoint_left.mpr
    intro x hx xh
    obtain ⟨xp,xd⟩ := Finset.mem_erase.mp hx
    change x ∈ vertices K.A K.B h at xh
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at xh
    exact negFlip c (qc.symm.trans ((congrArg color (xh.resolve_left xp)).symm.trans (coreMem.mp xd).1))
  have dSep : Disjoint D H := by
    apply Finset.disjoint_left.mpr
    intro x hx xh
    obtain ⟨xq,xd⟩ := Finset.mem_erase.mp hx
    change x ∈ vertices K.A K.B h at xh
    rw [pair,Finset.mem_insert,Finset.mem_singleton] at xh
    exact negFlip c ((coreMem.mp xd).1.symm.trans ((congrArg color (xh.resolve_right xq)).trans pc))
  have br := broadOfMixed K ho fr ⟨q,Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr qc⟩⟩
  have br' := broadOfMixed K ho fo (by rw [Bool.not_not]; exact ⟨p,Finset.mem_inter.mpr ⟨ph,mem_sameColor.mpr pc⟩⟩)
  have cE : Clean K f c E := cleanErase K ho pref five br (fun x xd xh => by
    by_contra xp
    exact Finset.disjoint_left.mp eSep (Finset.mem_erase.mpr ⟨xp,xd⟩) xh)
  have cD : Clean K f (!c) D := cleanErase K ho pref five br' (fun x xd xh => by
    by_contra xq
    exact Finset.disjoint_left.mp dSep (Finset.mem_erase.mpr ⟨xq,xd⟩) xh)
  have ec : E.card = 8 := by dsimp only [E]; rw [Finset.card_erase_of_mem pd,small]
  have dc : D.card = 9 := by dsimp only [D]; rw [Finset.card_erase_of_mem qd,big]
  have tags := (taggedCount ho c).trans five
  have wc : W.card = 4 := by
    have diff := Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
    change W.card + (tagged f c).card = _ at diff
    omega
  have tsub : tagged f c ⊆ E := fun x xt => Finset.mem_erase.mpr ⟨fun e => noTag (e ▸ xt),taggedInCore ho pref c xt⟩
  have allT : 5 ≤ (E ∩ tagged f c).card := by rw [Finset.inter_eq_right.mpr tsub,tags]
  have cover := ordinaryOwnedCover K ho pref br' (by omega) cD.sub dSep
  have low := cleanTripleDemand K ho pref cD dc.ge (by simpa only [Bool.not_not] using wc) cover
  simp only [Bool.not_not] at low
  change 3 ≤ (W.filter fun w => 3 ≤ n w).card at low
  have cleanOpp : Clean K f (!(!c)) E := by simpa only [Bool.not_not] using cE
  have high := cleanOneTriple K ho pref (c := !c) cleanOpp (by simpa only [Bool.not_not] using allT) ec.ge
  change (E.filter fun w => 3 ≤ n w).card ≤ 1 at high
  have sub : (W.filter fun w => 3 ≤ n w) ⊆ insert p (E.filter fun w => 3 ≤ n w) := by
    intro w hw
    obtain ⟨we,tr⟩ := Finset.mem_filter.mp hw
    by_cases wp : w = p
    · exact Finset.mem_insert.mpr (.inl wp)
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨wp,(Finset.mem_sdiff.mp we).1⟩,tr⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  omega

theorem nineTenDisjoint (K : Candidate) {f : V → OperandId 20} (ho : ∀ v, Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (five : (paired f).card = 5) {c j k h}
    (fr : Frame K f c j h) (fo : Frame K f (!c) k h) (small : (core K.A K.B c).card = 9)
    (big : (core K.A K.B (!c)).card = 10) : Disjoint (core K.A K.B c) (vertices K.A K.B h) :=
  (normalizeNineTen K ho pref five fr fo small big).resolve_right (normalNineTenFalse K small big)

end Cached8101.Restricted
#print axioms Cached8101.Restricted.normalNineTenFalse
#print axioms Cached8101.Restricted.nineTenDisjoint
