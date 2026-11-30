import PEqualNP.Research.L_meta_8101.L_meta_8101_P7MarkerBudget
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices
set_option maxHeartbeats 650000
attribute [local irreducible] pureSigns unusedSigns
theorem cleanMembers {K : Candidate} {f : V→OperandId 20} {c p} (h : p∈clean K f c) :
    p∈core K.A K.B c ∧ p∉lost K f c := Finset.mem_sdiff.mp h
theorem cleanTaggedMembers {K : Candidate} {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c p} (h : p∈cleanTags K f c) :
    p∈tagged f c ∧ p∈clean K f c := by
  obtain ⟨pt,free⟩ := Finset.mem_sdiff.mp h
  exact ⟨pt,Finset.mem_sdiff.mpr ⟨taggedInCore ho pref c pt,free⟩⟩
theorem noMarkedDeletion {K : Candidate} {f : V→OperandId 20} {c p q s}
    (pc : p∈clean K f c) (qc : q∈clean K f c) (sm : s∈mixed K f c)
    (sh : p∈vertices K.A K.B s) (om : q∈omissions K c s) : False := by
  have bad (x) (xm : x∈marker K c s) : x∈lost K f c := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨s,sm,xm⟩)
  by_cases cmp : (held K c s).card≤(omissions K c s).card
  · apply (cleanMembers pc).2 (bad p ?_)
    rw [marker,if_pos cmp]
    exact Finset.mem_inter.mpr ⟨(cleanMembers pc).1,sh⟩
  · apply (cleanMembers qc).2 (bad q ?_)
    simpa only [marker,if_neg cmp] using om

theorem cleanZone (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (cap : PencilCaps K c) {p} (tag : p∈cleanTags K f c)
    {Y : Finset V} (sub : Y⊆clean K f c)
    (same : ∀s∈pureSigns K f c,p∈vertices K.A K.B s → Y⊆vertices K.A K.B s) : Y.card≤2 := by
  classical
  obtain ⟨pt,pc⟩ := cleanTaggedMembers ho pref tag
  have col : color p=c := mem_sameColor.mp (Finset.mem_filter.mp pt).1
  obtain ⟨m,mc,eq,_⟩ := tagPartner ho pt
  have mt : m∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,eq ▸ (Finset.mem_filter.mp pt).2⟩
  have md := taggedInCore ho pref (!c) mt
  have cv : Y.erase p⊆near m ∩ core K.A K.B c := by
    intro q qm
    obtain ⟨qp,qy⟩ := Finset.mem_erase.mp qm
    have qc := sub qy
    have qd := (cleanMembers qc).1
    obtain ⟨s,sp,om⟩ := localOmission K col qd qp
    by_cases so : s=f p
    · exact Finset.mem_inter.mpr ⟨omissionPencil mc (so ▸ eq ▸ (ho m).1) om,qd⟩
    rcases Finset.mem_union.mp (backupSignDestination K ho pref col (mem_positions.mp sp) so) with sf|own
    · have np : s∉pureSigns K f c := fun sm => omissionAbsent om (same s sm (mem_positions.mp sp) qy)
      exact (noMarkedDeletion pc qc (Finset.mem_sdiff.mpr ⟨sf,np⟩) (mem_positions.mp sp) om).elim
    · obtain ⟨u,um,us⟩ := Finset.mem_image.mp own
      have ucol := (coreMem.mp (Finset.mem_sdiff.mp um).1).1
      have qu := omissionPencil ucol (us ▸ (ho u).1) om
      exact ((cleanMembers qc).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u,um,Finset.mem_inter.mpr ⟨qu,qd⟩⟩))).elim
  have lim := (Finset.card_le_card cv).trans ((intersections _ _).le.trans (cap.matched m md).le)
  rw [Finset.card_erase_eq_ite] at lim
  split at lim <;> omega

theorem cleanTwo (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (cap : PencilCaps K c) (two : (pureSigns K f c).card=2) :
    (clean K f c).card≤4 ∨ (cleanTags K f c).card≤2 := by
  classical
  let A := clean K f c
  let T := cleanTags K f c
  let H (s) := A ∩ vertices K.A K.B s
  obtain ⟨j,t,_,ids⟩ := Finset.card_eq_two.mp two
  have inside : T⊆A := fun _ pm => (cleanTaggedMembers ho pref pm).2
  have cv : A⊆H j ∪ H t := by
    intro p pm
    obtain ⟨s,sm,_,ph⟩ := corePureSign K ho (cleanMembers (show p∈clean K f c from pm)).1
    rcases Finset.mem_insert.mp (ids ▸ sm) with eq|eq
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨pm,eq ▸ (Finset.mem_inter.mp ph).1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨pm,Finset.mem_singleton.mp eq ▸ (Finset.mem_inter.mp ph).1⟩)
  have force (x y) (order : pureSigns K f c={x,y}) (wide : 3≤(H x).card) : T⊆H y := by
    intro p pt
    apply Finset.mem_inter.mpr; refine ⟨inside pt,?_⟩
    by_contra out
    have bound := cleanZone K ho pref cap pt (show H x⊆A from Finset.inter_subset_left) (by
      intro s sm hp; rcases Finset.mem_insert.mp (order ▸ sm) with eq|eq
      · exact eq ▸ Finset.inter_subset_right
      · exact (out (Finset.mem_singleton.mp eq ▸ hp)).elim)
    omega
  have rev : pureSigns K f c={t,j} := by rw [ids,Finset.pair_comm]
  have mass := (Finset.card_le_card cv).trans (Finset.card_union_le _ _)
  change A.card≤4 ∨ T.card≤2
  by_contra! high
  have both : T⊆H j ∧ T⊆H t := by
    by_cases w : 3≤(H j).card
    · have tS := force j t ids w
      exact ⟨force t j rev ((show 3≤T.card from high.2).trans (Finset.card_le_card tS)),tS⟩
    · have jS := force t j rev (by omega)
      exact ⟨jS,force j t ids ((show 3≤T.card from high.2).trans (Finset.card_le_card jS))⟩
  obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  have bound := cleanZone K ho pref cap pm inside (by
    intro s sm _; rcases Finset.mem_insert.mp (ids ▸ sm) with eq|eq
    · exact eq ▸ both.1.trans Finset.inter_subset_right
    · exact Finset.mem_singleton.mp eq ▸ both.2.trans Finset.inter_subset_right)
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.cleanTwo
