import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Rectangles
namespace Cached8101.Cross
open SixCore (core taggedInCore)
open Restricted (omissions localOmission omissionPencil omissionAbsent twoSpares doubleOmitCap tightTagCannotOwnUnused)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 850000
noncomputable def tagOmit (K : Candidate) (f : V→OperandId 20) (c : Bool) (s : OperandId 20) :=
  tagged f c ∩ omissions K c s
noncomputable def spares (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  mixed K f c ∪ unpairedCoreSigns K f c
noncomputable def wideSpares (K : Candidate) (f : V→OperandId 20) (c : Bool) :=
  (spares K f c).filter fun s => 2≤(tagOmit K f c s).card

theorem hitNotOmit {K : Candidate} {f : V→OperandId 20} {c s p}
    (h : p∈tagHeld K f c s) : p∉tagOmit K f c s := fun z => omissionAbsent (Finset.mem_inter.mp z).2 (Finset.mem_inter.mp h).2

theorem wideAvoidsOtherTags (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c s}
    (wide : s∈wideSpares K f c) : tagHeld K f (!c) s=∅ := by
  classical
  obtain ⟨dest,sz⟩:=Finset.mem_filter.mp wide
  have oc:=Finset.card_le_card (Finset.inter_subset_right (s₁:=tagged f c) (s₂:=omissions K c s))
  have thin : (sector K (!c) s).card≤1:=by
    by_contra! two; have h:=doubleOmitCap K (d:=c) (s:=s) two
    change 2≤(tagged f c∩omissions K c s).card at sz; omega
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q qm
  obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qm
  have qc:=mem_sameColor.mp (Finset.mem_filter.mp qt).1
  have ord : Owns K.A K.B q s:=by
    refine ⟨qs,fun p ps col => ?_⟩
    exact (Finset.card_le_one.mp thin) p (Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr (col.trans qc)⟩)
      q (Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr qc⟩)
  rcases Finset.mem_union.mp dest with mix|extra
  · exact tightTagCannotOwnUnused K ho pref tight qt (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mix).1).1 ord
  · obtain ⟨u,um,us⟩:=Finset.mem_image.mp extra
    obtain ⟨ud,ut⟩:=Finset.mem_sdiff.mp um
    have eq:=ord.2 u (us ▸ (ho u).1) ((SixCore.coreMem.mp ud).1.trans qc.symm)
    exact ut (eq ▸ qt)

structure MarkerRows (K : Candidate) (f : V→OperandId 20) (c : Bool) where
  mate : V→V
  choices : V→Finset (OperandId 20)
  mates : ∀p∈tagged f c,mate p∈tagged f (!c)
  unique : Set.InjOn mate ↑(tagged f c)
  width : ∀p∈tagged f c,(choices p).card≤2
  dest : ∀p∈tagged f c,∀j∈choices p,j∈spares K f c ∧ p∈tagHeld K f c j
  cover : ∀p∈tagged f c,(tagged f c).erase p⊆near (mate p) ∪ (choices p).biUnion (tagOmit K f c)

theorem uniqueRows (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (one : (pureSigns K f c).card=1) : Nonempty (MarkerRows K f c) := by
  classical
  obtain ⟨j,js⟩:=Finset.card_eq_one.mp one
  have jp : j∈pureSigns K f c:=js ▸ Finset.mem_singleton_self _
  have broad {p : V} (pt : p∈tagged f c) : p∈vertices K.A K.B j:=by
    obtain ⟨s,sp,_,hm⟩:=corePureSign K ho (taggedInCore ho pref c pt)
    exact (Finset.mem_singleton.mp (js ▸ sp)) ▸ (Finset.mem_inter.mp hm).1
  let T:=tagged f c
  let J (p : V):=((positions K.A K.B p).erase (f p)).erase j
  have mate (p : V) : ∃m,p∈T → m∈tagged f (!c) ∧ f m=f p := by
    by_cases pt : p∈T
    · obtain ⟨m,mc,eq,_⟩:=tagPartner ho pt
      exact ⟨m,fun _ => ⟨Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,eq ▸ (Finset.mem_filter.mp pt).2⟩,eq⟩⟩
    · exact ⟨p,fun h => (pt h).elim⟩
  choose m hm using mate
  have fj (p) : f p≠j:=memUnused.mp (Finset.mem_sdiff.mp (pureSubsetFree jp)).1 p
  refine ⟨m,J,fun p pt => (hm p pt).1,?_,?_,?_,?_⟩
  · intro p pt q qt eq
    exact sameOwnerInjective ho ((mem_sameColor.mp (Finset.mem_filter.mp pt).1).trans (mem_sameColor.mp (Finset.mem_filter.mp qt).1).symm)
      ((hm p pt).2.symm.trans ((congrArg f eq).trans (hm q qt).2))
  · intro p pt
    exact twoSpares K (mem_positions.mpr (ho p).1) (mem_positions.mpr (broad pt)) (fj p)
  · intro p pt s sh
    obtain ⟨sj,so⟩:=Finset.mem_erase.mp sh; obtain ⟨sf,sp⟩:=Finset.mem_erase.mp so
    refine ⟨?_,Finset.mem_inter.mpr ⟨pt,mem_positions.mp sp⟩⟩
    rcases Finset.mem_union.mp (backupSignDestination K ho pref (mem_sameColor.mp (Finset.mem_filter.mp pt).1) (mem_positions.mp sp) sf) with free|extra
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨free,fun h => sj (Finset.mem_singleton.mp (js ▸ h))⟩)
    · exact Finset.mem_union_right _ extra
  · intro p pt b bh
    obtain ⟨bp,bt⟩:=Finset.mem_erase.mp bh
    obtain ⟨s,sp,om⟩:=localOmission K (mem_sameColor.mp (Finset.mem_filter.mp pt).1) (taggedInCore ho pref c bt) bp
    by_cases eq : s=f p
    · apply Finset.mem_union_left
      exact omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp (hm p pt).1).1)
        (by rw [eq,←(hm p pt).2]; exact (ho _).1) om
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr
        ⟨fun e => omissionAbsent om (e ▸ broad bt),Finset.mem_erase.mpr ⟨eq,sp⟩⟩,Finset.mem_inter.mpr ⟨bt,om⟩⟩)
end Cached8101.Cross
#print axioms Cached8101.Cross.wideAvoidsOtherTags
#print axioms Cached8101.Cross.uniqueRows
