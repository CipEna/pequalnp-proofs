import PEqualNP.Research.L_meta_8101.L_meta_8101_P9CrownProfile
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns vertices
set_option maxHeartbeats 700000
structure LabelRoute (K : Candidate) (f : V→OperandId 20) (c : Bool) {U : Finset (OperandId 20)}
    (D : Packing (tagged f c) (tagged f (!c)) U) : Prop where
  pool : U⊆freeFor K f c
  active : ∀s∈U,(D.group s).Nonempty
  member : ∀p∈tagged f c,p∈vertices K.A K.B (D.label p)
  same : ∀p∈tagged f c,f (D.mate p)=f p
  contains : ∀p∈tagged f c,∀q∈tagged f c,q∈vertices K.A K.B (D.label p) → q≠p → q∈near (D.mate p)
  only : ∀p∈tagged f c,∀s∈positions K.A K.B p,s≠f p → s∈freeFor K f c

theorem fullRoute (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (full : core K.A K.B (!c)=tagged f (!c)) :
    ∃(U : Finset (OperandId 20)) (D : Packing (tagged f c) (tagged f (!c)) U),LabelRoute K f c D := by
  have empty : unpairedCoreSigns K f c=∅:=by unfold unpairedCoreSigns; rw [full,Finset.sdiff_self,Finset.image_empty]
  classical
  let T:=tagged f c
  let M:=tagged f (!c)
  let J:=freeFor K f c
  let H (s : OperandId 20):=T∩vertices K.A K.B s
  have ex (p : V) : ∃s m,p∈T → s∈J ∧ p∈vertices K.A K.B s ∧ m∈M ∧ f m=f p ∧
      ∀q∈T,q∈vertices K.A K.B s → q≠p → q∈near m := by
    by_cases pt : p∈T
    · obtain ⟨s,sm,ps,m,mt,eq,loc⟩:=exposedWitness K ho pref (Finset.Subset.refl T) (Finset.empty_subset (sameColor (!c)))
        (fun _ _ y ym => (Finset.notMem_empty y ym).elim) pt
      have sub:= (Finset.mem_filter.mp sm).1
      have sj : s∈J:=by
        rw [empty,Finset.union_empty] at sub; exact sub
      exact ⟨s,m,fun _ => ⟨sj,ps,mt,eq,loc⟩⟩
    · exact ⟨(0,false),p,fun h => (pt h).elim⟩
  choose lab mate h using ex
  let U:=T.image lab
  have uj : U⊆J:=Finset.image_subset_iff.mpr (fun p pt => (h p pt).1)
  have mi : Set.InjOn mate ↑T:=by
    intro p pt q qt eq
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have qc:=mem_sameColor.mp (Finset.mem_filter.mp qt).1
    exact sameOwnerInjective ho (pc.trans qc.symm)
      ((h p pt).2.2.2.1.symm.trans ((congrArg f eq).trans (h q qt).2.2.2.1))
  let D : Packing T M U:=⟨lab,mate,fun _ pt => Finset.mem_image_of_mem lab pt,
    fun p pt => (h p pt).2.2.1,mi,fun p pt q qt eq ne => (h p pt).2.2.2.2 q qt (eq ▸ (h q qt).2.1) ne⟩
  refine ⟨U,D,uj,?_,fun p pt => (h p pt).2.1,fun p pt => (h p pt).2.2.2.1,fun p pt => (h p pt).2.2.2.2,?_⟩
  · intro s sm; obtain ⟨p,pt,ps⟩:=Finset.mem_image.mp sm
    exact ⟨p,Finset.mem_filter.mpr ⟨pt,ps⟩⟩
  · intro p pt s sp diff
    have h:=backupSignDestination K ho pref (mem_sameColor.mp (Finset.mem_filter.mp pt).1) (mem_positions.mp sp) diff
    simpa only [empty,Finset.union_empty] using h

theorem largeUnused (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c U} {D : Packing (tagged f c) (tagged f (!c)) U}
    (r : LabelRoute K f c D) {d} (cap : ∀m∈tagged f (!c),degree (tagged f c) m≤d)
    (large : (pureSigns K f c).card*(1+d)<(tagged f c).card) : ∃s∈pureSigns K f c,s∉U := by
  classical
  let T:=tagged f c
  let P:=pureSigns K f c
  let H (s : OperandId 20):=T∩vertices K.A K.B s
  have cv : T⊆P.biUnion H:=by
    intro p pt; obtain ⟨s,ps,_,hs⟩:=corePureSign K ho (taggedInCore ho pref c pt)
    exact Finset.mem_biUnion.mpr ⟨s,ps,Finset.mem_inter.mpr ⟨pt,(Finset.mem_inter.mp hs).1⟩⟩
  have demand:=(Finset.card_le_card cv).trans Finset.card_biUnion_le
  by_contra! all
  have bound (s) (sm : s∈P) : (H s).card≤1+d := by
    obtain ⟨p,pg⟩:=r.active s (all s sm)
    obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
    have ph : p∈H s:=Finset.mem_inter.mpr ⟨pt,ps ▸ r.member p pt⟩
    have into : (H s).erase p⊆T.filter (fun q => q∈near (D.mate p)):=by
      intro q qm; obtain ⟨ne,qh⟩:=Finset.mem_erase.mp qm
      obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qh
      exact Finset.mem_filter.mpr ⟨qt,r.contains p pt q qt (by rw [ps]; exact qs) ne⟩
    have le:=Finset.card_le_card into; change _≤degree T (D.mate p) at le
    have h:=cap _ (D.mates p pt); change degree T (D.mate p)≤d at h
    have sz:=Finset.card_erase_add_one ph; omega
  have total:=Finset.sum_le_sum bound
  rw [Finset.sum_const,smul_eq_mul] at total
  exact (Nat.not_le_of_lt large) (demand.trans total)
end Cached8101.Cross
#print axioms Cached8101.Cross.fullRoute
#print axioms Cached8101.Cross.largeUnused
