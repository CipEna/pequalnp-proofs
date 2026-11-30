import PEqualNP.Research.L_meta_8101.L_meta_8101_P10NineClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9LargerCores
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 950000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {U : Finset (OperandId 20)}
    {D : Packing (tagged f c) (tagged f (!c)) U}
theorem unusedByBudget (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f)
    (few : (pureSigns K f c).card<U.card)
    (budget : edges (tagged f c) (tagged f (!c))+4*U.card+2*(pureSigns K f c).card<4*(tagged f c).card+2) :
    ∃s∈pureSigns K f c,s∉U := by
  classical
  let T:=tagged f c
  let P:=pureSigns K f c
  let H (s : OperandId 20):=T∩vertices K.A K.B s
  have cv : T⊆P.biUnion H:=by
    intro p pt; obtain ⟨s,ps,_,hs⟩:=corePureSign K ho (taggedInCore ho pref c pt)
    exact Finset.mem_biUnion.mpr ⟨s,ps,Finset.mem_inter.mpr ⟨pt,(Finset.mem_inter.mp hs).1⟩⟩
  by_contra! all
  have gain:=D.visitorsGainTwo H P all (fun s p pg => by
    obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
    exact Finset.mem_inter.mpr ⟨pt,ps ▸ r.member p pt⟩) (fun _ => Finset.inter_subset_left) r.active
    (fun s p pg q qh ne => by
      obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg; obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qh
      exact r.contains p pt q qt (ps ▸ qs) ne) cv few
  change 4*(tagged f c).card+_+2≤_+4*U.card+2*(pureSigns K f c).card at gain; omega

structure ActualCrown (K : Candidate) (f : V→OperandId 20) (c : Bool) (U : Finset (OperandId 20))
    (D : Packing (tagged f c) (tagged f (!c)) U) (big : OperandId 20) : Prop where
  route : LabelRoute K f c D
  pure : big∈pureSigns K f c
  pool : insert big U=freeFor K f c
  tight : TightGroups D
  size : U.card=4
  two : ∀j∈U,2≤(D.group j).card

theorem budgetCrown (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (k : (paired f).card=9)
    (pc : (pureSigns K f c).card≤2) (fc : (freeFor K f c).card=5)
    (z : edges (tagged f c) (tagged f (!c))≤13) : ∃big,ActualCrown K f c U D big := by
  classical
  have tc:=(taggedCount ho c).trans k
  have slots:=(Finset.card_le_card r.pool).trans fc.le
  have base:=D.energyBounds.2
  obtain ⟨big,bp,out⟩:=unusedByBudget r ho pref (by omega) (by omega)
  have incl : insert big U⊆freeFor K f c:=Finset.insert_subset_iff.mpr ⟨pureSubsetFree bp,r.pool⟩
  have count:=Finset.card_le_card incl; rw [Finset.card_insert_of_notMem out,fc] at count
  have crown:=D.nineCrown tc (by omega) z
  have eqF : insert big U=freeFor K f c:=Finset.eq_of_subset_of_card_le incl (by rw [Finset.card_insert_of_notMem out,fc,crown.1])
  have two (j) (ju : j∈U) : 2≤(D.group j).card:=by
    let L:=U.filter (fun s => (D.group s).card=2); let R:=U.filter (fun s => (D.group s).card=3)
    have dis : Disjoint L R:=Finset.disjoint_left.mpr (fun s sl sr => by
      have l:=(Finset.mem_filter.mp sl).2; have t:=(Finset.mem_filter.mp sr).2; omega)
    have un : L∪R=U:=by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint dis,crown.1]
      change 4≤(U.filter _).card+(U.filter _).card; omega
    rcases Finset.mem_union.mp (un.ge ju) with h|h <;> have hh:=(Finset.mem_filter.mp h).2 <;> omega
  refine ⟨big,r,bp,eqF,?_,crown.1,two⟩
  intro s sm; have h:=two s sm; rw [tc,crown.1]; omega

theorem ActualCrown.mixedEq {big} (C : ActualCrown K f c U D big) : U \ pureSigns K f c=mixed K f c := by
  ext s; change (s∈U \ pureSigns K f c) ↔ s∈freeFor K f c \ pureSigns K f c
  simp only [Finset.mem_sdiff]; constructor
  · rintro ⟨su,sp⟩; exact ⟨C.route.pool su,sp⟩
  · rintro ⟨sf,sp⟩; rcases Finset.mem_insert.mp (C.pool.ge sf) with rfl|su
    · exact (sp C.pure).elim
    · exact ⟨su,sp⟩

/-- Two forced pencil markers have at most one common opposite carrier in the projective plane. -/
theorem singleAcross (r : LabelRoute K f c D) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) (tight : TightGroups D) {big}
    (pool : freeFor K f c⊆insert big U) {s j} (su : s∈U) (ju : j∈U) (js : j≠s) (jp : j∉pureSigns K f c)
    (two : 2≤(D.group j).card) :
    (sector K (!c) s).card≤1 := by
  classical
  obtain ⟨b,bb,d,dd,ne⟩:=Finset.one_lt_card.mp two
  have hits (h) (hg : h∈D.group j) (q) (qm : q∈sector K (!c) s) : q∈near h := by
    obtain ⟨ht,hl⟩:=Finset.mem_filter.mp hg
    have F:=otherGroupForces r ho pref tight pool su ht (fun e => js (hl.symm.trans e)) (hl ▸ jp)
    have qc:=mem_sameColor.mp (Finset.mem_inter.mp qm).2
    have hc:=mem_sameColor.mp (Finset.mem_filter.mp ht).1
    exact forcedCarrier K F (Finset.mem_inter.mp qm).1 (fun eq => negFlip c (qc.symm.trans (eq.trans hc)))
  exact (Finset.card_le_card (show sector K (!c) s⊆near b∩near d from
    fun q qm => Finset.mem_inter.mpr ⟨hits b bb q qm,hits d dd q qm⟩)).trans (commonSmall _ _ ne)

end Cached8101.Cross
#print axioms Cached8101.Cross.budgetCrown
#print axioms Cached8101.Cross.singleAcross
