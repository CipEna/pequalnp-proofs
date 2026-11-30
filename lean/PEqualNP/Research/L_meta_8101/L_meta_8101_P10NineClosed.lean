import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ForcedGroups
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 950000
theorem nineThirteenClosed (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (a : (core K.A K.B (!c)).card=9) (b : (core K.A K.B c).card=10)
    (e : edges (core K.A K.B (!c)) (core K.A K.B c)=13) (k : (paired f).card=9) : False := by
  classical
  let A:=core K.A K.B (!c); let B:=core K.A K.B c
  let T:=tagged f c; let M:=tagged f (!c)
  let F:=freeFor K f c; let P:=pureSigns K f c
  have tc : T.card=9 := (taggedCount ho c).trans k
  have mc : M.card=9 := (taggedCount ho (!c)).trans k
  have tm : T⊆B:=taggedInCore ho pref _
  have mm : M⊆A:=taggedInCore ho pref _
  have full : A=M:=(Finset.eq_of_subset_of_card_le mm (a.trans mc.symm).le).symm
  have ap : A⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have cap (y) (ya : y∈A) : degree T y≤3:=by
    have tab:=selectedDegree bp ap ya
    rw [symmetric B A,e,b,a] at tab
    exact (Packing.degreeMono tm _).trans ((by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ tab)
  have bud : edges T M≤13:=(edgesMono tm mm).trans ((symmetric B A).trans e).le
  have prev:=nineAtThirteen K ho pref a (by simpa only [Bool.not_not] using b) (by simpa only [Bool.not_not] using e) k
  simp only [Bool.not_not] at prev
  have op:=nineThirteenLive K ho pref a (by simpa only [Bool.not_not] using b) (by simpa only [Bool.not_not] using e) k
  have pc : P.card=2:=prev.1
  have holes : (unusedSigns f).card+2=(paired f).card:=by unfold unusedSigns; exact sharedUnusedCount ho
  have part:=freePartition K f c
  have szF : F.card=5:=by have h:=op.2.1; change F.card+_=_ at part; omega
  obtain ⟨U,D,route⟩:=fullRoute K ho pref c full
  obtain ⟨big,bp',out⟩:=largeUnused K ho pref route (d:=3) (fun y ym => cap y (mm ym))
    (by change P.card*4<T.card; omega)
  have pool : U⊆F:=route.pool
  have bf : big∈F:=pureSubsetFree bp'
  have incl : insert big U⊆F:=Finset.insert_subset_iff.mpr ⟨bf,pool⟩
  have count:=Finset.card_le_card incl; rw [Finset.card_insert_of_notMem out,szF] at count
  have crown:=D.nineCrown tc (by omega) bud
  have eqF : insert big U=F:=Finset.eq_of_subset_of_card_le incl (by rw [Finset.card_insert_of_notMem out,szF,crown.1])
  have two (j) (ju : j∈U) : 2≤(D.group j).card:=by
    let L:=U.filter (fun s => (D.group s).card=2); let R:=U.filter (fun s => (D.group s).card=3)
    have dis : Disjoint L R:=Finset.disjoint_left.mpr (fun s sl sr => by
      have l:=(Finset.mem_filter.mp sl).2; have r:=(Finset.mem_filter.mp sr).2; omega)
    have un : L∪R=U:=by
      apply Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint dis,crown.1]
      change 4≤(U.filter _).card+(U.filter _).card; omega
    rcases Finset.mem_union.mp (un.ge ju) with h|h <;> have hh:=(Finset.mem_filter.mp h).2 <;> omega
  have ti : TightGroups D:=by
    intro s sm; have h:=two s sm
    change edges T M+6*U.card<4*T.card+_; rw [tc,crown.1]; omega
  have mixedEq : U \ P=mixed K f c:=by
    ext j; change (j∈U \ P) ↔ j∈F \ P
    simp only [Finset.mem_sdiff]; constructor
    · rintro ⟨ju,jp⟩; exact ⟨pool ju,jp⟩
    · rintro ⟨jf,jp⟩; rcases Finset.mem_insert.mp (eqF.ge jf) with rfl|ju
      · exact (jp bp').elim
      · exact ⟨ju,jp⟩
  have mixedCount : (U \ P).card=3:=by rw [mixedEq,←mixed_swap K f c]; exact prev.2.1
  obtain ⟨s,sx⟩:=Finset.card_pos.mp (show 0<(U \ P).card by omega)
  have sm : s∈mixed K f (!c):=by rw [mixed_swap,mixedEq.symm]; exact sx
  have clear : s∈clearLabels K f (!c):=prev.2.2.2.1 ▸ (Finset.mem_sdiff.mp sm).1
  have live : s∈liveLabels K f (!c):=(Finset.mem_filter.mp clear).1
  obtain ⟨q,qs,qa⟩:=Finset.not_disjoint_iff.mp (Finset.mem_filter.mp live).2
  have qc : color q≠c:=fun eq => negFlip c ((mem_sameColor.mp (ap qa)).symm.trans eq)
  have lim:=markerDegree route ho pref ti eqF.ge (Finset.mem_sdiff.mp sx).1 qs qc 2 two
  have size : ((U \ P).erase s).card+1=3:=(Finset.card_erase_add_one sx).trans mixedCount
  change 2*((U \ P).erase s).card≤degree T q at lim
  have hi:=cap q qa; omega
end Cached8101.Cross
#print axioms Cached8101.Cross.nineThirteenClosed

