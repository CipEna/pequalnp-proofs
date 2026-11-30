import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BarePhysical
namespace Cached8101.Cross.BlockBudget.Bare16
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1200000
variable {K:Candidate} {f:V→OperandId 20} {c:Bool} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
theorem firstLayer (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f):
    (∑s∈pureSigns K f c,metric 4 (pureBack F s))≤(depth (tagged f c) (tagged f (!c)) 1).card:=by
  classical
  let positive:=fun p=>1≤degree (tagged f c) (R.toPacking.mate p)
  let hit:=fun s=>((F.group s).filter positive).card
  have one (s:OperandId 20) {p q} (pm:p∈F.group s) (qm:q∈FreeRoute.G K f c s) (ne:q≠p):positive p:=
    Finset.card_pos.mpr ⟨q,Finset.mem_filter.mpr ⟨FreeRoute.taggedClearMem qm,F.forces ho pref pm (Finset.mem_union_left _ qm) ne⟩⟩
  have localBound (s:OperandId 20):metric 4 (pureBack F s)≤hit s:=by
    change (if 2≤FreeRoute.g K f c s then F.t s else if FreeRoute.g K f c s=1 then F.t s-1 else 0)≤_
    split
    · rename_i more;apply Finset.card_le_card
      intro p pm;obtain ⟨q,qm,n⟩:=Finset.exists_mem_ne (s:=FreeRoute.G K f c s) more p
      exact Finset.mem_filter.mpr ⟨pm,one s pm qm n⟩
    split
    · rename_i single
      obtain ⟨q,qm⟩:=Finset.card_pos.mp (show 0<FreeRoute.g K f c s by omega)
      have sub:(F.group s).erase q⊆(F.group s).filter positive:=by
        intro p pm;obtain ⟨n,m⟩:=Finset.mem_erase.mp pm;exact Finset.mem_filter.mpr ⟨m,one s m qm n.symm⟩
      have v:=Finset.card_le_card sub
      change (F.group s).card-1≤_
      by_cases mem:q∈F.group s
      · have eq:=Finset.card_erase_add_one mem;change _≤((F.group s).filter positive).card;omega
      · rw [Finset.erase_eq_of_notMem mem] at v;exact (Nat.sub_le ..).trans v
    · exact Nat.zero_le _
  have localSum:=(Finset.sum_le_sum (s:=pureSigns K f c) (fun s _=>localBound s)).trans (Finset.sum_le_sum_of_subset (f:=hit) pureSubsetFree)
  let T:=tagged f c;let U:=T.filter positive
  have map:(U:Set V).MapsTo F.label ↑(freeFor K f c):=fun p pm=>F.labels p (Finset.mem_filter.mp pm).1
  have eq (s):U.filter (fun p=>F.label p=s)=(F.group s).filter positive:=by
    ext x;simp only [U,T,FreeRoute.group,Finset.mem_filter];tauto
  have sum:(∑s∈freeFor K f c,hit s)=U.card:=by
    simpa only [eq,Finset.sum_const,smul_eq_mul,Nat.mul_one,hit] using Finset.sum_fiberwise_of_maps_to map (fun _=>(1:Nat))
  have sub:U.image R.toPacking.mate⊆depth T (tagged f (!c)) 1:=by
    intro q qm;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp qm
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (Finset.mem_filter.mp pm).1,(Finset.mem_filter.mp pm).2⟩
  have cap:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (R.toPacking.unique.mono (Finset.filter_subset _ _))] at cap
  exact localSum.trans (sum.le.trans cap)
theorem secondLayer (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (floor:goal 1 0 (∑s∈pureSigns K f c,metric 1 (pureBack F s))):
    (paired f).card≤(depth (tagged f (!c)) (tagged f c) 2).card+(actual K f c).y:=by
  classical
  change (∑s∈pureSigns K f c,metric 1 (pureBack F s))=0 at floor
  let T:=tagged f c;let Y:=fringe K f (!c)
  have sub:clearOf T Y⊆depth (tagged f (!c)) T 2:=by
    intro p pm;obtain ⟨pt,clear⟩:=Finset.mem_sdiff.mp pm
    obtain ⟨s,sp,_,held⟩:=corePureSign K ho (taggedInCore ho pref c pt)
    have b:=Finset.single_le_sum (f:=fun i=>metric 1 (pureBack F i)) (fun i _=>Nat.zero_le _) sp
    rw [floor] at b
    have pop:3≤F.t s:=by
      change (if F.t s<3 then 1 else 0)≤0 at b;split at b <;> omega
    have pg:p∈FreeRoute.G K f c s:=Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨pt,(Finset.mem_inter.mp held).1⟩,clear⟩
    have d:=F.clearIncoming ho pref pg
    exact Finset.mem_filter.mpr ⟨pt,by omega⟩
  have budget:=(missedCost T Y).trans (Nat.add_le_add_right (Finset.card_le_card sub) _)
  exact (taggedCount ho c).symm.le.trans budget
end Cached8101.Cross.BlockBudget.Bare16
#print axioms Cached8101.Cross.BlockBudget.Bare16.firstLayer
#print axioms Cached8101.Cross.BlockBudget.Bare16.secondLayer
