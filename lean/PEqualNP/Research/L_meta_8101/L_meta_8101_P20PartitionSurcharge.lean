import PEqualNP.Research.L_meta_8101.L_meta_8101_P20EscapedHolders
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem taggedInCore)
open Restricted (omissions localOmission omissionPencil omissionAbsent)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1800000

/-- A holder of the fringe-owned sign needs a tagged incidence outside the
distinct same-class tag-to-mate requirements in its column. Count it once. -/
theorem partitionSurcharge {K f c r s} (R:ProfileRoute K f c)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (count:(∑i∈pureSigns K f c,h K f c i)=(tagged f c).card)
    (noMix:mixed K f c=∅) (other:fringe K f (!c)={r})
    (pure:s∈pureSigns K f c) (live:0<h K f c s) {Y:Finset V} (ys:Y⊆tagged f (!c))
    (forced:∀y∈Y,tagHeld K f c s⊆near y):
    (∑i∈pureSigns K f c,h K f c i*(h K f c i-1))+Y.card≤
      (actual K f c).z+h K f c (f r)*(actual K f c).y:=by
  classical
  let T:=tagged f c;let M:=tagged f (!c);let P:=pureSigns K f c
  let H:=tagHeld K f c (f r);let O:=tagOmit K f c (f r)
  let mate:=R.toPacking.mate
  have ass (p:V):∃i,p∈T → i∈P ∧ p∈vertices K.A K.B i ∧
      ∀j∈P,p∈vertices K.A K.B j → j=i:=by
    by_cases pt:p∈T
    · obtain ⟨i,prop,unique⟩:=uniquePureAt ho pref count pt
      exact ⟨i,fun _=>⟨prop.1,prop.2,fun j jh ph=>unique j ⟨jh,ph⟩⟩⟩
    · exact ⟨s,fun h=>(pt h).elim⟩
  choose label props using ass
  let J:=fun p=>tagHeld K f c (label p)
  let C:=fun p=>(J p).erase p
  let N:=fun p=>T.filter (fun u=>u∈near (mate p))
  let charge:=fun p=>if p∈H then O else ∅
  have per (p) (pt:p∈T): (C p).card+(if mate p∈Y then 1 else 0)≤
      (N p).card+(if p∈H then O.card else 0):=by
    have hp:=props p pt
    have mt:=R.toPacking.mates p pt
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
    have mc:=mem_sameColor.mp (Finset.mem_filter.mp mt).1
    have needed:C p⊆N p∪charge p:=by
      intro u um;obtain ⟨ne,held⟩:=Finset.mem_erase.mp um
      obtain ⟨ut,us⟩:=Finset.mem_inter.mp held
      obtain ⟨i,pi,om⟩:=localOmission K pc (taggedInCore ho pref c ut) ne
      have ph:=mem_positions.mp pi
      by_cases own:i=f p
      · have hit:u∈near (mate p):=omissionPencil mc (by rw [own,←R.same p pt];exact (ho _).1) om
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ut,hit⟩)
      rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ph own) with free|owned
      · by_cases ip:i∈P
        · exact (omissionAbsent om ((hp.2.2 i ip ph).symm ▸ us)).elim
        · have im:i∈mixed K f c:=Finset.mem_sdiff.mpr ⟨free,ip⟩
          rw [noMix] at im;exact (Finset.notMem_empty _ im).elim
      · obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp owned
        change v∈fringe K f (!c) at vm
        rw [other] at vm;obtain rfl:=Finset.mem_singleton.mp vm
        have mem:p∈H:=Finset.mem_inter.mpr ⟨pt,ph⟩
        have uq:u∈O:=Finset.mem_inter.mpr ⟨ut,om⟩
        exact Finset.mem_union_right _ (by simpa [charge,mem] using uq)
    have extra (paid:mate p∈Y):∃u∈N p,u∉C p:=by
      have force:=forced _ paid
      by_cases eq:label p=s
      · have ps:p∈tagHeld K f c s:=Finset.mem_inter.mpr ⟨pt,eq ▸ hp.2.1⟩
        exact ⟨p,Finset.mem_filter.mpr ⟨pt,force ps⟩,(by exact fun u=>(Finset.mem_erase.mp u).1 rfl)⟩
      obtain ⟨u,uh⟩:=Finset.card_pos.mp live
      have ut: u∈T:=(Finset.mem_inter.mp uh).1
      refine ⟨u,Finset.mem_filter.mpr ⟨ut,force uh⟩,?_⟩;intro uc
      have up:=props u ut
      exact eq ((up.2.2 _ hp.1 (Finset.mem_inter.mp (Finset.mem_erase.mp uc).2).2).trans
        (up.2.2 _ pure (Finset.mem_inter.mp uh).2).symm)
    have got:=addOutside (mate p∈Y) needed extra
    by_cases ph:p∈H <;> simpa [charge,ph] using got
  let value (i:OperandId 20):=h K f c i-1
  have erased (p) (pt:p∈T):(C p).card=value (label p):=by
    have pm:p∈J p:=Finset.mem_inter.mpr ⟨pt,(props p pt).2.1⟩
    have er:=Finset.card_erase_add_one pm
    change (C p).card+1=(J p).card at er;change _=(J p).card-1;omega
  have map:(T:Set V).MapsTo label ↑P:=fun p pt=>(props p pt).1
  have base:(∑p∈T,(C p).card)=∑i∈P,h K f c i*(h K f c i-1):=by
    rw [Finset.sum_congr rfl erased,←Finset.sum_fiberwise_of_maps_to map (fun p=>value (label p))]
    apply Finset.sum_congr rfl;intro i im
    have group:T.filter (fun p=>label p=i)=tagHeld K f c i:=by
      ext p;constructor
      · intro pm;obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pm
        exact Finset.mem_inter.mpr ⟨pt,eq ▸ (props p pt).2.1⟩
      · intro pm;obtain ⟨pt,ph⟩:=Finset.mem_inter.mp pm
        exact Finset.mem_filter.mpr ⟨pt,((props p pt).2.2 i im ph).symm⟩
    rw [Finset.sum_congr rfl (fun p pm=>congrArg value (Finset.mem_filter.mp pm).2),
      Finset.sum_const,smul_eq_mul,group]
  have onto:T.image mate=M:=Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr R.toPacking.mates)
    (by rw [Finset.card_image_of_injOn R.toPacking.unique];exact ((taggedCount ho (!c)).trans (taggedCount ho c).symm).le)
  have transport (g:V→Nat):(∑p∈T,g (mate p))=∑y∈M,g y:=by rw [←onto,Finset.sum_image R.toPacking.unique]
  have paid:(∑p∈T,if mate p∈Y then 1 else 0)=Y.card:=by
    rw [transport (fun y=>if y∈Y then 1 else 0),subsetCharge ys,Nat.mul_one]
  have expense:(∑p∈T,if p∈H then O.card else 0)=H.card*O.card:=subsetCharge Finset.inter_subset_left _
  have budget:(∑p∈T,(N p).card)=(actual K f c).z:=transport (degree T)
  have rfr:r∈fringe K f (!c):=other ▸ Finset.mem_singleton_self _
  have pencil:O⊆T.filter (fun u=>u∈near r):=by
    intro u um
    obtain ⟨ut,om⟩:=Finset.mem_inter.mp um
    exact Finset.mem_filter.mpr ⟨ut,omissionPencil (coreMem.mp (Finset.mem_sdiff.mp rfr).1).1 (ho r).1 om⟩
  have bound:O.card≤(actual K f c).y:=by
    change O.card≤edges T (fringe K f (!c))
    rw [other];simpa [edges,degree] using Finset.card_le_card pencil
  have all:=Finset.sum_le_sum per
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,base,paid,expense,budget] at all
  exact all.trans (Nat.add_le_add_left (Nat.mul_le_mul_left H.card bound) _)
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.partitionSurcharge
