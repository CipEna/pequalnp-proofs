import PEqualNP.Research.L_meta_8101.L_meta_8101_P15PhysicalPurePair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Saturated
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1100000
def depth (A B:Finset V) (d:Nat):=B.filter fun y=>d≤degree A y
theorem threeDepths (A B:Finset V):(depth A B 1).card+(depth A B 2).card+(depth A B 3).card≤edges A B:=by
  classical
  have bound (n:Nat):(if 1≤n then 1 else 0)+(if 2≤n then 1 else 0)+(if 3≤n then 1 else 0)≤n:=by split_ifs <;> omega
  have z:=Finset.sum_le_sum (s:=B) (fun y _=>bound (degree A y))
  simpa only [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id,depth,edges] using z
namespace FreeRoute
variable {K:Candidate} {f:V→OperandId 20} {c:Bool} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
theorem taggedClearMem {s x} (xm:x∈G K f c s):x∈tagged f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp xm).1).1
theorem clearIncoming (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {s x} (xm:x∈G K f c s):
    F.t s≤degree (tagged f (!c)) x+1:=by
  classical
  let U:=(F.group s).erase x
  have sub:U⊆tagged f c:=(Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
  have inc:U.image R.toPacking.mate⊆(tagged f (!c)).filter (fun y=>y∈near x):=by
    intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    obtain ⟨ne,pg⟩:=Finset.mem_erase.mp pm
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (sub pm),near_mem.mpr (near_mem.mp (F.forces ho pref pg (Finset.mem_union_left _ xm) ne.symm)).symm⟩
  have cap:=Finset.card_le_card inc;rw [Finset.card_image_of_injOn (R.toPacking.unique.mono sub)] at cap
  change ((F.group s).erase x).card≤degree _ x at cap
  change (F.group s).card≤_
  by_cases mem:x∈F.group s
  · have :=Finset.card_erase_add_one mem;omega
  · rw [Finset.erase_eq_of_notMem mem] at cap;omega
theorem clearedDepth (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {s d} (pop:d+1≤F.t s):
    g K f c s≤(depth (tagged f (!c)) (tagged f c) d).card:=by
  apply Finset.card_le_card;intro x xm
  have cap:=F.clearIncoming ho pref xm
  exact Finset.mem_filter.mpr ⟨taggedClearMem xm,by omega⟩
theorem fringeNeighbors (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {s p} (pm:p∈F.group s):
    b K f c s≤degree (fringe K f c) (R.toPacking.mate p):=by
  apply Finset.card_le_card;intro x xm
  have xf:x∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp xm).1).1
  have xt:p∈tagged f c:=(Finset.mem_filter.mp pm).1
  exact Finset.mem_filter.mpr ⟨xf,F.forces ho pref pm (Finset.mem_union_right _ xm) (fun eq=>(Finset.mem_sdiff.mp xf).2 (eq ▸ xt))⟩
theorem twoGroupSupport (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {i j}
    (ne:i≠j) (gi:2≤g K f c i) (gj:1≤g K f c j):
    F.t i+F.t j≤(depth (tagged f c) (tagged f (!c)) 1).card+1:=by
  classical
  obtain ⟨x,xg⟩:=Finset.card_pos.mp gj
  let U:=F.group i∪(F.group j).erase x
  have dis:Disjoint (F.group i) ((F.group j).erase x):=by
    apply Finset.disjoint_left.mpr;intro p pm qm
    exact ne ((Finset.mem_filter.mp pm).2.symm.trans (Finset.mem_filter.mp (Finset.mem_erase.mp qm).2).2)
  have sub:U⊆tagged f c:=Finset.union_subset (Finset.filter_subset _ _) ((Finset.erase_subset _ _).trans (Finset.filter_subset _ _))
  have inc:U.image R.toPacking.mate⊆depth (tagged f c) (tagged f (!c)) 1:=by
    intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    refine Finset.mem_filter.mpr ⟨R.toPacking.mates p (sub pm),?_⟩
    apply Finset.card_pos.mpr
    rcases Finset.mem_union.mp pm with pi|pj
    · obtain ⟨q,qg,qp⟩:=Finset.exists_mem_ne (s:=G K f c i) (by exact gi) p
      exact ⟨q,Finset.mem_filter.mpr ⟨taggedClearMem qg,F.forces ho pref pi (Finset.mem_union_left _ qg) qp⟩⟩
    · obtain ⟨px,jp⟩:=Finset.mem_erase.mp pj
      exact ⟨x,Finset.mem_filter.mpr ⟨taggedClearMem xg,F.forces ho pref jp (Finset.mem_union_left _ xg) px.symm⟩⟩
  have cap:=Finset.card_le_card inc
  rw [Finset.card_image_of_injOn (R.toPacking.unique.mono sub)] at cap
  change (F.group i∪(F.group j).erase x).card≤_ at cap
  rw [Finset.card_union_of_disjoint dis] at cap
  change (F.group i).card+(F.group j).card≤_
  by_cases mem:x∈F.group j
  · have :=Finset.card_erase_add_one mem;omega
  · rw [Finset.erase_eq_of_notMem mem] at cap;omega
end FreeRoute
end Cached8101.Cross
#print axioms Cached8101.Cross.FreeRoute.twoGroupSupport
