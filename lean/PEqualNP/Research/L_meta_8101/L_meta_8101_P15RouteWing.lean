import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Wings
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SmallPhysical
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Context
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000
theorem routeWing {K f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (nil:mixed K f c=∅) (R:ProfileRoute K f c) (F:FreeRoute K f c R) {i j}
    (ne:i≠j) (pair:pureSigns K f c={i,j})
    (s:pureItem R F i=⟨2,2,1,2,2,1⟩) (l:pureItem R F j=⟨0,4,2,4,1,0⟩):
    Nonempty (Wing (tagged f c) (fringe K f c) (fringe K f (!c)) R.toPacking.mate):=by
  classical
  have groups (k:OperandId 20) (eq:(pureItem R F k).h=(pureItem R F k).t):F.group k=tagHeld K f c k:=
    Finset.eq_of_subset_of_card_le (F.inHeld k) eq.le
  have si:=groups i (by rw [s]);have lj:=groups j (by rw [l])
  have clear:FreeRoute.G K f c i=tagHeld K f c i:=Finset.eq_of_subset_of_card_le Finset.sdiff_subset (show (pureItem R F i).h≤(pureItem R F i).g by rw [s] <;> decide)
  have oneB:0<(FreeRoute.B K f c i).card:=by change 0<(pureItem R F i).b;rw [s] <;> decide
  obtain ⟨u,ub⟩:=Finset.card_pos.mp oneB
  have uf:u∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp ub).1).1
  have oneG:0<(FreeRoute.G K f c j).card:=by change 0<(pureItem R F j).g;rw [l] <;> decide
  obtain ⟨x,xg⟩:=Finset.card_pos.mp oneG
  have xheld:x∈tagHeld K f c j:=(Finset.mem_sdiff.mp xg).1
  have xt:x∈tagged f c:=(Finset.mem_inter.mp xheld).1
  have xj:x∈F.group j:=lj.symm ▸ xheld
  have xin:x∉F.group i:=fun h=>ne ((Finset.mem_filter.mp h).2.symm.trans (Finset.mem_filter.mp xj).2)
  have free:freeFor K f c=pureSigns K f c:=by
    apply Finset.Subset.antisymm _ pureSubsetFree;intro k fk;by_contra nk
    have h:k∈mixed K f c:=Finset.mem_sdiff.mpr ⟨fk,nk⟩
    rw [nil] at h;exact Finset.notMem_empty _ h
  have ic {p} (pg:p∈F.group i):p∈FreeRoute.G K f c i:=by rwa [clear,←si]
  refine ⟨⟨F.group i,Finset.filter_subset _ _,congrArg Item.t s,x,xt,xin,
    fun p h=>(Finset.mem_sdiff.mp (ic h)).2,(Finset.mem_sdiff.mp xg).2,?_,?_,?_⟩⟩
  · intro p pg
    have pt: p∈tagged f c:=(Finset.mem_filter.mp pg).1
    exact ⟨u,uf,F.forces ho pref pg (Finset.mem_union_right _ ub) (fun eq=>(Finset.mem_sdiff.mp uf).2 (eq ▸ pt))⟩
  · intro p pg q qg diff
    exact F.forces ho pref pg (Finset.mem_union_left _ (ic qg)) diff
  · intro p pt np diff
    have incl:freeFor K f c⊆({i,j}:Finset (OperandId 20)):=(free.trans pair).le
    have pjl:=Finset.mem_insert.mp (incl (F.labels p pt))
    have lab:F.label p=j:=Finset.mem_singleton.mp (pjl.resolve_left (fun eq=>np (Finset.mem_filter.mpr ⟨pt,eq⟩)))
    exact F.forces ho pref (Finset.mem_filter.mpr ⟨pt,lab⟩) (Finset.mem_union_left _ xg) (Ne.symm diff)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.routeWing
