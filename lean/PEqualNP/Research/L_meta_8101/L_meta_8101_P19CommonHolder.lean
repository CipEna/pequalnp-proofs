import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Inspector
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FringeRoute
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open FreeRoute (G g)
open Six18 (dep)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1500000
theorem degreePlusSupport {A T:Finset V} {p} (pm:p∈T):
    degree A p+(depth A T 1).card≤edges A T+1:=by
  classical
  let Z:=depth A T 1
  have sub:Z.erase p⊆T.erase p:=Finset.erase_subset_erase p (Finset.filter_subset _ _)
  have low:(Z.erase p).card≤∑u∈Z.erase p,degree A u:=by
    simpa using Finset.sum_le_sum (s:=Z.erase p) (fun u um=>(Finset.mem_filter.mp (Finset.mem_erase.mp um).2).2)
  have high:=Finset.sum_le_sum_of_subset (f:=degree A) sub
  have total:=Finset.sum_erase_add (s:=T) (degree A) pm
  change _+_=edges A T at total;change _+Z.card≤_
  by_cases pz:p∈Z
  · have eq:=Finset.card_erase_add_one pz;omega
  · rw [Finset.erase_eq_of_notMem pz] at low high;omega

theorem uniqueFringeMax {K f c} (P:Routes K f c) (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) {q} (qu:q∈fringe K f c)
    (full:P.left.v+P.right.v=(fringe K f c).card) (gl:1≤P.left.g) (gr:1≤P.right.g):
    ProfileRoute.h K f (!c) (f q)+dep f (!c) 1≤(actual K f c).z+1:=by
  classical
  let U:=fringe K f c;let L:=fringeHeld K f c P.i;let H:=fringeHeld K f c P.j
  have cover:U⊆L∪H:=by
    intro u um;obtain ⟨s,sp,_,pu⟩:=corePureSign K ho (Finset.mem_sdiff.mp um).1
    have h:u∈vertices K.A K.B s:=(Finset.mem_inter.mp pu).1
    rcases Finset.mem_insert.mp (P.pair.subset sp) with a|b
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨um,a ▸ h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨um,Finset.mem_singleton.mp b ▸ h⟩)
  have un:L∪H=U:=Finset.Subset.antisymm (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left) cover
  have mass:=Finset.card_union_add_card_inter L H;rw [un] at mass
  change L.card+H.card=U.card at full
  have nil:L∩H=∅:=Finset.card_eq_zero.mp (by omega)
  have two:freeFor K f c={P.i,P.j}:=(Fringe18.bareEq P.nil).trans P.pair
  obtain ⟨s,qs,other⟩:∃s,q∈vertices K.A K.B s ∧ ∀t∈freeFor K f c,q∈vertices K.A K.B t → t=s:=by
    rcases Finset.mem_union.mp (cover qu) with il|jr
    · refine ⟨P.i,(Finset.mem_inter.mp il).2,?_⟩;intro t tm qt
      rcases Finset.mem_insert.mp (two.subset tm) with a|b;exact a
      have bad:q∈L∩H:=Finset.mem_inter.mpr ⟨il,Finset.mem_inter.mpr ⟨qu,Finset.mem_singleton.mp b ▸ qt⟩⟩
      exact (Finset.notMem_empty q (nil ▸ bad)).elim
    · refine ⟨P.j,(Finset.mem_inter.mp jr).2,?_⟩;intro t tm qt
      rcases Finset.mem_insert.mp (two.subset tm) with a|b
      · have bad:q∈L∩H:=Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨qu,a ▸ qt⟩,jr⟩
        exact (Finset.notMem_empty q (nil ▸ bad)).elim
      · exact Finset.mem_singleton.mp b
  obtain ⟨z,zh,zc⟩:=otherOnOwned ho (Finset.mem_sdiff.mp qu).1
  obtain ⟨t,tm,qt,_,_⟩:=Fringe18.witness K ho pref qu zh zc
  have sf:s∈freeFor K f c:=other t tm qt ▸ tm
  have nonempty:0<(G K f c s).card:=by
    rcases Finset.mem_insert.mp (two.subset sf) with a|b
    · rw [a];exact gl
    · rw [Finset.mem_singleton.mp b];exact gr
  obtain ⟨v,vm⟩:=Finset.card_pos.mp nonempty
  have sub:tagHeld K f (!c) (f q)⊆(tagged f (!c)).filter (fun y=>y∈near v):=by
    intro y ym;obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have col:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
    obtain ⟨t,tm,qt,_,line⟩:=Fringe18.witness K ho pref qu yh (fun e=>negFlip c (col.symm.trans e))
    have vs:v∈G K f c t:=(other t tm qt).symm ▸ vm
    exact Finset.mem_filter.mpr ⟨yt,near_mem.mpr (near_mem.mp (Fringe18.tagSubset qu line vs)).symm⟩
  have high:ProfileRoute.h K f (!c) (f q)≤degree (tagged f (!c)) v:=Finset.card_le_card sub
  have cap:=degreePlusSupport (A:=tagged f (!c)) (FreeRoute.taggedClearMem vm)
  have flip:edges (tagged f (!c)) (tagged f c)=(actual K f c).z:=symmetric _ _
  rw [flip] at cap
  simp only [dep,Bool.not_not];exact (Nat.add_le_add_right high _).trans cap

def profileCut (D:Caps) (l r:Key):Prop:= l.r.v+l.s.v=3 → 1≤l.r.g → 1≤l.s.g →
  max r.E.u.h (max r.E.v.h r.E.w.h)+max (own r.r r.s r.E 1) (incoming D l.r l.s 1)≤D.z+1
instance (D l r):Decidable (profileCut D l r):=by unfold profileCut;infer_instance
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.uniqueFringeMax
