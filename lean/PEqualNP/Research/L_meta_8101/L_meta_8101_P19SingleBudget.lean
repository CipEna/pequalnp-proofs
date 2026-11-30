import PEqualNP.Research.L_meta_8101.L_meta_8101_P19SingleHolder
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1600000

def penalty (k d:Nat) (r s:Item):Nat:=bill r+(k-s.h-r.n)*(r.v-d-r.b)

theorem singleBudget {K f c i j d} {R:ProfileRoute K f c} {F:FreeRoute K f c R}
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) (agree:Aligned19.Agrees R F)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅)
    (full:∀u∈unpairedCoreSigns K f c,h K f c u=R.n u)
    (thin:∀u∈fringe K f (!c),degree (fringe K f c) u≤d):
    let r:=pureItem R F i;let s:=pureItem R F j;let k:=(paired f).card
    penalty k d r s+penalty k d s r≤(actual K f c).x:=by
  classical
  let pay:=fun p=>degree (fringe K f c) (R.toPacking.mate p)
  have two:freeFor K f c={i,j}:=(Fringe18.bareEq nil).trans pair
  have first:=Reserve19.surcharge ho pref agree (by simp [pair]:i∈pureSigns K f c) two
    (fun p pt=>Reserve19.uniqueOwner R ho full pt) thin
  have rev:freeFor K f c={j,i}:=by rw [two,Finset.pair_comm]
  have second:=Reserve19.surcharge ho pref agree (by simp [pair]:j∈pureSigns K f c) rev
    (fun p pt=>Reserve19.uniqueOwner R ho full pt) thin
  have map:(tagged f c:Set V).MapsTo F.label ↑(freeFor K f c):=F.labels
  have cap: (∑s∈freeFor K f c,∑p∈F.group s,pay p)≤(actual K f c).x:=by
    unfold FreeRoute.group;rw [Finset.sum_fiberwise_of_maps_to map];dsimp only [pay]
    rw [←Finset.sum_image R.toPacking.unique];exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)
  rw [two,Finset.sum_pair ij] at cap
  exact (Nat.add_le_add first second).trans cap

/-- Two opposite stars of a bipartite graph share at most their common edge. -/
theorem jointStars {A B:Finset V} {p q} (pa:p∈A) (qb:q∈B):
    degree A q+degree B p≤edges A B+1:=by
  classical
  let G:=Six18.graph A B
  let X:=(A.filter fun a=>a∈near q) ×ˢ ({q}:Finset V)
  let Y:=({p}:Finset V) ×ˢ (B.filter fun b=>b∈near p)
  have sub:X∪Y⊆G:=by
    intro pair hm;rcases Finset.mem_union.mp hm with xm|ym
    · obtain ⟨left,right⟩:=Finset.mem_product.mp xm;have eq:=Finset.mem_singleton.mp right
      exact Six18.graphMem.mpr ⟨(Finset.mem_filter.mp left).1,eq ▸ qb,eq ▸ (Finset.mem_filter.mp left).2⟩
    · obtain ⟨left,right⟩:=Finset.mem_product.mp ym;have eq:=Finset.mem_singleton.mp left
      exact Six18.graphMem.mpr ⟨eq ▸ pa,(Finset.mem_filter.mp right).1,eq ▸ near_mem.mpr (near_mem.mp (Finset.mem_filter.mp right).2).symm⟩
  have meet:X∩Y⊆{(p,q)}:=by
    intro pair pm;obtain ⟨a,b⟩:=Finset.mem_inter.mp pm
    exact Finset.mem_singleton.mpr (Prod.ext (Finset.mem_singleton.mp (Finset.mem_product.mp b).1)
      (Finset.mem_singleton.mp (Finset.mem_product.mp a).2))
  have small: (X∩Y).card≤1:=(Finset.card_le_card meet).trans_eq (Finset.card_singleton _)
  have cost: (X∪Y).card≤edges A B:=(Finset.card_le_card sub).trans_eq (Six18.graphCard A B)
  have eq:=Finset.card_union_add_card_inter X Y
  dsimp only [X,Y] at eq
  simp only [Finset.card_product,Finset.card_singleton,Nat.one_mul,Nat.mul_one] at eq
  change _+_=degree A q+degree B p at eq
  exact eq ▸ Nat.add_le_add cost small

theorem thinSide {A B:Finset V} (w:edges A B≤2):
    (∀q∈B,degree A q≤1) ∨ (∀p∈A,degree B p≤1):=by
  by_contra! bad
  obtain ⟨q,qb,hq⟩:=bad.1;obtain ⟨p,pa,hp⟩:=bad.2
  have cap:=jointStars pa qb;omega
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.singleBudget
