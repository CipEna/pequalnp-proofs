import PEqualNP.Research.L_meta_8101.L_meta_8101_P18NarrowCost
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open FreeRoute (G B)
open ProfileRoute (h v)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1500000

theorem allClear {K f c} (zero:(actual K f c).w=0) (s):B K f c s=fringeHeld K f c s:=by
  classical
  apply Finset.Subset.antisymm Finset.sdiff_subset
  intro p pm;apply Finset.mem_sdiff.mpr;refine ⟨pm,?_⟩
  intro covered;obtain ⟨q,qm,pq⟩:=Finset.mem_biUnion.mp covered
  have pos:0<degree (fringe K f c) q:=Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp pm).1,pq⟩⟩
  have inc:degree (fringe K f c) q≤edges (fringe K f c) (fringe K f (!c)):=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) qm
  change edges (fringe K f c) (fringe K f (!c))=0 at zero;omega

theorem primaryOfLarge {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (s): (2≤v K f c s ∨ 4≤h K f c s) → R.n s≤1:=by
  intro wide;obtain ⟨nh,_,_,two⟩:=R.holdBounds ho pref (fun p _=>maxDegree _ p) s;omega

theorem separatedRow {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (fr:3≤(fringe K f c).card) (ij:i≠j) (pair:pureSigns K f c={i,j})
    (nil:mixed K f c=∅) (R:ProfileRoute K f c) (F:FreeRoute K f c R) (zero:(actual K f c).w=0):
    ∃u v':OperandId 20,u≠v' ∧ pureSigns K f c={u,v'} ∧ freeFor K f c={u,v'} ∧
      2≤v K f c u ∧ F.t u≤1 ∧ 5≤F.t v' ∧ 5≤h K f c v' ∧ R.n u≤1 ∧ R.n v'≤1:=by
  have two:freeFor K f c={i,j}:=(bareEq nil).trans pair
  have need:=(pureNeeds K ho pref c).2;rw [pair,Finset.sum_pair ij] at need
  have wide:2≤v K f c i ∨ 2≤v K f c j:=by omega
  have result (u v') (ne:u≠v') (pr:pureSigns K f c={u,v'}) (free:freeFor K f c={u,v'}) (vu:2≤v K f c u):
      2≤v K f c u ∧ F.t u≤1 ∧ 5≤F.t v' ∧ 5≤h K f c v' ∧ R.n u≤1 ∧ R.n v'≤1:=by
    have eq:FreeRoute.b K f c u=v K f c u:=congrArg Finset.card (allClear zero u)
    have cut:=(F.cuts ho pref u).2 (show 2≤FreeRoute.g K f c u+FreeRoute.b K f c u by omega)
    have sum:=F.count ho;rw [free,Finset.sum_pair ne,k] at sum
    have hv:F.t v'≤h K f c v':=Finset.card_le_card (F.inHeld v')
    exact ⟨vu,by omega,by omega,by omega,primaryOfLarge ho pref R u (.inl vu),
      primaryOfLarge ho pref R v' (.inr (by omega))⟩
  rcases wide with hi|hj
  · exact ⟨i,j,ij,pair,two,result i j ij pair two hi⟩
  · have pr:=pair.trans (Finset.pair_comm i j);have free:=two.trans (Finset.pair_comm i j)
    exact ⟨j,i,ij.symm,pr,free,result j i ij.symm pr free hj⟩

theorem fourClients {K f c u v'} (ho:∀p,Owns K.A K.B p (f p)) (R:ProfileRoute K f c) (k:(paired f).card=6)
    (uv:u≠v') (pair:pureSigns K f c={u,v'}) (nil:mixed K f c=∅) (un:R.n u≤1) (vn:R.n v'≤1):
    4≤∑s∈unpairedCoreSigns K f c,R.n s:=by
  have sum:=R.toPacking.groupSum
  rw [sumParts K f c,pair,nil,Finset.sum_pair uv,Finset.sum_empty,Nat.add_zero,taggedCount ho,k] at sum
  change R.n u+R.n v'+(∑s∈unpairedCoreSigns K f c,R.n s)=6 at sum;omega

theorem uniqueFringeOwners {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (fr:3≤(fringe K f c).card) (two:freeFor K f c={i,j}) (zero:(actual K f c).w=0)
    (none:v K f c j=0):∀s∈unpairedCoreSigns K f (!c),h K f (!c) s≤1:=by
  classical
  have free (p) (pu:p∈fringe K f c) {s} (sf:s∈freeFor K f c) (ps:p∈vertices K.A K.B s):s=i:=by
    rw [two] at sf;rcases Finset.mem_insert.mp sf with eq|rest
    · exact eq
    · have eq:=Finset.mem_singleton.mp rest
      have bad:p∈fringeHeld K f c j:=Finset.mem_inter.mpr ⟨pu,eq ▸ ps⟩
      exact (Finset.notMem_empty p (Finset.card_eq_zero.mp none ▸ bad)).elim
  have all:B K f c i=fringe K f c:=by
    rw [allClear zero];apply Finset.Subset.antisymm Finset.inter_subset_left
    intro p pu;obtain ⟨s,sf,sp⟩:=Finset.mem_biUnion.mp (serving K ho pref pu)
    have ps:=((Finset.mem_filter.mp sp).1 : p∈fringeHeld K f c s)
    exact (free p pu sf (Finset.mem_inter.mp ps).2) ▸ ps
  intro s sm;obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp sm
  have pu:p∈fringe K f c:=by simpa only [fringe,Bool.not_not] using pm
  let U:=(fringe K f c).erase p
  have uc:=Finset.card_erase_add_one pu
  have large:2≤U.card:=by change 2≤((fringe K f c).erase p).card;omega
  have nearAll (y) (ym:y∈tagHeld K f (!c) s):U⊆near y:=by
    obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have yc:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
    obtain ⟨t,sf,ph,_,pencil⟩:=witness K ho pref pu (eq ▸ yh) (fun e=>negFlip c (yc.symm.trans e))
    rw [free p pu sf ph,all] at pencil
    intro q qm;obtain ⟨ne,qu⟩:=Finset.mem_erase.mp qm
    exact pencil (Finset.mem_erase.mpr ⟨ne,Finset.mem_union_right _ qu⟩)
  by_contra! bad
  obtain ⟨y,ym,z,zm,yz⟩:=Finset.one_lt_card.mp (show 1<(tagHeld K f (!c) s).card from bad)
  have le:=(Finset.card_le_card (Finset.subset_inter (nearAll y ym) (nearAll z zm))).trans (commonSmall y z yz)
  omega
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.uniqueFringeOwners
