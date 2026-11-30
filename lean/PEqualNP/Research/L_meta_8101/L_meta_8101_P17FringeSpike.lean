import PEqualNP.Research.L_meta_8101.L_meta_8101_P17LayerCert
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16OccupiedDegrees
namespace Cached8101.Cross.BlockBudget.SqBare17
open SixCore (core coreMem taggedInCore)
open Bare16 (pureBack)
attribute [local irreducible] core near vertices pureSigns tagged
set_option maxHeartbeats 1600000

/-- A tag seeing three fringe vertices spends two crossings beyond the first contact. -/
theorem spikeCost {A Z:Finset V} {p} (pm:p∈A) (large:3≤degree Z p):
    A.card+2≤(clearOf A Z).card+edges A Z:=by
  classical
  have rest:=missedCost (A.erase p) Z
  have sub:clearOf (A.erase p) Z⊆clearOf A Z:=Finset.sdiff_subset_sdiff_left _ (Finset.erase_subset _ _)
  have le:=Finset.card_le_card sub
  have plus:=Finset.sum_erase_add A (degree Z) pm
  have card:=Finset.card_erase_add_one pm
  rw [symmetric (A.erase p) Z] at rest
  rw [symmetric A Z]
  change edges Z (A.erase p)+degree Z p=edges Z A at plus
  omega

theorem spikeMass {K:Candidate} {f c p} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (pm:p∈tagged f c) (large:3≤degree (fringe K f (!c)) p):
    (paired f).card+2≤(∑s∈pureSigns K f c,FreeRoute.g K f c s)+(actual K f c).y:=by
  classical
  let T:=tagged f c;let Y:=fringe K f (!c)
  have sub:clearOf T Y⊆(pureSigns K f c).biUnion (FreeRoute.G K f c):=by
    intro v vm;obtain ⟨t,m⟩:=Finset.mem_sdiff.mp vm
    obtain ⟨s,sp,_,hit⟩:=corePureSign K ho (taggedInCore ho pref c t)
    exact Finset.mem_biUnion.mpr ⟨s,sp,Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨t,(Finset.mem_inter.mp hit).1⟩,m⟩⟩
  have lim:=(Finset.card_le_card sub).trans Finset.card_biUnion_le
  have cap:=spikeCost pm large
  rw [taggedCount ho] at cap
  exact cap.trans (Nat.add_le_add_right lim _)

theorem exceptionalPair {A B:Finset V} {c u v} (ac:A⊆sameColor c) (bc:B⊆sameColor (!c))
    (aa:A.card=9) (bb:B.card=9) (e:edges A B=15) (um:u∈B) (vm:v∈B) (ne:u≠v)
    (first:5≤degree A u) (second:4≤degree A v):False:=by
  classical
  have bound:=(momentReserve ac bc).1
  rw [aa,bb,e] at bound;change 90+pairSum A B≤102 at bound
  have sub:({u,v}:Finset V)⊆B:=by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro um vm
  have sum:=Finset.sum_le_sum_of_subset (f:=fun q=>(degree A q).choose 2) sub
  rw [Finset.sum_pair ne] at sum
  change _≤pairSum A B at sum
  have eq:degree A u=5:=le_antisymm (maxDegree ..) first
  rw [eq] at sum
  have enough:6≤(degree A v).choose 2:=(by decide : ∀n:Fin 6,4≤n.val → 6≤n.val.choose 2)
    ⟨_,Nat.lt_succ_of_le (maxDegree ..)⟩ second
  change 10+(degree A v).choose 2≤pairSum A B at sum;omega

theorem occupiedMate {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) {s p} (pm:p∈F.group s):
    FreeRoute.g K f c s+FreeRoute.b K f c s≤degree (core K.A K.B c) (R.toPacking.mate p)+1:=by
  classical
  let X:=FreeRoute.G K f c s;let Y:=FreeRoute.B K f c s;let H:=X∪Y
  have xt:X⊆tagged f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have yf:Y⊆fringe K f c:=Finset.sdiff_subset.trans Finset.inter_subset_left
  have ds:Disjoint X Y:=Finset.disjoint_left.mpr (fun q qx qy=>(Finset.mem_sdiff.mp (show q∈core K.A K.B c \ tagged f c from yf qy)).2 (xt qx))
  have hc:H.card=X.card+Y.card:=Finset.card_union_of_disjoint ds
  have ha:H⊆core K.A K.B c:=Finset.union_subset (xt.trans (taggedInCore ho pref c)) (yf.trans Finset.sdiff_subset)
  have sub:H.erase p⊆(core K.A K.B c).filter (fun q=>q∈near (R.toPacking.mate p)):=by
    intro q qm;obtain ⟨ne,hit⟩:=Finset.mem_erase.mp qm
    exact Finset.mem_filter.mpr ⟨ha hit,F.forces ho pref pm hit ne⟩
  have lim:=Finset.card_le_card sub
  change (H.erase p).card≤degree _ _ at lim
  change X.card+Y.card≤_+1
  rw [Finset.card_erase_eq_ite] at lim;split at lim <;> omega

abbrev spikeD:Caps:=⟨7,4,4,0⟩
theorem orientedPointed {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (p:(pureSigns K f c).card=2)
    (zero:(mixed K f c).card=0) (alloc:actual K f c=spikeD) (R:ProfileRoute K f c) (F:FreeRoute K f c R):
    ∃i j,i≠j ∧ pureSigns K f c={i,j} ∧ pointed (pureBack F i) (pureBack F j):=by
  obtain ⟨i,j,ne,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨rr,ss,both⟩:=pairData ho pref k a ne pair zero alloc R F
  rcases isolatedPattern rr ss both with one|two
  · exact ⟨i,j,ne,pair,one⟩
  · exact ⟨j,i,ne.symm,pair.trans (Finset.pair_comm _ _),two⟩

theorem spikeImpossible {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2) (zero:(mixed K f c).card=0)
    (alloc:actual K f c=spikeD) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):False:=by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨L⟩:=getProfile K ho pref (!c);obtain ⟨G⟩:=blockedFreeRoute K ho pref L
  have op:actual K f (!c)=spikeD:=(actualFlip K f c).trans (congrArg Caps.flip alloc)
  obtain ⟨i,j,ij,pair,ti,_,gi,bi,tj,gj,_⟩:=orientedPointed ho pref k a p zero alloc R F
  obtain ⟨u,v,uv,other,tu,_,gu,bu,tv,gv,_⟩:=orientedPointed ho pref k b q (by rw [mixed_swap];exact zero) op L G
  obtain ⟨l,lm⟩:=Finset.card_pos.mp (show 0<(F.group i).card by change (F.group i).card=1 at ti;omega)
  obtain ⟨r,rm⟩:=Finset.card_pos.mp (show 0<(G.group u).card by change (G.group u).card=1 at tu;omega)
  let z:=R.toPacking.mate l;let y:=L.toPacking.mate r
  have yt:y∈tagged f c:=by simpa only [Bool.not_not] using L.toPacking.mates r (Finset.mem_filter.mp rm).1
  have yd:3≤degree (fringe K f (!c)) y:=(show 3=FreeRoute.b K f (!c) u from bu.symm).le.trans (G.fringeNeighbors ho pref rm)
  have mass:=spikeMass ho pref yt yd
  rw [k,alloc,pair,Finset.sum_pair ij] at mass
  change 8≤FreeRoute.g K f c i+FreeRoute.g K f c j+4 at mass
  change FreeRoute.g K f c j=1 at gj
  have zi:3≤FreeRoute.g K f c i:=by omega
  have cost:=occupiedMate ho pref R F lm
  have dz:5≤degree (core K.A K.B c) z:=by change FreeRoute.b K f c i=3 at bi;change _≤degree _ z+1 at cost;omega
  have spike:3≤degree (fringe K f c) z:=(show 3=FreeRoute.b K f c i from bi.symm).le.trans (F.fringeNeighbors ho pref lm)
  obtain ⟨w,wm⟩:=Finset.card_pos.mp (show 0<(FreeRoute.G K f (!c) v).card by change (FreeRoute.G K f (!c) v).card=1 at gv;omega)
  have wu:=G.clearIncoming ho pref wm
  simp only [Bool.not_not] at wu
  have dw:4≤degree (core K.A K.B c) w:=by
    have sub:=Packing.degreeMono (taggedInCore ho pref c) w
    change G.t v=5 at tv;omega
  have dry:=clearNoFringe wm;simp only [Bool.not_not] at dry
  have sep:z≠w:=fun h=>by rw [h,dry] at spike;omega
  exact exceptionalPair (c:=c) (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1)
    (fun _ m=>mem_sameColor.mpr (coreMem.mp m).1) a b e
    (taggedInCore ho pref (!c) (R.toPacking.mates _ (Finset.mem_filter.mp lm).1))
    (taggedInCore ho pref (!c) (FreeRoute.taggedClearMem wm)) sep dz dw
end Cached8101.Cross.BlockBudget.SqBare17
#print axioms Cached8101.Cross.BlockBudget.SqBare17.spikeImpossible
