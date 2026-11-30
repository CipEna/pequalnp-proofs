import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Uncontacted
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15Narrow
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] vertices near core pureSigns
set_option maxHeartbeats 1200000

/-- A single fringe owner and nonempty opposite fringe cannot both be
separated from the tagged sets when the tagged packing exhausts 14 edges. -/
theorem isolatedFringe (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (p':(pureSigns K f (!c)).card=3)
    (uc:(fringe K f c).card=1) (ye:(fringe K f (!c)).Nonempty)
    (z:(actual K f c).z≤14) (x:(actual K f c).x=0) (y:(actual K f c).y=0):False:=by
  classical
  let T:=tagged f c;let M:=tagged f (!c);let U:=fringe K f c;let Y:=fringe K f (!c)
  have mix:(mixed K f c).card=0:=by have h:=partsCount K ho c;omega
  have revmix:(mixed K f (!c)).card=0:=by rw [mixed_swap];exact mix
  obtain ⟨u,only⟩:=Finset.card_eq_one.mp uc
  have um:u∈U:=by change u∈fringe K f c;rw [only];exact Finset.mem_singleton_self _
  have ua: u∈core K.A K.B c:=(Finset.mem_sdiff.mp um).1
  have pc:color u=c:=(coreMem.mp ua).1
  have rmiss: edges M U=0:=(symmetric _ _).trans x
  have lmiss: edges Y T=0:=(symmetric _ _).trans y
  obtain ⟨r,rm,owned⟩:=fringeOwnerHit K (c:=!c) ho pref k p' revmix
    (by simpa only [Bool.not_not] using only) ye
    (by simpa only [Bool.not_not] using rmiss) (by simpa only [Bool.not_not] using lmiss)
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨G⟩:=cleanExists K ho pref R mix
  let W:=cleanPacking K ho pref G y
  have diff:∀v∈insert r Y,color v≠color u:=by
    intro v vm col
    have vc:color v=(!c):=by
      rcases Finset.mem_insert.mp vm with rfl|vy
      · exact mem_sameColor.mp (Finset.mem_filter.mp rm).1
      · exact (coreMem.mp (Finset.mem_sdiff.mp vy).1).1
    exact negFlip c (vc.symm.trans (col.trans pc))
  obtain ⟨s,sp,dis,loc⟩:=backup K.disjoint K.width K.covers u _ diff
  have us:=mem_positions.mp sp
  have nf:s≠f u:=fun eq=>Finset.disjoint_left.mp dis (eq ▸ owned) (Finset.mem_insert_self ..)
  have fr:s∈freeFor K f c:=by
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc us nf) with ok|o
    · exact ok
    obtain ⟨v,vm,eq⟩:=Finset.mem_image.mp o
    exact (Finset.disjoint_left.mp dis (eq ▸ (ho v).1) (Finset.mem_insert_of_mem vm)).elim
  have pure:s∈pureSigns K f c:=by
    by_contra ns
    have m:s∈mixed K f c:=Finset.mem_sdiff.mpr ⟨fr,ns⟩
    rw [Finset.card_eq_zero.mp mix] at m;exact Finset.notMem_empty _ m
  obtain ⟨q,qg,miss⟩:=W.missesGroup ((taggedCount ho c).trans k) ((taggedCount ho (!c)).trans k) p z pure rm
  obtain ⟨qt,ql⟩:=Finset.mem_filter.mp qg
  have qa:=taggedInCore ho pref c qt
  change G.lab q=s at ql
  have qs:q∈vertices K.A K.B s:=ql ▸ G.holds q qa
  have ne:q≠u:=fun eq=>(Finset.mem_sdiff.mp um).2 (eq ▸ qt)
  obtain ⟨v,vm,adj⟩:=loc q qs ((coreMem.mp qa).1.trans pc.symm) ne
  rcases Finset.mem_insert.mp vm with rfl|vy
  · exact miss (near_mem.mpr adj.symm)
  · exact zeroMiss y qt vy (near_mem.mpr adj.symm)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.isolatedFringe
