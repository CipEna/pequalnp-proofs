import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourClear
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
open FreeRoute (G B)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1400000

theorem weakHolds {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (two:freeFor K f c={i,j}) (big:back F j=⟨3,3,0⟩):
    v K f c i=(fringe K f c).card:=by
  classical
  have all:fringeHeld K f c i=fringe K f c:=by
    apply Finset.Subset.antisymm Finset.inter_subset_left
    intro p pu;obtain ⟨s,free,ps,weak⟩:=coveredWeak F ho pref pu
    rw [two] at free;rcases Finset.mem_insert.mp free with eq|rest
    · exact Finset.mem_inter.mpr ⟨pu,eq ▸ ps⟩
    · have eq:=Finset.mem_singleton.mp rest;rw [eq] at weak
      have t:F.t j=3:=congrArg Bare16.BRow.t big;have g:FreeRoute.g K f c j=3:=congrArg Bare16.BRow.g big
      omega
  exact congrArg Finset.card all

theorem everyFringeMet {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (two:freeFor K f c={i,j})
    (ib:FreeRoute.b K f c i=0) (jb:FreeRoute.b K f c j=0) {p} (pm:p∈fringe K f c):
    ∃q∈fringe K f (!c),p∈near q:=by
  have take:=serving K ho pref pm;obtain ⟨s,sf,ps⟩:=Finset.mem_biUnion.mp take
  have hold:p∈fringeHeld K f c s:=(Finset.mem_filter.mp ps).1
  have zero:FreeRoute.b K f c s=0:=by
    rw [two] at sf;rcases Finset.mem_insert.mp sf with eq|mem
    · exact eq ▸ ib
    · exact (Finset.mem_singleton.mp mem) ▸ jb
  by_contra outside
  have clear:p∈B K f c s:=Finset.mem_sdiff.mpr ⟨hold,fun hit=>outside (Finset.mem_biUnion.mp hit)⟩
  exact Finset.notMem_empty _ (Finset.card_eq_zero.mp zero ▸ clear)

theorem extraPencil {K f c i j q} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {R:ProfileRoute K f c} (F:FreeRoute K f c R) (two:freeFor K f c={i,j})
    (single:G K f c i={q}) (big:back F j=⟨3,3,0⟩):
    ∀s∈unpairedCoreSigns K f (!c),tagHeld K f (!c) s⊆(tagged f (!c)).filter fun y=>y∈near q:=by
  intro s sm y ym
  obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp sm
  have pu:p∈fringe K f c:=by simpa only [fringe,Bool.not_not] using pm
  obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
  have yc:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
  obtain ⟨t,free,_,_,line⟩:=witness K ho pref pu (eq ▸ yh) (fun same=>negFlip c (yc.symm.trans same))
  have inc:=tagSubset pu line
  rw [two] at free;rcases Finset.mem_insert.mp free with ti|rest
  · rw [ti,single] at inc
    exact Finset.mem_filter.mpr ⟨yt,near_mem.mpr (near_mem.mp (inc (Finset.mem_singleton_self _))).symm⟩
  · have tj:=Finset.mem_singleton.mp rest;rw [tj] at inc
    have t:F.t j=3:=congrArg Bare16.BRow.t big;have g:FreeRoute.g K f c j=3:=congrArg Bare16.BRow.g big
    have bad:=pencilLimit F ho pref (show 2≤F.t j by omega) inc;omega

theorem onPencil {K f c q} (R:ProfileRoute K f c)
    (inside:∀s∈unpairedCoreSigns K f c,tagHeld K f c s⊆(tagged f c).filter fun y=>y∈near q)
    (size:degree (tagged f c) q≤2):
    (∀s∈unpairedCoreSigns K f c,h K f c s≤2) ∧ (∑s∈unpairedCoreSigns K f c,R.n s)≤2:=by
  classical
  refine ⟨fun s sm=>(Finset.card_le_card (inside s sm)).trans size,?_⟩
  let X:=unpairedCoreSigns K f c;let groups:=R.toPacking.group
  have dis:(X:Set (OperandId 20)).PairwiseDisjoint groups:=by
    intro s _ t _ ne;apply Finset.disjoint_left.mpr;intro p ps pt
    exact ne ((Finset.mem_filter.mp ps).2.symm.trans (Finset.mem_filter.mp pt).2)
  have sub:X.biUnion groups⊆(tagged f c).filter fun y=>y∈near q:=by
    intro p pm;obtain ⟨s,sx,pg⟩:=Finset.mem_biUnion.mp pm
    exact inside s sx (R.groupInHeld s pg)
  have cap:=(Finset.card_le_card sub).trans size
  rwa [Finset.card_biUnion dis] at cap
end Cached8101.Cross.BlockBudget.Fringe18
