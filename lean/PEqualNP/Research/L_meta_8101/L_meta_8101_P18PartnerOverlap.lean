import PEqualNP.Research.L_meta_8101.L_meta_8101_P18ForcedArcs
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core)
open FreeRoute (G)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1400000
theorem forceOverlap {K f c i j x y} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {RL:ProfileRoute K f c} (F:FreeRoute K f c RL) {RR:ProfileRoute K f (!c)} (H:FreeRoute K f (!c) RR)
    (ij:i≠j) (xy:x≠y) (guardL:1≤FreeRoute.b K f c j) (guardR:1≤FreeRoute.b K f (!c) y):
    ce (F.t i) (FreeRoute.g K f c i)+ce (F.t j) (FreeRoute.g K f c j)+
    (ce (H.t x) (FreeRoute.g K f (!c) x)+ce (H.t y) (FreeRoute.g K f (!c) y))≤
      (actual K f c).z+FreeRoute.g K f c i*FreeRoute.g K f (!c) x:=by
  classical
  let L:=fan F i∪fan F j;let R:=fan H x∪fan H y
  let S:=R.image Prod.swap;let A:=tagged f c;let B:=tagged f (!c)
  have lgraph:L⊆graph A B:=Finset.union_subset (fanGraph F ho pref i) (fanGraph F ho pref j)
  have rgraph:R⊆graph B A:=by
    simpa only [Bool.not_not] using Finset.union_subset (fanGraph H ho pref x) (fanGraph H ho pref y)
  have all:L∪S⊆graph A B:=by
    apply Finset.union_subset lgraph;intro t tm;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp tm
    obtain ⟨a,b,e⟩:=graphMem.mp (rgraph pm)
    exact graphMem.mpr ⟨b,a,near_mem.mpr (near_mem.mp e).symm⟩
  have inside:L∩S⊆G K f c i ×ˢ G K f (!c) x:=by
    intro p pm;obtain ⟨pl,ps⟩:=Finset.mem_inter.mp pm
    obtain ⟨q,qr,rfl⟩:=Finset.mem_image.mp ps
    have clearL:q.2∉(fringe K f (!c)).biUnion near:=by
      rcases Finset.mem_union.mp pl with left|right <;> first
        | exact (Finset.mem_sdiff.mp (fanMem.mp left).choose_spec.2.1).2
        | exact (Finset.mem_sdiff.mp (fanMem.mp right).choose_spec.2.1).2
    have clearR:q.1∉(fringe K f c).biUnion near:=by
      rcases Finset.mem_union.mp qr with left|right
      · have no: q.1∉(fringe K f (!(!c))).biUnion near:=(Finset.mem_sdiff.mp (fanMem.mp left).choose_spec.2.1).2
        simpa only [Bool.not_not] using no
      · have no: q.1∉(fringe K f (!(!c))).biUnion near:=(Finset.mem_sdiff.mp (fanMem.mp right).choose_spec.2.1).2
        simpa only [Bool.not_not] using no
    apply Finset.mem_product.mpr;constructor
    · rcases Finset.mem_union.mp pl with yes|guard
      · exact (fanMem.mp yes).choose_spec.2.1
      · exact (clearR (fanDirty F ho pref guardL guard)).elim
    · rcases Finset.mem_union.mp qr with yes|guard
      · exact (fanMem.mp yes).choose_spec.2.1
      · exact (clearL (fanDirty H ho pref guardR guard)).elim
  have costsL:=Nat.add_le_add (fanCount F i) (fanCount F j)
  have costsR:=Nat.add_le_add (fanCount H x) (fanCount H y)
  have sizeL:L.card=(fan F i).card+(fan F j).card:=Finset.card_union_of_disjoint (fanDisjoint F ij)
  have sizeR:R.card=(fan H x).card+(fan H y).card:=Finset.card_union_of_disjoint (fanDisjoint H xy)
  have sizeS:S.card=R.card:=Finset.card_image_of_injective _ (Equiv.prodComm V V).injective
  have mass:=Finset.card_union_add_card_inter L S
  have union: (L∪S).card≤edges A B:=(Finset.card_le_card all).trans (graphCard A B).le
  have bound: (L∩S).card≤FreeRoute.g K f c i*FreeRoute.g K f (!c) x:=by
    simpa only [Finset.card_product] using Finset.card_le_card inside
  change _≤edges A B+_;omega
end Cached8101.Cross.BlockBudget.Six18
#print axioms Cached8101.Cross.BlockBudget.Six18.forceOverlap
