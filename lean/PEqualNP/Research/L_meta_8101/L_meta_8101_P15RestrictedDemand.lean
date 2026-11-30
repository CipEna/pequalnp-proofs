import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10FullRectangles
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted (omissions localOmission omissionPencil omissionAbsent)
open BlockBudget (actual)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 950000
/-- Restrict the omitted vertices to any chosen subset of the same core,
while retaining the actual tagged requesters and their distinct mates. -/
theorem ProfileRoute.restrictedDemand {K f c} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (Q:Finset V) (sub:Q⊆core K.A K.B c):
    (∑p∈tagged f c,(Q.erase p).card)≤edges Q (tagged f (!c))+
      ∑s∈labelsAll K f c,(tagHeld K f c s).card*(Q∩omissions K c s).card:=by
  classical
  let T:=tagged f c; let A:=Q; let J:=labelsAll K f c
  let pairs (p : V):=({p}:Finset V) ×ˢ A.erase p
  let own (p : V):=({p}:Finset V) ×ˢ (near (R.toPacking.mate p)∩A)
  let rect (s : OperandId 20):=tagHeld K f c s ×ˢ (Q∩omissions K c s)
  have dis : (T : Set V).PairwiseDisjoint pairs:=by
    intro p _ q _ ne
    exact Finset.disjoint_left.mpr (fun b bp bq => ne
      ((Finset.mem_singleton.mp (Finset.mem_product.mp bp).1).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp bq).1)))
  have card : (T.biUnion pairs).card=∑p∈T,(Q.erase p).card:=by
    rw [Finset.card_biUnion dis]
    simp only [pairs,Finset.card_product,Finset.card_singleton,one_mul,A]
  have incl : T.biUnion pairs⊆T.biUnion own ∪ J.biUnion rect:=by
    rintro ⟨p,b⟩ h
    obtain ⟨u,ut,hm⟩:=Finset.mem_biUnion.mp h
    obtain ⟨pu,bm⟩:=Finset.mem_product.mp hm; obtain rfl:=Finset.mem_singleton.mp pu
    obtain ⟨ne,ba⟩:=Finset.mem_erase.mp bm
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp ut).1
    obtain ⟨s,sp,om⟩:=localOmission K pc (sub ba) ne
    by_cases eq : s=f p
    · apply Finset.mem_union_left; apply Finset.mem_biUnion.mpr; refine ⟨p,ut,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_inter.mpr ⟨?_,ba⟩⟩⟩
      exact omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp (R.toPacking.mates p ut)).1)
        (by rw [eq,←R.same p ut]; exact (ho _).1) om
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,backupSignDestination K ho pref pc (mem_positions.mp sp) eq,
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨ut,mem_positions.mp sp⟩,Finset.mem_inter.mpr ⟨ba,om⟩⟩⟩)
  have ownCap : (T.biUnion own).card≤edges A (tagged f (!c)):=by
    have sum : (∑p∈T,(own p).card)=∑p∈T,degree A (R.toPacking.mate p):=by simp only [own,Finset.card_product,Finset.card_singleton,one_mul,intersections]
    exact (Finset.card_biUnion_le.trans sum.le).trans (by rw [←Finset.sum_image R.toPacking.unique]; exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates))
  have alt : (J.biUnion rect).card≤∑s∈J,(tagHeld K f c s).card*(Q∩omissions K c s).card:=by
    simpa only [rect,Finset.card_product] using (Finset.card_biUnion_le (s:=J) (t:=rect))
  rw [←card]
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ownCap alt))
theorem ProfileRoute.splitDemand {K f c} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f):
    let k:=(paired f).card;let U:=fringe K f c;let T:=tagged f c;let J:=labelsAll K f c;let D:=actual K f c
    k*(k-1)≤D.z+∑s∈J,ProfileRoute.h K f c s*(T∩omissions K c s).card ∧
    k*U.card≤D.x+∑s∈J,ProfileRoute.h K f c s*(U∩omissions K c s).card:=by
  let T:=tagged f c;let U:=fringe K f c
  have t:=R.restrictedDemand ho pref T (taggedInCore ho pref c)
  have u:=R.restrictedDemand ho pref U Finset.sdiff_subset
  have tc (p) (pm:p∈T):(T.erase p).card=T.card-1:=Finset.card_erase_of_mem pm
  have uc (p) (pm:p∈T):(U.erase p).card=U.card:=by rw [Finset.erase_eq_of_notMem (show p∉U from fun pu=>(Finset.mem_sdiff.mp pu).2 pm)]
  rw [Finset.sum_congr rfl tc,Finset.sum_const,smul_eq_mul,show T.card=(paired f).card from taggedCount ho c] at t
  rw [Finset.sum_congr rfl uc,Finset.sum_const,smul_eq_mul,taggedCount ho] at u
  exact ⟨t,u⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.ProfileRoute.splitDemand
