import PEqualNP.Research.L_meta_8101.L_meta_8101_P20CoreClasses
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core taggedInCore)
open Restricted (omissions)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1400000

noncomputable def exempt (K:Candidate) (f:V→OperandId 20) (c:Bool):Finset V:=
  (mixed K f c).biUnion (omissions K c) ∪ (fringe K f (!c)).biUnion near

theorem partitionDegree {K f c u s} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f)
    (count:(∑i∈pureSigns K f c,h K f c i)=(tagged f c).card)
    (ut:u∈tagged f c) (out:u∉exempt K f c) (sp:s∈pureSigns K f c) (us:u∈vertices K.A K.B s):
    h K f c s-1≤degree (tagged f (!c)) u:=by
  classical
  let J:=tagHeld K f c s
  have jm:u∈J:=Finset.mem_inter.mpr ⟨ut,us⟩
  have q:=classDegree R ho pref (taggedInCore ho pref c ut) (J:=J) Finset.inter_subset_left
    (by
      intro p pj i ip ph
      obtain ⟨tag,ps⟩:=Finset.mem_inter.mp pj
      obtain ⟨j,_,unique⟩:=uniquePureAt ho pref count tag
      have eq:i=s:=(unique i ⟨ip,ph⟩).trans (unique s ⟨sp,ps⟩).symm
      exact eq.symm ▸ us)
    (fun _ _ i im _ om=>out (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,im,om⟩)))
    (fun _ _ v vm _ adj=>out (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,vm,adj⟩)))
  have er:=Finset.card_erase_add_one jm
  change J.card-1≤_;omega

theorem partitionBudget {K f c} {minSize base:Nat} (R:ProfileRoute K f c)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (count:(∑i∈pureSigns K f c,h K f c i)=(tagged f c).card)
    (size:∀i∈pureSigns K f c,minSize≤h K f c i)
    (floor:∀u∈tagged f c,base≤degree (tagged f (!c)) u):
    let C:=tagged f c \ exempt K f c
    C.card*(minSize-1)+((tagged f c)\C).card*base≤edges (tagged f (!c)) (tagged f c):=by
  classical
  let T:=tagged f c;let C:=T\exempt K f c
  have first (u) (um:u∈C):minSize-1≤degree (tagged f (!c)) u:=by
    obtain ⟨tag,out⟩:=Finset.mem_sdiff.mp um
    obtain ⟨i,im,_,hold⟩:=corePureSign K ho (taggedInCore ho pref c tag)
    exact (Nat.sub_le_sub_right (size i im) 1).trans
      (partitionDegree R ho pref count tag out im (Finset.mem_inter.mp hold).1)
  have tot:=Finset.sum_sdiff (f:=degree (tagged f (!c))) (show C⊆T from Finset.sdiff_subset)
  have a:=Finset.sum_le_sum first
  have b:=Finset.sum_le_sum (s:=T\C) (fun u um=>floor u (Finset.mem_sdiff.mp um).1)
  simp only [Finset.sum_const,smul_eq_mul] at a b
  change C.card*(minSize-1)+(T\C).card*base≤∑u∈T,degree (tagged f (!c)) u
  omega
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.partitionBudget
