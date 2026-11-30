import PEqualNP.Research.L_meta_8101.L_meta_8101_P10ProfileRoute
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted (omissions localOmission omissionPencil)
attribute [local irreducible] core vertices near pureSigns omissions
set_option maxHeartbeats 750000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}
theorem ProfileRoute.fullDemand (R : ProfileRoute K f c) (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) :
    (tagged f c).card*((core K.A K.B c).card-1)≤edges (core K.A K.B c) (tagged f (!c))+
      ∑s∈labelsAll K f c,pencilCost K f c s := by
  classical
  let T:=tagged f c; let A:=core K.A K.B c; let J:=labelsAll K f c
  let pairs (p : V):=({p}:Finset V) ×ˢ A.erase p
  let own (p : V):=({p}:Finset V) ×ˢ (near (R.toPacking.mate p)∩A)
  let rect (s : OperandId 20):=tagHeld K f c s ×ˢ omissions K c s
  have dis : (T : Set V).PairwiseDisjoint pairs:=by
    intro p _ q _ ne
    exact Finset.disjoint_left.mpr (fun b bp bq => ne
      ((Finset.mem_singleton.mp (Finset.mem_product.mp bp).1).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp bq).1)))
  have card : (T.biUnion pairs).card=T.card*(A.card-1):=by
    rw [Finset.card_biUnion dis]
    have eq (p) (pt : p∈T) : (pairs p).card=A.card-1:=by
      have h:=Finset.card_erase_add_one (taggedInCore ho pref c pt)
      change (({p}:Finset V) ×ˢ A.erase p).card=_
      rw [Finset.card_product,Finset.card_singleton,one_mul]
      change (A.erase p).card+1=A.card at h; omega
    rw [Finset.sum_congr rfl eq,Finset.sum_const,smul_eq_mul]
  have incl : T.biUnion pairs⊆T.biUnion own ∪ J.biUnion rect:=by
    rintro ⟨p,b⟩ h
    obtain ⟨u,ut,hm⟩:=Finset.mem_biUnion.mp h
    obtain ⟨pu,bm⟩:=Finset.mem_product.mp hm; obtain rfl:=Finset.mem_singleton.mp pu
    obtain ⟨ne,ba⟩:=Finset.mem_erase.mp bm
    have pc:=mem_sameColor.mp (Finset.mem_filter.mp ut).1
    obtain ⟨s,sp,om⟩:=localOmission K pc ba ne
    by_cases eq : s=f p
    · apply Finset.mem_union_left; apply Finset.mem_biUnion.mpr; refine ⟨p,ut,Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,Finset.mem_inter.mpr ⟨?_,ba⟩⟩⟩
      exact omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp (R.toPacking.mates p ut)).1)
        (by rw [eq,←R.same p ut]; exact (ho _).1) om
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,backupSignDestination K ho pref pc (mem_positions.mp sp) eq,
        Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨ut,mem_positions.mp sp⟩,om⟩⟩)
  have ownCap : (T.biUnion own).card≤edges A (tagged f (!c)):=by
    have sum : (∑p∈T,(own p).card)=∑p∈T,degree A (R.toPacking.mate p):=by simp only [own,Finset.card_product,Finset.card_singleton,one_mul,intersections]
    exact (Finset.card_biUnion_le.trans sum.le).trans (by rw [←Finset.sum_image R.toPacking.unique]; exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates))
  have alt : (J.biUnion rect).card≤∑s∈J,pencilCost K f c s:=by
    simpa only [rect,Finset.card_product,pencilCost] using (Finset.card_biUnion_le (s:=J) (t:=rect))
  rw [←card]
  exact (Finset.card_le_card incl).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ownCap alt))

theorem mixedOtherCap (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) {c s}
    (mix : s∈mixed K f c) (hit : 0<(tagHeld K f (!c) s).card) : (omissions K c s).card≤1 := by
  obtain ⟨q,qh⟩:=Finset.card_pos.mp hit
  obtain ⟨qt,qs⟩:=Finset.mem_inter.mp qh
  by_contra! two
  have thin : (sector K (!c) s).card≤1:=by by_contra! many; have cut:=Restricted.doubleOmitCap K (d:=c) (s:=s) many; omega
  have qc:=mem_sameColor.mp (Finset.mem_filter.mp qt).1
  have ord : Owns K.A K.B q s:=by
    refine ⟨qs,fun p ps col => ?_⟩
    exact (Finset.card_le_one.mp thin) p (Finset.mem_inter.mpr ⟨ps,mem_sameColor.mpr (col.trans qc)⟩)
      q (Finset.mem_inter.mpr ⟨qs,mem_sameColor.mpr qc⟩)
  exact Restricted.tightTagCannotOwnUnused K ho pref tight qt (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mix).1).1 ord

theorem mixedFive (K : Candidate) {f : V→OperandId 20} {c s} (mix : s∈mixed K f c) : (omissions K c s).card≤5 := by
  by_cases nz : (omissions K c s).Nonempty
  · obtain ⟨v,_,incl⟩:=Restricted.oneOmitPencil K (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp mix).1).1 (Finset.mem_sdiff.mp mix).2 nz
    exact (Finset.card_le_card incl).trans (nearFive v).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp nz,Finset.card_empty]; decide
end Cached8101.Cross
#print axioms Cached8101.Cross.ProfileRoute.fullDemand
