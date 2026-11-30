import PEqualNP.Research.L_meta_8101.L_meta_8101_P20CoreClasses
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1400000

/-- A fringe owner with one available pure sign and no opposite fringe-owned position
forces its *entire* tagged group onto each opposite holder, even tags meeting the fringe. -/
theorem fullPencil {K f c q r s} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (qu:q∈fringe K f c) (other:fringe K f (!c)={r})
    (noMix:mixed K f c=∅) (only:∀j∈pureSigns K f c,q∈vertices K.A K.B j → j=s)
    (absent:q∉vertices K.A K.B (f r)) {y} (yh:y∈tagHeld K f (!c) (f q)):
    tagHeld K f c s⊆near y:=by
  obtain ⟨yt,hit⟩:=Finset.mem_inter.mp yh
  intro u held
  obtain ⟨tag,us⟩:=Finset.mem_inter.mp held
  have quc:=Finset.mem_sdiff.mp qu
  exact classHolder ho pref (coreMem.mp quc.1).1 (taggedInCore ho pref c tag)
    (fun e=>quc.2 (e ▸ tag)) (mem_sameColor.mp (Finset.mem_filter.mp yt).1) hit
    (fun j jm take=>(only j jm take).symm ▸ us)
    (fun _ jm=>False.elim (Finset.notMem_empty _ (noMix ▸ jm)))
    (fun v vm hit=>False.elim (absent (Finset.mem_singleton.mp (other ▸ vm) ▸ hit)))

theorem fullPencilCap {K f c q s} (line:∀y∈tagHeld K f (!c) (f q),tagHeld K f c s⊆near y)
    (two:2≤h K f c s):h K f (!c) (f q)≤1:=by
  by_contra! many
  obtain ⟨y,ym,z,zm,ne⟩:=Finset.one_lt_card.mp many
  exact (Nat.not_le_of_gt two) ((Finset.card_le_card (Finset.subset_inter (line y ym) (line z zm))).trans (commonSmall _ _ ne))

theorem addOutside {C N O:Finset V} (pay:Prop) [Decidable pay] (cov:C⊆N∪O)
    (extra:pay → ∃u∈N,u∉C):C.card+(if pay then 1 else 0)≤N.card+O.card:=by
  classical
  by_cases charged:pay
  · obtain ⟨u,un,uc⟩:=extra charged
    have sub:insert u C⊆N∪O:=Finset.insert_subset (Finset.mem_union_left _ un) cov
    simpa only [if_pos charged,Finset.card_insert_of_notMem uc] using
      ((Finset.card_le_card sub).trans (Finset.card_union_le N O))
  · simpa only [if_neg charged,Nat.add_zero] using (Finset.card_le_card cov).trans (Finset.card_union_le N O)

theorem subsetCharge {T H:Finset V} (sub:H⊆T) (d:Nat):
    (∑v∈T,if v∈H then d else 0)=H.card*d:=by
  rw [←Finset.sum_filter]
  have same:T.filter (fun v=>v∈H)=H:=by ext v;simp only [Finset.mem_filter];exact ⟨And.right,fun h=>⟨sub h,h⟩⟩
  rw [same,Finset.sum_const,smul_eq_mul]
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.fullPencil
