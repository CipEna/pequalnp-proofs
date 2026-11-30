import PEqualNP.Research.L_meta_8101.L_meta_8101_P20FringePrice
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem)
open ProfileRoute (h v)
open FreeRoute (G g)
attribute [local irreducible] near vertices pureSigns
set_option maxHeartbeats 1300000

def pencilSlots (k t g v other:Nat):Nat:=
  if v=0 ∨ 0<other ∨ (2≤t ∧ 3≤g) then 0 else if 2≤g then 1 else k

/-- Count the opposite tagged holders of one fringe-owned position. An eligible
backup with two clear tagged centers can serve at most one of those holders. -/
theorem pencilCount {K f c q} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f) (qu:q∈fringe K f c):
    h K f (!c) (f q)≤∑s∈freeFor K f c,pencilSlots (paired f).card (F.t s)
      (g K f c s) (v K f c s) (v K f (!c) s):=by
  classical
  let Y:=tagHeld K f (!c) (f q)
  let C (s:OperandId 20):Finset V:=Y.filter fun y=>q∈vertices K.A K.B s ∧
    Disjoint (vertices K.A K.B s) (fringe K f (!c)) ∧ G K f c s⊆near y
  have sub:Y⊆(freeFor K f c).biUnion C:=by
    intro y ym
    obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have col:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
    obtain ⟨s,free,held,ds,line⟩:=Fringe18.witness K ho pref qu yh (fun z=>negFlip c (col.symm.trans z))
    exact Finset.mem_biUnion.mpr ⟨s,free,Finset.mem_filter.mpr
      ⟨ym,held,ds.mono_right (Finset.subset_insert _ _),Fringe18.tagSubset qu line⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  apply Finset.sum_le_sum;intro s _
  by_cases empty:C s=∅
  · rw [empty,Finset.card_empty];exact Nat.zero_le _
  obtain ⟨y,ym⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨_,hold,other,line⟩:=Finset.mem_filter.mp ym
  have pos:0<v K f c s:=Finset.card_pos.mpr ⟨q,Finset.mem_inter.mpr ⟨qu,hold⟩⟩
  have zero:v K f (!c) s=0:=by
    apply Finset.card_eq_zero.mpr
    exact Finset.disjoint_iff_inter_eq_empty.mp other.symm
  have weak:¬(2≤F.t s ∧ 3≤g K f c s):=by
    rintro ⟨a,b⟩;have h:=Fringe18.pencilLimit F ho pref a line;omega
  simp only [pencilSlots,zero,Nat.not_lt_zero,or_false,Nat.ne_of_gt pos,false_or,weak,ite_false]
  split
  · rename_i two
    by_contra! big
    obtain ⟨u,um,v',vm,ne⟩:=Finset.one_lt_card.mp big
    have cap: g K f c s≤1:=(Finset.card_le_card (Finset.subset_inter (Finset.mem_filter.mp um).2.2.2
      (Finset.mem_filter.mp vm).2.2.2)).trans (commonSmall _ _ ne)
    omega
  · exact (Finset.card_le_card (Finset.filter_subset ..)).trans
      ((Finset.card_le_card (Finset.inter_subset_left:Y⊆tagged f (!c))).trans_eq (taggedCount ho _))
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.pencilCount
