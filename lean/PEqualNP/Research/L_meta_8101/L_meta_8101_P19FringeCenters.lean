import PEqualNP.Research.L_meta_8101.L_meta_8101_P19DegreeWindow
namespace Cached8101.Cross.BlockBudget.Center19
open SixCore (core coreMem)
open FreeRoute (G g)
open ProfileRoute (v)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1400000

/-- Tagged vertices on c holding at least one opposite fringe vertex's own sign. -/
noncomputable def holders (K:Candidate) (f:V→OperandId 20) (c:Bool):Finset V:=
  (tagged f c).filter fun y=>∃p∈fringe K f (!c),y∈vertices K.A K.B (f p)

/-- Opposite tagged vertices whose pencil contains all clear tagged holders of s.
The sign must hold a fringe member and admit such a pencil for the actual backup group. -/
noncomputable def centers {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s:OperandId 20):Finset V:=
  (tagged f (!c)).filter fun y=>0<v K f c s ∧ ¬(2≤F.t s ∧ 3≤g K f c s) ∧ G K f c s⊆near y

def cap (k v t g:Nat):Nat:=if v=0 ∨ (2≤t ∧ 3≤g) then 0 else
  if 2≤g then 1 else if g=1 then 5 else k

theorem centersBound {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (s):
    (centers F s).card≤cap (paired f).card (v K f c s) (F.t s) (g K f c s):=by
  classical
  unfold cap;split
  · rename_i bad
    have nil:centers F s=∅:=Finset.eq_empty_iff_forall_notMem.mpr (by
      intro y ym;obtain ⟨_,pos,usable,_⟩:=Finset.mem_filter.mp ym;rcases bad with z|no <;> first | omega | exact usable no)
    simp [nil]
  split
  · rename_i many
    by_contra! large
    obtain ⟨y,ym,z,zm,ne⟩:=Finset.one_lt_card.mp large
    have sub:G K f c s⊆near y∩near z:=Finset.subset_inter
      (Finset.mem_filter.mp ym).2.2.2 (Finset.mem_filter.mp zm).2.2.2
    exact (Nat.not_le_of_gt many) ((Finset.card_le_card sub).trans (commonSmall _ _ ne))
  split
  · rename_i one
    obtain ⟨p,pm⟩:=Finset.card_pos.mp (show 0<(G K f c s).card by change 0<g K f c s;omega)
    have sub:centers F s⊆near p:=by
      intro y ym;exact near_mem.mpr (near_mem.mp ((Finset.mem_filter.mp ym).2.2.2 pm)).symm
    exact (Finset.card_le_card sub).trans_eq (nearFive _)
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (taggedCount ho _)

theorem holderCapacity {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f):
    (holders K f (!c)).card≤∑s∈freeFor K f c,cap (paired f).card (v K f c s) (F.t s) (g K f c s):=by
  classical
  have cover:holders K f (!c)⊆(freeFor K f c).biUnion (centers F):=by
    intro y ym;obtain ⟨tag,p,pm,yh⟩:=Finset.mem_filter.mp ym
    rw [Bool.not_not] at pm
    have col:=mem_sameColor.mp (Finset.mem_filter.mp tag).1
    obtain ⟨s,free,ps,_,line⟩:=Fringe18.witness K ho pref pm yh (fun eq=>negFlip c (col.symm.trans eq))
    have pencil:=Fringe18.tagSubset pm line
    have live:0<v K f c s:=Finset.card_pos.mpr ⟨p,Finset.mem_inter.mpr ⟨pm,ps⟩⟩
    refine Finset.mem_biUnion.mpr ⟨s,free,Finset.mem_filter.mpr ⟨tag,live,?_,pencil⟩⟩
    rintro ⟨large,big⟩;have h:=Fringe18.pencilLimit F ho pref large pencil;omega
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun s _=>centersBound F ho s))

theorem primaryDemand {K f c} (R:ProfileRoute K f c):
    (∑s∈unpairedCoreSigns K f c,R.n s)≤(holders K f c).card:=by
  classical
  let X:=unpairedCoreSigns K f c
  let Y:=(tagged f c).filter fun y=>R.toPacking.label y∈X
  have map:(Y:Set V).MapsTo R.toPacking.label ↑X:=fun y ym=>(Finset.mem_filter.mp ym).2
  have fiber {s} (hs:s∈X):R.toPacking.group s=Y.filter (fun y=>R.toPacking.label y=s):=by
    ext y;constructor
    · intro ym;obtain ⟨yt,eq⟩:=Finset.mem_filter.mp ym;exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨yt,eq ▸ hs⟩,eq⟩
    · intro ym;obtain ⟨inside,eq⟩:=Finset.mem_filter.mp ym;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp inside).1,eq⟩
  have sum:(∑s∈X,R.n s)=Y.card:=by
    change (∑s∈X,(R.toPacking.group s).card)=Y.card
    rw [Finset.sum_congr rfl (fun s hs=>congrArg Finset.card (fiber hs))]
    simpa using Finset.sum_fiberwise_of_maps_to map (fun _=>1:V→Nat)
  have sub:Y⊆holders K f c:=by
    intro y ym;obtain ⟨yt,owned⟩:=Finset.mem_filter.mp ym
    obtain ⟨p,pm,eq⟩:=Finset.mem_image.mp owned
    exact Finset.mem_filter.mpr ⟨yt,p,pm,eq ▸ R.holds y yt⟩
  exact sum.le.trans (Finset.card_le_card sub)
end Cached8101.Cross.BlockBudget.Center19
#print axioms Cached8101.Cross.BlockBudget.Center19.holderCapacity
