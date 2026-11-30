import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SixTests
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareLayers
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core)
open FreeRoute (G B)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1400000
noncomputable def graph (A B:Finset V):Finset (V×V):=B.biUnion fun y=>(A.filter (fun x=>x∈near y)) ×ˢ {y}
theorem graphMem {A B:Finset V} {q:V×V}:q∈graph A B ↔ q.1∈A ∧ q.2∈B ∧ q.1∈near q.2:=by
  constructor
  · intro qm;obtain ⟨y,yb,row⟩:=Finset.mem_biUnion.mp qm
    obtain ⟨xm,ym⟩:=Finset.mem_product.mp row
    have eq:=Finset.mem_singleton.mp ym
    exact ⟨(Finset.mem_filter.mp xm).1,eq ▸ yb,eq ▸ (Finset.mem_filter.mp xm).2⟩
  · rintro ⟨xa,yb,xy⟩;exact Finset.mem_biUnion.mpr ⟨q.2,yb,Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨xa,xy⟩,Finset.mem_singleton_self _⟩⟩
theorem graphCard (A B:Finset V):(graph A B).card=edges A B:=by
  classical
  let row:=fun y:V=>(A.filter (fun x=>x∈near y)) ×ˢ {y}
  have dis:(B:Set V).PairwiseDisjoint row:=by
    intro a _ b _ ne;apply Finset.disjoint_left.mpr;intro q qa qb
    exact ne ((Finset.mem_singleton.mp (Finset.mem_product.mp qa).2).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp qb).2))
  change (B.biUnion row).card=_
  rw [Finset.card_biUnion dis];simp only [row,Finset.card_product,Finset.card_singleton,Nat.mul_one];rfl

noncomputable def fan {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s:OperandId 20):Finset (V×V):=
  (F.group s).biUnion (fun p=>(G K f c s).erase p ×ˢ {R.toPacking.mate p})
theorem fanMem {K f c} {R:ProfileRoute K f c} {F:FreeRoute K f c R} {s q}:q∈fan F s ↔
    ∃p∈F.group s,q.1∈G K f c s ∧ q.1≠p ∧ q.2=R.toPacking.mate p:=by
  constructor
  · intro qm;obtain ⟨p,pm,row⟩:=Finset.mem_biUnion.mp qm
    obtain ⟨xm,ym⟩:=Finset.mem_product.mp row;obtain ⟨ne,mem⟩:=Finset.mem_erase.mp xm
    exact ⟨p,pm,mem,ne,Finset.mem_singleton.mp ym⟩
  · rintro ⟨p,pm,mem,ne,eq⟩;exact Finset.mem_biUnion.mpr ⟨p,pm,Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ne,mem⟩,Finset.mem_singleton.mpr eq⟩⟩

theorem fanCount {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (s):ce (F.t s) (FreeRoute.g K f c s)≤(fan F s).card:=by
  classical
  let I:=F.group s;let X:=G K f c s;let row:=fun p:V=>X.erase p ×ˢ {R.toPacking.mate p}
  have dis:(I:Set V).PairwiseDisjoint row:=by
    intro p pm q qm ne;apply Finset.disjoint_left.mpr;intro arc ap aq
    have eq: R.toPacking.mate p=R.toPacking.mate q:=(Finset.mem_singleton.mp (Finset.mem_product.mp ap).2).symm.trans (Finset.mem_singleton.mp (Finset.mem_product.mp aq).2)
    exact ne (R.toPacking.unique (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1 eq)
  change I.card*X.card-min I.card X.card≤(I.biUnion row).card
  rw [Finset.card_biUnion dis]
  simp only [row,Finset.card_product,Finset.card_singleton,Nat.mul_one]
  exact Nat.sub_le_of_le_add (FreeRoute.erasedSum I X)

theorem fanDisjoint {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) {i j} (ij:i≠j):Disjoint (fan F i) (fan F j):=by
  apply Finset.disjoint_left.mpr;intro arc ai aj
  obtain ⟨p,pm,_,_,ep⟩:=fanMem.mp ai;obtain ⟨q,qm,_,_,eq⟩:=fanMem.mp aj
  have same:=R.toPacking.unique (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1 (ep.symm.trans eq)
  exact ij ((Finset.mem_filter.mp pm).2.symm.trans ((congrArg F.label same).trans (Finset.mem_filter.mp qm).2))

theorem fanGraph {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) (s):
    fan F s⊆graph (tagged f c) (tagged f (!c)):=by
  intro arc am;obtain ⟨p,pm,xm,ne,eq⟩:=fanMem.mp am
  exact graphMem.mpr ⟨FreeRoute.taggedClearMem xm,eq ▸ R.toPacking.mates p (Finset.mem_filter.mp pm).1,
    eq ▸ F.forces ho pref pm (Finset.mem_union_left _ xm) ne⟩

theorem fanDirty {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) {s arc}
    (guard:1≤FreeRoute.b K f c s) (am:arc∈fan F s):arc.2∈(fringe K f c).biUnion near:=by
  obtain ⟨p,pm,_,_,eq⟩:=fanMem.mp am
  obtain ⟨q,qm⟩:=Finset.card_pos.mp (show 0<(B K f c s).card from guard)
  have qu:q∈fringe K f c:=(Finset.mem_inter.mp (Finset.mem_sdiff.mp qm).1).1
  have ne:q≠p:=fun same=>(Finset.mem_sdiff.mp qu).2 (same ▸ (Finset.mem_filter.mp pm).1)
  have adj:q∈near arc.2:=eq ▸ F.forces ho pref pm (Finset.mem_union_right _ qm) ne
  exact Finset.mem_biUnion.mpr ⟨q,qu,near_mem.mpr (near_mem.mp adj).symm⟩
end Cached8101.Cross.BlockBudget.Six18
