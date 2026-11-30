import PEqualNP.Research.L_meta_8101.L_meta_8101_P19SingleHolder
namespace Cached8101.Cross.Reserve19
open SixCore (core coreMem)
open FreeRoute (G B g b)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1500000

noncomputable def patch (K:Candidate) (f:V→OperandId 20) (c:Bool) (s:OperandId 20) (p:V):Finset V:=
  (G K f c s∪B K f c s).erase p
theorem patchLimit {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {p s y}
    (two:2≤F.t s) (line:patch K f c s p⊆near y):(patch K f c s p).card≤2:=by
  classical
  let X:=patch K f c s p
  obtain ⟨u,um,v,vm,diff⟩:=Finset.one_lt_card.mp (show 1<(F.group s).card from two)
  have distinct:R.toPacking.mate u≠R.toPacking.mate v:=fun eq=>diff (R.toPacking.unique (Finset.mem_filter.mp um).1 (Finset.mem_filter.mp vm).1 eq)
  obtain ⟨q,qm,ne⟩:∃q∈F.group s,R.toPacking.mate q≠y:=by
    by_cases eq:R.toPacking.mate u=y
    · exact ⟨v,vm,fun rhs=>distinct (eq.trans rhs.symm)⟩
    · exact ⟨u,um,eq⟩
  have sub:X.erase q⊆near (R.toPacking.mate q)∩near y:=by
    intro a ax;obtain ⟨neq,am⟩:=Finset.mem_erase.mp ax
    exact Finset.mem_inter.mpr ⟨F.forces ho pref qm (Finset.mem_erase.mp am).2 neq,line am⟩
  have small: (X.erase q).card≤1:=(Finset.card_le_card sub).trans (commonSmall _ _ ne)
  change X.card≤2
  by_cases qx:q∈X
  · have k:=Finset.card_erase_add_one qx;omega
  · simpa [Finset.erase_eq_of_notMem qx] using small.trans (by decide : 1≤2)

noncomputable def coversAt {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (p:V) (s:OperandId 20):Finset V:=(tagged f (!c)).filter fun y=>
  p∈vertices K.A K.B s ∧ (F.t s<2 ∨ (patch K f c s p).card≤2) ∧ patch K f c s p⊆near y

theorem paidFringe {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {p} (pu:p∈fringe K f c):
    tagHeld K f (!c) (f p)⊆(freeFor K f c).biUnion (coversAt F p) ∧
      ∃s∈freeFor K f c,p∈vertices K.A K.B s ∧ (F.t s<2 ∨ (patch K f c s p).card≤2):=by
  have use (y) (yh:y∈vertices K.A K.B (f p)) (yc:color y≠c):
      ∃s∈freeFor K f c,p∈vertices K.A K.B s ∧ (F.t s<2 ∨ (patch K f c s p).card≤2) ∧ patch K f c s p⊆near y:=by
    obtain ⟨s,fs,ps,_,line⟩:=BlockBudget.Fringe18.witness K ho pref pu yh yc
    exact ⟨s,fs,ps,or_iff_not_imp_left.mpr (fun big=>patchLimit F ho pref (by omega) line),line⟩
  constructor
  · intro y ym;obtain ⟨yt,yh⟩:=Finset.mem_inter.mp ym
    have col:=mem_sameColor.mp (Finset.mem_filter.mp yt).1
    obtain ⟨s,fs,ps,ok,line⟩:=use y yh (fun eq=>negFlip c (col.symm.trans eq))
    exact Finset.mem_biUnion.mpr ⟨s,fs,Finset.mem_filter.mpr ⟨yt,ps,ok,line⟩⟩
  · obtain ⟨y,yh,yc⟩:=otherOnOwned ho (Finset.mem_sdiff.mp pu).1
    obtain ⟨s,fs,ps,ok,_⟩:=use y yh yc;exact ⟨s,fs,ps,ok⟩

theorem columnBounds {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (ho:∀v,Owns K.A K.B v (f v)) (p s):
    let C:=coversAt F p s;let X:=patch K f c s p
    C.card≤(paired f).card ∧ (2≤X.card → C.card≤1) ∧ (1≤X.card → C.card≤5) ∧
    (∀q∈X,C.card≤degree (tagged f (!c)) q) ∧
    (p∉vertices K.A K.B s ∨ (2≤F.t s ∧ 3≤X.card) → C.card=0):=by
  classical
  let C:=coversAt F p s;let X:=patch K f c s p
  have bound (q) (qx:q∈X):C.card≤degree (tagged f (!c)) q:=by
    apply Finset.card_le_card;intro y ym
    obtain ⟨tag,_,_,line⟩:=Finset.mem_filter.mp ym
    exact Finset.mem_filter.mpr ⟨tag,near_mem.mpr (near_mem.mp (line qx)).symm⟩
  refine ⟨(Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (taggedCount ho _),?_,?_,bound,?_⟩
  · intro many;by_contra! large
    obtain ⟨u,um,v,vm,ne⟩:=Finset.one_lt_card.mp large
    have sub:X⊆near u∩near v:=Finset.subset_inter (Finset.mem_filter.mp um).2.2.2 (Finset.mem_filter.mp vm).2.2.2
    exact (Nat.not_le_of_gt many) ((Finset.card_le_card sub).trans (commonSmall _ _ ne))
  · intro pos;obtain ⟨q,qx⟩:=Finset.card_pos.mp pos;exact (bound q qx).trans (maxDegree _ _)
  · intro no;apply Finset.card_eq_zero.mpr;apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y ym;obtain ⟨_,ps,ok,_⟩:=Finset.mem_filter.mp ym;rcases no with bad|⟨big,large⟩
    · exact bad ps
    · rcases ok with lt|le <;> omega

theorem fringePerPoint {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {i j p} (ij:i≠j) (pu:p∈fringe K f c):
    (if p∈vertices K.A K.B i then R.n i else 0)+(if p∈vertices K.A K.B j then R.n j else 0)≤degree (tagged f (!c)) p ∧
    (if p∈B K f c i then F.t i else 0)+(if p∈B K f c j then F.t j else 0)≤degree (tagged f (!c)) p:=by
  classical
  have bound (L H:Finset V) (S W:Finset V) (lsub:L⊆tagged f c) (hsub:H⊆tagged f c)
      (apart:Disjoint L H)
      (lc:∀q∈L,p∈S → p∈near (R.toPacking.mate q))
      (hc:∀q∈H,p∈W → p∈near (R.toPacking.mate q)):
      (if p∈S then L.card else 0)+(if p∈W then H.card else 0)≤degree (tagged f (!c)) p:=by
    let L':=if p∈S then L else ∅;let H':=if p∈W then H else ∅
    have ll:L'⊆L:=by by_cases yes:p∈S <;> simp [L',yes]
    have hh:H'⊆H:=by by_cases yes:p∈W <;> simp [H',yes]
    have cap:((L'∪H').image R.toPacking.mate).card≤degree (tagged f (!c)) p:=by
      apply Finset.card_le_card;intro m mm;obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp mm
      rcases Finset.mem_union.mp qm with hit|hit
      · have ps:p∈S:=by by_contra no;simp [L',no] at hit
        exact Finset.mem_filter.mpr ⟨R.toPacking.mates q (lsub (ll hit)),near_mem.mpr (near_mem.mp (lc q (ll hit) ps)).symm⟩
      · have ps:p∈W:=by by_contra no;simp [H',no] at hit
        exact Finset.mem_filter.mpr ⟨R.toPacking.mates q (hsub (hh hit)),near_mem.mpr (near_mem.mp (hc q (hh hit) ps)).symm⟩
    rw [Finset.card_image_of_injOn (R.toPacking.unique.mono (Finset.union_subset (ll.trans lsub) (hh.trans hsub))),
      Finset.card_union_of_disjoint (apart.mono ll hh)] at cap
    by_cases ps:p∈S <;> by_cases pw:p∈W <;> simpa only [L',H',ps,pw,ite_true,ite_false,Finset.card_empty] using cap
  have dis (lab:V→OperandId 20):Disjoint ((tagged f c).filter fun q=>lab q=i) ((tagged f c).filter fun q=>lab q=j):=
    Finset.disjoint_left.mpr fun q a b=>ij ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have primary (s q) (qm:q∈R.toPacking.group s) (ps:p∈vertices K.A K.B s):p∈near (R.toPacking.mate q):=by
    obtain ⟨qt,lab⟩:=Finset.mem_filter.mp qm
    have col:=mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp pu).1).1
    exact R.localize q qt p (Finset.mem_inter.mpr ⟨lab ▸ ps,col⟩) (fun e=>(Finset.mem_sdiff.mp pu).2 (e ▸ qt))
  have back (s q) (qm:q∈F.group s) (ps:p∈B K f c s):p∈near (R.toPacking.mate q):=
    F.forces ho pref qm (Finset.mem_union_right _ ps) (fun e=>(Finset.mem_sdiff.mp pu).2 (e ▸ (Finset.mem_filter.mp qm).1))
  exact ⟨bound _ _ _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _) (dis R.toPacking.label) (primary i) (primary j),
    bound _ _ _ _ (Finset.filter_subset _ _) (Finset.filter_subset _ _) (dis F.label) (back i) (back j)⟩
end Cached8101.Cross.Reserve19
#print axioms Cached8101.Cross.Reserve19.fringePerPoint
