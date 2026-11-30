import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareLayers
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core coreMem taggedInCore)
open ProfileRoute (h v)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1200000
abbrev dep (f:V→OperandId 20) (c:Bool) (j:Nat):=(depth (tagged f c) (tagged f (!c)) j).card
def hi (d n h:Nat):Nat:=if d<h then n else 0
theorem primaryDepth {K f c} (R:ProfileRoute K f c) (d:Nat):
    (∑s∈labelsAll K f c,hi d (R.n s) (h K f c s))≤dep f c d:=by
  classical
  let T:=tagged f c;let M:=tagged f (!c)
  let U:=T.filter fun p=>d≤degree T (R.toPacking.mate p)
  let amount:=fun s=>(U.filter fun p=>R.toPacking.label p=s).card
  have one (s):hi d (R.n s) (h K f c s)≤amount s:=by
    unfold hi;split
    · rename_i large
      apply Finset.card_le_card
      intro p pm;obtain ⟨pt,lab⟩:=Finset.mem_filter.mp pm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨pt,(show d≤h K f c s-1 by omega).trans (R.perTag pm).1⟩,lab⟩
    · exact Nat.zero_le _
  have map:(U:Set V).MapsTo R.toPacking.label ↑(labelsAll K f c):=fun p pm=>R.toPacking.labels p (Finset.mem_filter.mp pm).1
  have sum:(∑s∈labelsAll K f c,amount s)=U.card:=by
    simpa only [amount,Finset.sum_const,smul_eq_mul,Nat.mul_one] using Finset.sum_fiberwise_of_maps_to map (fun _=>(1:Nat))
  have sub:U.image R.toPacking.mate⊆depth T M d:=by
    intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (Finset.mem_filter.mp pm).1,(Finset.mem_filter.mp pm).2⟩
  have cap:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (R.toPacking.unique.mono (Finset.filter_subset _ _))] at cap
  exact (Finset.sum_le_sum fun s _=>one s).trans (sum.le.trans cap)

theorem backupDepth {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f) {s d} (large:d<FreeRoute.g K f c s):
    F.t s≤dep f c d:=by
  classical
  have sub:(F.group s).image R.toPacking.mate⊆depth (tagged f c) (tagged f (!c)) d:=by
    intro y ym; obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
    refine Finset.mem_filter.mpr ⟨R.toPacking.mates p (Finset.mem_filter.mp pm).1,?_⟩
    let G:=FreeRoute.G K f c s
    have cap:G.erase p⊆(tagged f c).filter fun q=>q∈near (R.toPacking.mate p):=by
      intro q qm;obtain ⟨qp,qg⟩:=Finset.mem_erase.mp qm
      exact Finset.mem_filter.mpr ⟨FreeRoute.taggedClearMem qg,F.forces ho pref pm (Finset.mem_union_left _ qg) qp⟩
    have card:=Finset.card_le_card cap
    change _≤degree _ _ at card
    change d<G.card at large
    by_cases pg:p∈G
    · have eq:=Finset.card_erase_add_one pg;omega
    · rw [Finset.erase_eq_of_notMem pg] at card;omega
  have le:=Finset.card_le_card sub
  have inj:Set.InjOn R.toPacking.mate ↑(F.group s):=R.toPacking.unique.mono (Finset.filter_subset _ _)
  rwa [Finset.card_image_of_injOn inj] at le

theorem twoThin {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (k:(paired f).card=6) (b:(core K.A K.B (!c)).card=9)
    (pair:pureSigns K f c={i,j}) (empty:mixed K f c=∅) (big:2≤h K f c i ∧ 2≤h K f c j) (few:dep f c 1≤4):
    ∃u v w:OperandId 20,u≠v ∧ u≠w ∧ v≠w ∧ unpairedCoreSigns K f c={u,v,w} ∧
      R.n u=1 ∧ h K f c u=1 ∧ R.n v=1 ∧ h K f c v=1:=by
  classical
  let T:=tagged f c;let M:=tagged f (!c);let U:=T.filter fun p=>1≤degree T (R.toPacking.mate p)
  let L:=T\U
  have cap:U.card≤dep f c 1:=by
    have sub:U.image R.toPacking.mate⊆depth T M 1:=by
      intro y ym;obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp ym
      exact Finset.mem_filter.mpr ⟨R.toPacking.mates p (Finset.mem_filter.mp pm).1,(Finset.mem_filter.mp pm).2⟩
    have le:=Finset.card_le_card sub
    rwa [Finset.card_image_of_injOn (R.toPacking.unique.mono (Finset.filter_subset _ _))] at le
  have split:=Finset.card_sdiff_add_card_eq_card (show U⊆T from Finset.filter_subset _ _)
  change L.card+U.card=T.card at split
  have tc:T.card=6:=(taggedCount ho c).trans k
  obtain ⟨p,pm,q,qm,pq⟩:=Finset.one_lt_card.mp (show 1<L.card by omega)
  let X:=unpairedCoreSigns K f c;let label:=R.toPacking.label
  have thin (p) (pm:p∈L):label p∈X ∧ R.n (label p)=1 ∧ h K f c (label p)=1:=by
    obtain ⟨pt,no⟩:=Finset.mem_sdiff.mp pm
    have pg:p∈R.toPacking.group (label p):=Finset.mem_filter.mpr ⟨pt,rfl⟩
    have npos:0<R.n (label p):=Finset.card_pos.mpr ⟨p,pg⟩
    have nh:R.n (label p)≤h K f c (label p):=Finset.card_le_card (R.groupInHeld _)
    have deg:degree T (R.toPacking.mate p)=0:=by
      by_contra! pos;exact no (Finset.mem_filter.mpr ⟨pt,by omega⟩)
    have hle: h K f c (label p)-1≤degree T (R.toPacking.mate p):=(R.perTag pg).1
    have hl:h K f c (label p)=1:=by omega
    refine ⟨?_,by omega,hl⟩
    rcases Finset.mem_union.mp (R.toPacking.labels p pt) with free|good
    · have pure:label p∈pureSigns K f c:=by
        by_contra n;have live:label p∈mixed K f c:=Finset.mem_sdiff.mpr ⟨free,n⟩
        rw [empty] at live;exact Finset.notMem_empty _ live
      simp only [pair,Finset.mem_insert,Finset.mem_singleton] at pure
      rcases pure with eq|eq <;> rw [eq] at hl <;> omega
    · exact good
  obtain ⟨px,pn,ph⟩:=thin p pm;obtain ⟨qx,qn,qh⟩:=thin q qm
  have diff:label p≠label q:=by
    intro eq
    have memp:p∈R.toPacking.group (label p):=Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp pm).1,rfl⟩
    have memq:q∈R.toPacking.group (label p):=Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp qm).1,eq.symm⟩
    have two:=Finset.one_lt_card.mpr ⟨p,memp,q,memq,pq⟩
    change 1<R.n (label p) at two;omega
  let pairL:Finset (OperandId 20):={label p,label q}
  have inc:pairL⊆X:=Finset.insert_subset px (Finset.singleton_subset_iff.mpr qx)
  have xc:X.card≤(fringe K f (!c)).card:=Finset.card_image_le
  have inject:Set.InjOn f ↑(fringe K f (!c)):=fun p pm q qm eq=>sameOwnerInjective ho
    ((coreMem.mp (Finset.mem_sdiff.mp pm).1).1.trans (coreMem.mp (Finset.mem_sdiff.mp qm).1).1.symm) eq
  have xe:X.card=3:=by
    change ((fringe K f (!c)).image f).card=3
    rw [Finset.card_image_of_injOn inject,Fringe18.fringeCount ho pref,b,k]
  have pc:pairL.card=2:=Finset.card_pair diff
  obtain ⟨w,last⟩:=Finset.card_eq_one.mp (show (X\pairL).card=1 by rw [Finset.card_sdiff_of_subset inc,xe,pc])
  have outside:w∉pairL:=(Finset.mem_sdiff.mp (last ▸ Finset.mem_singleton_self w)).2
  have all:X={label p,label q,w}:=by
    ext s;by_cases sm:s∈pairL
    · exact iff_of_true (inc sm) (by simpa [pairL,Finset.mem_insert] using (show s=label p ∨ s=label q ∨ s=w from by
        rcases Finset.mem_insert.mp sm with h|h;exact .inl h;exact .inr (.inl (Finset.mem_singleton.mp h))))
    · have ex:s∈X ↔ s=w:=by rw [←Finset.mem_singleton,←last];simp [sm]
      simp only [pairL,Finset.mem_insert,Finset.mem_singleton,not_or] at sm
      simpa [sm.1,sm.2] using ex
  simp only [pairL,Finset.mem_insert,Finset.mem_singleton,not_or] at outside
  exact ⟨label p,label q,w,diff,Ne.symm outside.1,Ne.symm outside.2,all,pn,ph,qn,qh⟩
end Cached8101.Cross.BlockBudget.Six18
