import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Spill
namespace Cached8101.Cross.FreeRoute
open SixCore (core taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 750000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
theorem tripleSpillsDisjoint (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {p q : V} (pt : p∈tagged f c) (qt : q∈tagged f c) (pq : p≠q)
    (shared : R.toPacking.label p=R.toPacking.label q) (three : 3≤(firstHolders R p).card) :
    Disjoint (F.spill p) (F.spill q) := by
  classical
  let H:=firstHolders R p
  have eq : firstHolders R q=H:=by unfold H firstHolders; rw [shared]
  have ph : p∈H:=Finset.mem_inter.mpr ⟨taggedInCore ho pref c pt,R.holds p pt⟩
  have qh : q∈H:=eq ▸ Finset.mem_inter.mpr ⟨taggedInCore ho pref c qt,R.holds q qt⟩
  have qer : q∈H.erase p:=Finset.mem_erase.mpr ⟨pq.symm,qh⟩
  have one:=Finset.card_erase_add_one ph; have two:=Finset.card_erase_add_one qer
  change 3≤H.card at three
  obtain ⟨u,um⟩:=Finset.card_pos.mp (show 0<((H.erase p).erase q).card by omega)
  obtain ⟨uq,ue⟩:=Finset.mem_erase.mp um; obtain ⟨up,uh⟩:=Finset.mem_erase.mp ue
  let N:=near (R.toPacking.mate p)∩near (R.toPacking.mate q)
  have small : N.card≤1:=commonSmall _ _ (fun e => pq (R.toPacking.unique pt qt e))
  have both {v : V} (vp : v∈F.jointHolders p) (vq : v∈F.jointHolders q) : v∈N:=
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (F.jointSubset ho pref pt vp)).2,
      (Finset.mem_filter.mp (F.jointSubset ho pref qt vq)).2⟩
  have old : u∈N:=both (Finset.mem_erase.mpr ⟨up,Finset.mem_union_left _ uh⟩)
    (Finset.mem_erase.mpr ⟨uq,Finset.mem_union_left _ (show u∈firstHolders R q from eq ▸ uh)⟩)
  apply Finset.disjoint_left.mpr; intro v vp vq
  obtain ⟨s,absent⟩:=Finset.mem_sdiff.mp vp
  have t:=(Finset.mem_sdiff.mp vq).1
  change v∉H at absent
  have a : v≠p:=fun e => absent (e ▸ ph)
  have b : v≠q:=fun e => absent (e ▸ qh)
  have extra : v∈N:=both (Finset.mem_erase.mpr ⟨a,Finset.mem_union_right _ s⟩)
    (Finset.mem_erase.mpr ⟨b,Finset.mem_union_right _ t⟩)
  exact (Nat.not_lt_of_ge small) (Finset.one_lt_card.mpr ⟨u,old,v,extra,fun e => absent (e ▸ uh)⟩)

theorem commonBackupContained (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {p q : V} (pt : p∈tagged f c) (qt : q∈tagged f c) (pq : p≠q)
    (same : R.toPacking.label p=R.toPacking.label q) (three : 3≤(firstHolders R p).card)
    (backup : F.label p=F.label q) : F.secondHolders p⊆firstHolders R p:=by
  have cut:=F.tripleSpillsDisjoint ho pref pt qt pq same three
  have eq : F.spill p=F.spill q:=by unfold spill secondHolders firstHolders; rw [same,backup]
  intro v vm; by_contra outside
  have hit : v∈F.spill p:=Finset.mem_sdiff.mpr ⟨vm,outside⟩
  exact Finset.disjoint_left.mp cut hit (eq ▸ hit)
end Cached8101.Cross.FreeRoute
#print axioms Cached8101.Cross.FreeRoute.commonBackupContained
