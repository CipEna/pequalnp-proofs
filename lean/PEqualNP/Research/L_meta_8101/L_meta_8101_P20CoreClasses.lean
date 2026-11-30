import PEqualNP.Research.L_meta_8101.L_meta_8101_P20OwnerBackups
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TaggedCuts
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem taggedInCore)
open Restricted (localOmission omissions omissionAbsent omissionPencil)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1400000

/-- When no held mixed sign can omit u, every same-shore vertex covered by u's pure
profile forces its owned-sign holders onto the pencil of u. -/
theorem classHolder {K f c p u y} (ho:∀a,Owns K.A K.B a (f a))
    (pref:PrefersSingles K.A K.B f) (pc:color p=c) (uc:u∈core K.A K.B c) (ne:u≠p)
    (yc:color y=(!c)) (yh:y∈vertices K.A K.B (f p))
    (covers:∀s∈pureSigns K f c,p∈vertices K.A K.B s → u∈vertices K.A K.B s)
    (noMix:∀s∈mixed K f c,p∈vertices K.A K.B s → u∉omissions K c s)
    (noFringe:∀v∈fringe K f (!c),p∈vertices K.A K.B (f v) → u∉near v):
    u∈near y:=by
  obtain ⟨s,ps,om⟩:=localOmission K pc uc ne
  by_cases own:s=f p
  · exact omissionPencil yc (own.symm ▸ yh) om
  have ph:=mem_positions.mp ps
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ph own) with free|owned
  · by_cases pure:s∈pureSigns K f c
    · exact (omissionAbsent om (covers s pure ph)).elim
    · exact (noMix s (Finset.mem_sdiff.mpr ⟨free,pure⟩) ph om).elim
  · obtain ⟨v,vm,rfl⟩:=Finset.mem_image.mp owned
    exact (noFringe v vm ph (omissionPencil (coreMem.mp (Finset.mem_sdiff.mp vm).1).1 (ho v).1 om)).elim

/-- Every different client in a dominated tag group has a different opposite mate.
The same inequality applies at all core sizes and for all numbers of free signs. -/
theorem classDegree {K f c u} (R:ProfileRoute K f c) (ho:∀a,Owns K.A K.B a (f a))
    (pref:PrefersSingles K.A K.B f) (uc:u∈core K.A K.B c) {J:Finset V} (tags:J⊆tagged f c)
    (covers:∀p∈J,∀s∈pureSigns K f c,p∈vertices K.A K.B s → u∈vertices K.A K.B s)
    (noMix:∀p∈J,∀s∈mixed K f c,p∈vertices K.A K.B s → u∉omissions K c s)
    (noFringe:∀p∈J,∀v∈fringe K f (!c),p∈vertices K.A K.B (f v) → u∉near v):
    (J.erase u).card≤degree (tagged f (!c)) u:=by
  let A:=J.erase u
  have subset:A⊆tagged f c:=(Finset.erase_subset ..).trans tags
  have card:(A.image R.toPacking.mate).card=A.card:=Finset.card_image_of_injOn
    (fun _ a _ b h=>R.toPacking.unique (subset a) (subset b) h)
  rw [←card]
  apply Finset.card_le_card
  intro y ym
  obtain ⟨p,pa,rfl⟩:=Finset.mem_image.mp ym
  have pt:=subset pa
  obtain ⟨diff,pj⟩:=Finset.mem_erase.mp pa
  have mt:=R.toPacking.mates p pt
  have edge:=classHolder ho pref (mem_sameColor.mp (Finset.mem_filter.mp pt).1) uc diff.symm
    (mem_sameColor.mp (Finset.mem_filter.mp mt).1) (R.same p pt ▸ (ho (R.toPacking.mate p)).1)
    (covers p pj) (noMix p pj) (noFringe p pj)
  exact Finset.mem_filter.mpr ⟨mt,near_mem.mpr (near_mem.mp edge).symm⟩

/-- Equality in the pure-sign coverage count makes the covering sign unique. -/
theorem uniquePureAt {K f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (count:(∑s∈pureSigns K f c,ProfileRoute.h K f c s)=(tagged f c).card)
    {p} (pt:p∈tagged f c):
    ∃!s,s∈pureSigns K f c ∧ p∈vertices K.A K.B s:=by
  classical
  let T:=tagged f c;let P:=pureSigns K f c
  let holds (q:V):=P.filter fun s=>q∈vertices K.A K.B s
  have pos (q) (qm:q∈T):1≤(holds q).card:=by
    obtain ⟨s,sm,_,hit⟩:=corePureSign K ho (taggedInCore ho pref c qm)
    exact Finset.card_pos.mpr ⟨s,Finset.mem_filter.mpr ⟨sm,(Finset.mem_inter.mp hit).1⟩⟩
  have total:(∑q∈T,(holds q).card)=∑s∈P,ProfileRoute.h K f c s:=by
    have inter (s):tagHeld K f c s=T.filter (fun x=>x∈vertices K.A K.B s):=by
      ext x;simp [tagHeld,T]
    simp only [holds,ProfileRoute.h,inter,Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [Finset.sum_comm]
  have one:(holds p).card=1:=by
    by_contra! bad
    have lower:=pos p pt
    have strict:=Finset.sum_lt_sum pos ⟨p,pt,show 1<(holds p).card by omega⟩
    simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at strict
    change (∑s∈P,ProfileRoute.h K f c s)=T.card at count;omega
  obtain ⟨s,eq⟩:=Finset.card_eq_one.mp one
  have mem:s∈holds p:=eq ▸ Finset.mem_singleton_self _
  refine ⟨s,Finset.mem_filter.mp mem,?_⟩
  intro j jh
  exact Finset.mem_singleton.mp (eq ▸ (Finset.mem_filter.mpr jh:j∈holds p))
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.classDegree
