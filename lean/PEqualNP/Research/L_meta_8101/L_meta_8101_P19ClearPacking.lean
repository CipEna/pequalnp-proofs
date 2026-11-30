import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FringeCapacity
namespace Cached8101.Cross.Reserve19
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000

/-- Assign tagged members to their actual backup groups and count any fringe members
holding the same sign. Every member occurs under at least one eligible sign. -/
noncomputable def bucket {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (W:Finset V) (s:OperandId 20):=W∩(F.group s∪fringeHeld K f c s)

theorem bucketsCover {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) {W:Finset V} (sub:W⊆core K.A K.B c):
    W⊆(freeFor K f c).biUnion (bucket F W):=by
  intro q qw
  by_cases qt:q∈tagged f c
  · exact Finset.mem_biUnion.mpr ⟨F.label q,F.labels q qt,Finset.mem_inter.mpr
      ⟨qw,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨qt,rfl⟩)⟩⟩
  · obtain ⟨s,sm,_,held⟩:=corePureSign K ho (sub qw)
    exact Finset.mem_biUnion.mpr ⟨s,pureSubsetFree sm,Finset.mem_inter.mpr ⟨qw,
      Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨sub qw,qt⟩,(Finset.mem_inter.mp held).1⟩)⟩⟩

/-- Removing a client from its bucket leaves clear holders on that client's actual mate. -/
theorem deleteClient {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    {W:Finset V} (clear:W⊆clearOf (core K.A K.B c) (fringe K f (!c))) {s p}
    (pg:p∈F.group s):(bucket F W s).erase p⊆W∩near (R.toPacking.mate p):=by
  intro q qm
  obtain ⟨ne,belongs⟩:=Finset.mem_erase.mp qm
  obtain ⟨qw,where'⟩:=Finset.mem_inter.mp belongs
  have hold:q∈vertices K.A K.B s:=by
    rcases Finset.mem_union.mp where' with tag|fr
    · obtain ⟨qt,eq⟩:=Finset.mem_filter.mp tag;rw [←eq];exact F.holds q qt
    · exact (Finset.mem_inter.mp fr).2
  obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pg
  exact Finset.mem_inter.mpr ⟨qw,F.clear p pt q (clear qw) (by change q∈vertices K.A K.B (F.label p);rwa [eq]) ne⟩

theorem bucketBound {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    {W:Finset V} (clear:W⊆clearOf (core K.A K.B c) (fringe K f (!c)))
    (sparse:∀m∈tagged f (!c),(W∩near m).card≤1)
    (fr:(W\tagged f c).card≤2) (s):
    (bucket F W s).card≤2 ∧ (3≤F.t s → (bucket F W s).card≤1):=by
  classical
  let U:=bucket F W s
  have cut (p) (pg:p∈F.group s):(U.erase p).card≤1:=
    (Finset.card_le_card (deleteClient F clear pg)).trans (sparse _ (R.toPacking.mates p (Finset.mem_filter.mp pg).1))
  have bound:U.card≤2:=by
    by_cases live:(F.group s).Nonempty
    · obtain ⟨p,pg⟩:=live
      have cap:=cut p pg
      by_cases pm:p∈U
      · have eq:=Finset.card_erase_add_one pm;omega
      · rw [Finset.erase_eq_of_notMem pm] at cap;omega
    · apply (Finset.card_le_card (show U⊆W\tagged f c from ?_)).trans fr
      intro q qm;obtain ⟨qw,alt⟩:=Finset.mem_inter.mp qm
      rcases Finset.mem_union.mp alt with g|h
      · exact (live ⟨q,g⟩).elim
      · exact Finset.mem_sdiff.mpr ⟨qw,(Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).2⟩
  refine ⟨bound,?_⟩
  intro large
  have outside:¬F.group s⊆U:=by intro inc;change 3≤(F.group s).card at large;have :=Finset.card_le_card inc;omega
  obtain ⟨p,pg,out⟩:=Finset.not_subset.mp outside
  have pay:=cut p pg;simpa only [Finset.erase_eq_of_notMem out] using pay

/-- If each opposite tagged vertex meets at most one member of a clear set, a sign
serving three or more tagged clients loses a slot in the two-per-sign bound. -/
theorem clearPacking {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {W:Finset V} (clear:W⊆clearOf (core K.A K.B c) (fringe K f (!c)))
    (sparse:∀m∈tagged f (!c),(W∩near m).card≤1)
    (fr:(W\tagged f c).card≤2) (clients:2*(freeFor K f c).card<(paired f).card):
    W.card<2*(freeFor K f c).card:=by
  classical
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let J:=freeFor K f c
  have mass:=F.count ho
  obtain ⟨s,sm,large⟩:∃s∈J,3≤F.t s:=by
    by_contra! weak
    have cap:=Finset.sum_le_sum (s:=J) (g:=fun _=>2) (fun s sm=>Nat.le_of_lt_succ (weak s sm))
    rw [Finset.sum_const,smul_eq_mul] at cap
    change ∑s∈J,F.t s=(paired f).card at mass;change 2*J.card<(paired f).card at clients;omega
  have sub:W⊆core K.A K.B c:=clear.trans Finset.sdiff_subset
  have cov:W.card≤∑s∈J,(bucket F W s).card:=(Finset.card_le_card (bucketsCover F ho sub)).trans Finset.card_biUnion_le
  have small:=bucketBound F clear sparse fr
  have strict:(∑t∈J,(bucket F W t).card)<∑_∈J,2:=
    Finset.sum_lt_sum (fun t _=>(small t).1) ⟨s,sm,Nat.lt_succ_of_le ((small s).2 large)⟩
  rw [Finset.sum_const,smul_eq_mul] at strict
  change W.card<2*J.card;omega
end Cached8101.Cross.Reserve19
#print axioms Cached8101.Cross.Reserve19.clearPacking
