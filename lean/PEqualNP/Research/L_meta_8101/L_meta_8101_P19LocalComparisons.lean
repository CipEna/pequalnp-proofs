import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Compatibility
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16LocalOmission
namespace Cached8101.Cross.Reserve19
open SixCore (core coreMem)
open Restricted (omissions localOmission omissionPencil omissionAbsent)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1300000

noncomputable def ownersAt (K:Candidate) (f:V→OperandId 20) (c:Bool) (p:V):Finset V:=
  (fringe K f (!c)).filter fun u=>p∈vertices K.A K.B (f u)

noncomputable def comparable (K:Candidate) (f:V→OperandId 20) (c:Bool) (p:V) (X:Finset V):Finset V:=by
  classical
  exact X.filter fun q=>∀s∈freeFor K f c,p∈vertices K.A K.B s → q∈vertices K.A K.B s

/-- For q with every free sign held by p, an omission needs the mate or an actual
opposite fringe owner held by p. Such an owner cannot also hold q on the same sign. -/
theorem comparison {K f c p X q} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (pt:p∈tagged f c) (sub:X⊆core K.A K.B c)
    (qc:q∈comparable K f c p X) (ne:q≠p):
    q∈near (R.toPacking.mate p) ∨ ∃u∈ownersAt K f c p,q∈near u ∧ q∉vertices K.A K.B (f u):=by
  classical
  obtain ⟨qx,contains⟩:=Finset.mem_filter.mp qc
  have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  obtain ⟨s,sp,om⟩:=localOmission K pc (sub qx) ne
  by_cases primary:s=f p
  · left;apply omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp (R.toPacking.mates p pt)).1) _ om
    rw [primary,←R.same p pt];exact (ho _).1
  rcases Finset.mem_union.mp (backupSignDestination K ho pref pc (mem_positions.mp sp) primary) with free|owned
  · exact (omissionAbsent om (contains s free (mem_positions.mp sp))).elim
  obtain ⟨u,um,rfl⟩:=Finset.mem_image.mp owned
  exact Or.inr ⟨u,Finset.mem_filter.mpr ⟨um,mem_positions.mp sp⟩,
    omissionPencil (coreMem.mp (Finset.mem_sdiff.mp um).1).1 (ho u).1 om,omissionAbsent om⟩

noncomputable def available (K:Candidate) (f:V→OperandId 20) (X:Finset V) (u:V):Finset V:=
  (X∩near u) \ vertices K.A K.B (f u)

noncomputable def forced {K f c} (R:ProfileRoute K f c) (p:V) (X:Finset V):Finset V:=
  ((comparable K f c p X).erase p) \ (ownersAt K f c p).biUnion (available K f X)

theorem forcedNear {K f c} (R:ProfileRoute K f c) (ho:∀p,Owns K.A K.B p (f p))
    (pref:PrefersSingles K.A K.B f) {p X} (pt:p∈tagged f c) (sub:X⊆core K.A K.B c):
    forced R p X⊆near (R.toPacking.mate p):=by
  intro q qm
  obtain ⟨base,out⟩:=Finset.mem_sdiff.mp qm;obtain ⟨ne,comp⟩:=Finset.mem_erase.mp base
  rcases comparison R ho pref pt sub comp ne with adj|⟨u,um,adj,absent⟩
  · exact adj
  · exact (out (Finset.mem_biUnion.mpr ⟨u,um,Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp comp).1,adj⟩,absent⟩⟩)).elim

theorem forcedSum {K f c} (R:ProfileRoute K f c) (ho:∀p,Owns K.A K.B p (f p))
    (pref:PrefersSingles K.A K.B f) {X} (sub:X⊆core K.A K.B c):
    (∑p∈tagged f c,(forced R p X).card)≤edges X (tagged f (!c)):=by
  classical
  have cap (p) (pt:p∈tagged f c):(forced R p X).card≤degree X (R.toPacking.mate p):=by
    apply Finset.card_le_card;intro q qm
    have Xq:q∈X:=(Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp qm).1).2).1
    exact Finset.mem_filter.mpr ⟨Xq,forcedNear R ho pref pt sub qm⟩
  refine (Finset.sum_le_sum cap).trans ?_
  rw [←Finset.sum_image R.toPacking.unique]
  exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr R.toPacking.mates)

theorem forcedPair {K f c} (R:ProfileRoute K f c) (ho:∀p,Owns K.A K.B p (f p))
    (pref:PrefersSingles K.A K.B f) {p q X} (pt:p∈tagged f c) (qt:q∈tagged f c)
    (ne:p≠q) (sub:X⊆core K.A K.B c):
    (forced R p X∩forced R q X).card≤1:=(Finset.card_le_card
      (Finset.inter_subset_inter (forcedNear R ho pref pt sub) (forcedNear R ho pref qt sub))).trans
       (commonSmall _ _ (fun eq=>ne (R.toPacking.unique pt qt eq)))
end Cached8101.Cross.Reserve19
#print axioms Cached8101.Cross.Reserve19.forcedPair
