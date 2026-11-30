import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TaggedCuts
namespace Cached8101.Cross
open SixCore (core taggedInCore)
open Restricted (omissions localOmission omissionPencil)
open BlockBudget (Allowed)
attribute [local irreducible] core vertices near pureSigns omissions
set_option maxHeartbeats 1200000
/-- A tagged vertex has at most three alternate signed positions. Count only its own
alternate positions and intersect each omission pencil with the subset being tested. -/
theorem ProfileRoute.rowDemand {K f c} (R:ProfileRoute K f c)
    (ho:∀v,Owns K.A K.B v (f v)) {p} (pt:p∈tagged f c)
    {X:Finset V} (sub:X⊆core K.A K.B c):
    let J:=(positions K.A K.B p).erase (f p)
    J.card≤3 ∧ (X.erase p).card≤degree X (R.toPacking.mate p)+∑s∈J,(X∩omissions K c s).card:=by
  classical
  let J:=(positions K.A K.B p).erase (f p)
  have ow:f p∈positions K.A K.B p:=mem_positions.mpr (ho p).1
  have cap:=positions_card K.disjoint K.width p
  have cnt:=Finset.card_erase_add_one ow
  have col:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  let m:=R.toPacking.mate p
  have mc:=mem_sameColor.mp (Finset.mem_filter.mp (R.toPacking.mates p pt)).1
  have cover:X.erase p⊆(X.filter (fun q=>q∈near m))∪J.biUnion (fun s=>X∩omissions K c s):=by
    intro q qm;obtain ⟨ne,xi⟩:=Finset.mem_erase.mp qm
    obtain ⟨s,sp,qo⟩:=localOmission K col (sub xi) ne
    by_cases eq:s=f p
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xi,omissionPencil mc (by rw [eq,←R.same p pt];exact (ho _).1) qo⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s,Finset.mem_erase.mpr ⟨eq,sp⟩,Finset.mem_inter.mpr ⟨xi,qo⟩⟩)
  exact ⟨by change ((positions K.A K.B p).erase (f p)).card≤3;omega,
    (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _))⟩
theorem singlePureThin {K f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {d} (pos:1≤d) (col:∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (single:(pureSigns K f c).card=1) (thin:Allowed K f c 1)
    {s} (mix:s∈mixed K f c) (live:0<ProfileRoute.h K f c s):
    (core K.A K.B c).card≤2*d+2:=by
  classical
  let A:=core K.A K.B c
  obtain ⟨p,pp⟩:=Finset.card_pos.mp live
  obtain ⟨pt,ps⟩:=Finset.mem_inter.mp pp
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨i,ip⟩:=Finset.card_eq_one.mp single
  have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  have inA:p∈A:=taggedInCore ho pref c pt
  have all (q) (qm:q∈A):q∈vertices K.A K.B i:=by
    obtain ⟨j,jp,_,hold⟩:=corePureSign K ho qm
    obtain rfl:=Finset.mem_singleton.mp (ip ▸ jp)
    exact (Finset.mem_inter.mp hold).1
  let J:=(positions K.A K.B p).erase (f p)
  have inJ (j) (free:j∈freeFor K f c) (hold:p∈vertices K.A K.B j):j∈J:=
    Finset.mem_erase.mpr ⟨(memUnused.mp (Finset.mem_sdiff.mp free).1 p).symm,mem_positions.mpr hold⟩
  have im:i∈pureSigns K f c:=by simp [ip]
  have ii:i∈J:=inJ i (pureSubsetFree im) (all p inA)
  have ss:s∈J:=inJ s (Finset.mem_sdiff.mp mix).1 ps
  have ne:s≠i:=fun eq=>(Finset.mem_sdiff.mp mix).2 (eq ▸ im)
  let B:=J.erase i;let E:=B.erase s
  have sb:s∈B:=Finset.mem_erase.mpr ⟨ne,ss⟩
  have dm:=R.rowDemand ho pt (X:=A) (Finset.Subset.refl A)
  have ji:B.card+1=J.card:=Finset.card_erase_add_one ii
  have es:E.card+1=B.card:=Finset.card_erase_add_one sb
  have low:E.card≤1:=by have j:J.card≤3:=dm.1;omega
  let O:=fun j=>(A∩omissions K c j).card
  have cap (j) (jm:j∈E):O j≤d:=by
    have jB: j∈B:=(Finset.mem_erase.mp jm).2
    obtain ⟨ni,mj⟩:=Finset.mem_erase.mp jB
    obtain ⟨nf,atP⟩:=Finset.mem_erase.mp mj
    have dest:=backupSignDestination K ho pref pc (mem_positions.mp atP) nf
    apply (Finset.card_le_card Finset.inter_subset_right).trans
    rcases Finset.mem_union.mp dest with free|extra
    · have mj':j∈mixed K f c:=Finset.mem_sdiff.mpr ⟨free,fun pure=>ni (Finset.mem_singleton.mp (ip ▸ pure))⟩
      have h:0<ProfileRoute.h K f c j:=Finset.card_pos.mpr ⟨p,Finset.mem_inter.mpr ⟨pt,mem_positions.mp atP⟩⟩
      exact ((thin j mj').2 h).trans pos
    · exact ownerOmitPoint K ho c col extra
  have bound:=Finset.sum_le_sum cap
  rw [Finset.sum_const,smul_eq_mul] at bound
  have one:E.card*d≤d:=by simpa only [one_mul] using Nat.mul_le_mul_right d low
  have oi:O i=0:=Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun q qm=>
    Restricted.omissionAbsent (Finset.mem_inter.mp qm).2 (all q (Finset.mem_inter.mp qm).1)))
  have os:O s≤1:=(Finset.card_le_card Finset.inter_subset_right).trans ((thin s mix).2 live)
  have e1:(∑j∈B,O j)+O i=∑j∈J,O j:=Finset.sum_erase_add _ _ ii
  have e2:(∑j∈E,O j)+O s=∑j∈B,O j:=Finset.sum_erase_add _ _ sb
  have v:=dm.2
  change (A.erase p).card≤degree A (R.toPacking.mate p)+∑j∈J,O j at v
  have ac:=Finset.card_erase_add_one inA
  have dc:=col _ (taggedInCore ho pref (!c) (R.toPacking.mates p pt))
  change degree A (R.toPacking.mate p)≤d at dc
  change A.card≤2*d+2
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.ProfileRoute.rowDemand
#print axioms Cached8101.Cross.singlePureThin
