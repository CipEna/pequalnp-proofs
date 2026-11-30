import PEqualNP.Research.L_meta_8101.L_meta_8101_P13TriangleBand
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SpecialSquare
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
open Restricted (omissions omissionAbsent omissionPencil localOmission)
attribute [local irreducible] near core pureSigns vertices omissions
set_option maxHeartbeats 1500000

noncomputable abbrev cleanCore (K:Candidate) (f:V→OperandId 20) (c:Bool):=clearOf (core K.A K.B c) (fringe K f (!c))
noncomputable abbrev cleanTags (K:Candidate) (f:V→OperandId 20) (c:Bool):=clearOf (tagged f c) (fringe K f (!c))
theorem allPureOfOne {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (one:(pureSigns K f c).card=1)
    {q} (qc:q∈core K.A K.B c) :∀s∈pureSigns K f c,q∈vertices K.A K.B s:=by
  obtain ⟨s,sm,_,qs⟩:=corePureSign K ho qc
  intro j jm
  have eq:=Finset.card_le_one.mp one.le s sm j jm
  exact eq ▸ (Finset.mem_inter.mp qs).1

theorem clearChoice {K:Candidate} {f c} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {p q} (pt:p∈tagged f c) (clean:q∈cleanCore K f c) (pureAll:∀s∈pureSigns K f c,q∈vertices K.A K.B s) (ne:q≠p):
    q∈near (R.toPacking.mate p) ∨ ∃s∈activeMix K f c,p∈vertices K.A K.B s ∧ q∈omissions K c s:=by
  have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  obtain ⟨s,sp,om⟩:=localOmission K pc (Finset.mem_sdiff.mp clean).1 ne
  by_cases eq:s=f p
  · exact Or.inl (omissionPencil (mem_sameColor.mp (Finset.mem_filter.mp (R.toPacking.mates p pt)).1)
      (by rw [eq,←R.same p pt];exact (ho _).1) om)
  have dest:=backupSignDestination K ho pref pc (mem_positions.mp sp) eq
  rcases Finset.mem_union.mp dest with free|owner
  · have notPure:s∉pureSigns K f c:=fun h=>omissionAbsent om (pureAll s h)
    have hit:0<ProfileRoute.h K f c s:=Finset.card_pos.mpr ⟨p,Finset.mem_inter.mpr ⟨pt,mem_positions.mp sp⟩⟩
    exact Or.inr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨free,notPure⟩,hit⟩,mem_positions.mp sp,om⟩
  · obtain ⟨y,ym,rfl⟩:=Finset.mem_image.mp owner
    have yc:color y=(!c):=(coreMem.mp (Finset.mem_sdiff.mp ym).1).1
    exact False.elim ((Finset.mem_sdiff.mp clean).2 (Finset.mem_biUnion.mpr ⟨y,ym,omissionPencil yc (ho y).1 om⟩))

/-- A clear vertex which holds every pure sign must be omitted by some
mixed sign carrying a tag whenever the opposite tags outnumber its neighbors plus one. -/
theorem neededMixed {K:Candidate} {f c} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {q} (clean:q∈cleanCore K f c) (pureAll:∀s∈pureSigns K f c,q∈vertices K.A K.B s)
    (large:degree (tagged f (!c)) q+1<(tagged f c).card):
    ∃s∈activeMix K f c,q∈omissions K c s:=by
  classical
  by_contra! no
  let T:=tagged f c
  have sub:(T.erase q).image R.toPacking.mate⊆(tagged f (!c)).filter (fun v=>v∈near q):=by
    intro v vm
    obtain ⟨p,pm,rfl⟩:=Finset.mem_image.mp vm
    obtain ⟨pq,pt⟩:=Finset.mem_erase.mp pm
    have edge: q∈near (R.toPacking.mate p):=by
      rcases clearChoice R ho pref pt clean pureAll pq.symm with h|⟨s,sm,_,oq⟩
      · exact h
      · exact (no s sm oq).elim
    exact Finset.mem_filter.mpr ⟨R.toPacking.mates p pt,near_mem.mpr (near_mem.mp edge).symm⟩
  have le:=Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (fun p pm t tm=>R.toPacking.unique (Finset.mem_erase.mp pm).2 (Finset.mem_erase.mp tm).2)] at le
  change (T.erase q).card≤degree (tagged f (!c)) q at le
  by_cases qt:q∈T
  · have sz:=Finset.card_erase_add_one qt
    change degree (tagged f (!c)) q+1<T.card at large
    omega
  · rw [Finset.erase_eq_of_notMem qt] at le
    change T.card≤_ at le
    exact (Nat.not_lt_of_ge (le.trans (Nat.le_succ _))) large

theorem squareMixedOmissions {K:Candidate} {f c} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (one:(pureSigns K f c).card=1) (big:5≤(paired f).card)
    (aa:(core K.A K.B c).card=10) (bb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    cleanCore K f c⊆(activeMix K f c).biUnion (omissions K c):=by
  intro q qm
  have qc:=(Finset.mem_sdiff.mp qm).1
  have deg:=(Packing.degreeMono (taggedInCore ho pref (!c)) q).trans ((square15Degrees K c aa bb e).2 q qc)
  have huge:degree (tagged f (!c)) q+1<(tagged f c).card:=by rw [taggedCount ho];omega
  exact Finset.mem_biUnion.mpr (neededMixed R ho pref qm (allPureOfOne ho one qc) huge)

theorem forceInactiveAcross {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (m:(mixed K f c).card≤2)
    (large:2<(cleanCore K f c).card) (cover:cleanCore K f c⊆(activeMix K f c).biUnion (omissions K c)):
    (activeMix K f (!c)).card≤1:=by
  classical
  by_contra! many
  have sub:activeMix K f (!c)⊆mixed K f c:=by rw [←mixed_swap K f c];exact Finset.filter_subset _ _
  have eq:=Finset.eq_of_subset_of_card_le sub (by omega)
  have lim (s) (sm:s∈activeMix K f c):(omissions K c s).card≤1:=by
    have ms:=(Finset.mem_filter.mp sm).1
    have other:s∈activeMix K f (!c):=by rw [eq];exact ms
    exact mixedOtherCap K ho pref tight ms (Finset.mem_filter.mp other).2
  have cost:=(Finset.card_le_card cover).trans Finset.card_biUnion_le
  have sm:=Finset.sum_le_sum lim
  rw [Finset.sum_const,smul_eq_mul,Nat.mul_one] at sm
  have sz:=(Finset.card_le_card (Finset.filter_subset (fun i=>0<ProfileRoute.h K f c i) (mixed K f c))).trans m
  change (activeMix K f c).card≤2 at sz
  omega

/-- With just one active mixed sign every clear tag omits it. Hence any
two distinct clear tags force a crossing to each other's actual partner. -/
theorem clearCrown {K:Candidate} {f c} (R:ProfileRoute K f c) (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (one:(pureSigns K f c).card=1) (few:(activeMix K f c).card≤1)
    (cover:cleanCore K f c⊆(activeMix K f c).biUnion (omissions K c)):
    Nonempty (Packing (cleanTags K f c) (tagged f (!c)) ({(0,false)}:Finset (OperandId 20))) := by
  let Q:=cleanTags K f c
  have sub:Q⊆tagged f c:=Finset.sdiff_subset
  have qc:Q⊆cleanCore K f c:=FreeRoute.clearSub (taggedInCore ho pref c)
  refine ⟨⟨fun _=>(0,false),R.toPacking.mate,fun _ _=>Finset.mem_singleton_self _,fun p pm=>R.toPacking.mates p (sub pm),
    fun p pm q qm=>R.toPacking.unique (sub pm) (sub qm),?_⟩⟩
  intro p pm q qm _ qp
  rcases clearChoice R ho pref (sub pm) (qc qm) (allPureOfOne ho one (Finset.mem_sdiff.mp (qc qm)).1) qp with h|⟨s,sm,hit,_⟩
  · exact h
  · obtain ⟨j,jm,miss⟩:=Finset.mem_biUnion.mp (cover (qc pm))
    obtain rfl:=Finset.card_le_one.mp few s sm j jm
    exact (omissionAbsent miss hit).elim
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.clearCrown

