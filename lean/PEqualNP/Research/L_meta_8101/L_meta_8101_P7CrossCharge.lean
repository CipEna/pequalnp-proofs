import PEqualNP.Research.L_meta_8101.L_meta_8101_P7TwoLow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7GlobalMarker
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 650000
/-- When selected degrees are at most two, charge each double line once.
A tagged double can supply a high-degree mate. An untagged double adds
one extra lost vertex to the ordinary one-per-unpaired-line allowance. -/
theorem chargeDoubles (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (max : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤2) :
    2*(paired f).card≤(core K.A K.B (!c)).card+(lowTags K f c).card+
      mixCost K f c+frequency (core K.A K.B c) (core K.A K.B (!c)) 2 := by
  classical
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let H:=tagged f (!c)
  let U:=B \ H
  let D:=B.filter (fun y => degree A y=2)
  let W:=cleanTags K f c \ lowTags K f c
  have hB : H⊆B := taggedInCore ho pref (!c)
  have ht : H.card=(paired f).card := taggedCount ho (!c)
  have upart : U.card+H.card=B.card := Finset.card_sdiff_add_card_eq_card hB
  have spare := survivingTags K ho c
  change (paired f).card≤(cleanTags K f c).card+mixCost K f c+edges A U at spare
  have bound (y) (yu : y∈U) : degree A y≤1+(if degree A y=2 then 1 else 0) := by
    have h := max y (Finset.mem_sdiff.mp yu).1
    change degree A y≤2 at h
    split <;> omega
  have costs := Finset.sum_le_sum (s:=U) bound
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one,←Finset.card_filter] at costs
  have dset : U.filter (fun y => degree A y=2)=D \ H := by
    ext y
    simp only [D,U,Finset.mem_filter,Finset.mem_sdiff]
    exact ⟨fun ⟨⟨yb,yh⟩,yd⟩ => ⟨⟨yb,yd⟩,yh⟩,fun ⟨⟨yb,yd⟩,yh⟩ => ⟨⟨yb,yh⟩,yd⟩⟩
  rw [dset] at costs
  change edges A U≤U.card+(D \ H).card at costs
  have parts := Finset.card_sdiff_add_card_inter D H
  have lowSub : lowTags K f c⊆cleanTags K f c := Finset.filter_subset _ _
  have wpart : W.card+(lowTags K f c).card=(cleanTags K f c).card := Finset.card_sdiff_add_card_eq_card lowSub
  have mate (p : ↥W) : ∃m∈H,f m=f p := by
    have pt := (cleanTaggedMembers ho pref (show p.val∈cleanTags K f c from (Finset.mem_sdiff.mp p.property).1)).1
    obtain ⟨m,mc,mp,_⟩ := tagPartner ho pt
    exact ⟨m,Finset.mem_filter.mpr ⟨mem_sameColor.mpr mc,mp ▸ (Finset.mem_filter.mp pt).2⟩,mp⟩
  choose m mt ms using mate
  let img (p : ↥W) : ↥(D ∩ H) := ⟨m p,Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hB (mt p),by
    have top := max (m p) (hB (mt p))
    change degree A (m p)≤2 at top
    by_contra neq
    have low : degree A (m p)≤1 := by omega
    have mc := (coreMem.mp (hB (mt p))).1
    exact (Finset.mem_sdiff.mp p.property).2 (show p.val∈lowTags K f c from Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp p.property).1,m p,mc,ms p,low⟩)⟩,mt p⟩⟩
  have inj : Function.Injective img := by
    intro x y h
    have same : m x=m y := congrArg Subtype.val h
    have col (v : ↥W) : color v.val=c := (coreMem.mp (cleanMembers (cleanTaggedMembers ho pref (Finset.mem_sdiff.mp v.property).1).2).1).1
    exact Subtype.ext (sameOwnerInjective ho ((col x).trans (col y).symm) ((ms x).symm.trans ((congrArg f same).trans (ms y))))
  have lim := Fintype.card_le_of_injective img inj
  simp only [Fintype.card_coe] at lim
  change 2*(paired f).card≤B.card+(lowTags K f c).card+mixCost K f c+D.card
  omega

/-- At ten crossings of nine-by-nine cores with eight tags and no mixed
labels, both shores have exactly three pure labels. -/
theorem eightTagsBalanced (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (eq : edges (core K.A K.B c) (core K.A K.B (!c))=10)
    (k : (paired f).card=8) (none : mixed K f c=∅) :
    (pureSigns K f c).card=3 ∧ (pureSigns K f (!c)).card=3 := by
  have side {d} (a : (core K.A K.B d).card=9) (b : (core K.A K.B (!d)).card=9)
      (eq : edges (core K.A K.B d) (core K.A K.B (!d))=10) (none : mixed K f d=∅) :
      3≤(pureSigns K f d).card := by
    have ap : core K.A K.B d⊆sameColor d := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
    have bp : core K.A K.B (!d)⊆sameColor (!d) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
    have cap (y) (ym : y∈core K.A K.B (!d)) : degree (core K.A K.B d) y≤2 := by
      have test : ∀t : Fin 6,admissibleDegree 9 9 10 t.val=true → t.val≤2 := by decide
      exact test ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ (by simpa only [a,b,eq] using selectedDegree ap bp ym)
    have hist := nineTenHistogram ap bp a b eq
    have ds : frequency (core K.A K.B d) (core K.A K.B (!d)) 2≤2 := by
      rcases hist with h|h
      · exact h.2.2.1.le.trans (by decide)
      · exact h.2.2.1.le
    by_contra! small
    have lim := chargeDoubles K ho pref cap
    have low := lowMateTwoCap K ho pref (show (pureSigns K f d).card≤2 by omega)
    have zero : mixCost K f d=0 := by simp only [mixCost,none,Finset.sum_empty]
    omega
  have l := side a b eq none
  have r := side b (by simpa only [Bool.not_not] using a) (by simpa only [Bool.not_not] using (symmetric _ _).trans eq) ((mixed_swap K f c).trans none)
  have parts := Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+(pureSigns K f c).card=(freeFor K f c).card at parts
  rw [none,Finset.card_empty] at parts
  have split := freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.chargeDoubles
#print axioms Cached8101.Cross.eightTagsBalanced

