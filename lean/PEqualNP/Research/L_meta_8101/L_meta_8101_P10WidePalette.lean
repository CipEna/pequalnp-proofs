import PEqualNP.Research.L_meta_8101.L_meta_8101_P10WideFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10TripleHolders
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 800000
variable {K : Candidate} {f : V→OperandId 20} {c : Bool}

theorem wideMixedSubset : wideSpares K f c \ unpairedCoreSigns K f c⊆mixed K f (!c) := by
  rw [mixed_swap]
  intro j h; obtain ⟨jw,ex⟩:=Finset.mem_sdiff.mp h
  exact (Finset.mem_union.mp (Finset.mem_filter.mp jw).1).resolve_right ex

theorem wideInactive {U} {D : Packing (tagged f (!c)) (tagged f (!(!c))) U}
    (r : LabelRoute K f (!c) D) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) : Disjoint U (wideSpares K f c) := by
  apply Finset.disjoint_left.mpr
  intro s su sw
  obtain ⟨p,pg⟩:=r.active s su; obtain ⟨pt,ps⟩:=Finset.mem_filter.mp pg
  have hit : p∈tagHeld K f (!c) s:=Finset.mem_inter.mpr ⟨pt,ps ▸ r.member p pt⟩
  rw [wideAvoidsOtherTags K ho pref tight sw] at hit; exact Finset.notMem_empty _ hit

theorem widePalette {U} {D : Packing (tagged f (!c)) (tagged f (!(!c))) U}
    (r : LabelRoute K f (!c) D) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) :
    U.card+(wideSpares K f c).card≤(freeFor K f (!c)).card+
      ((core K.A K.B (!c)).card-(paired f).card) := by
  classical
  let W:=wideSpares K f c; let X:=unpairedCoreSigns K f c
  have cut : Disjoint U (W \ X):=(wideInactive r ho pref tight).mono_right Finset.sdiff_subset
  have sub : W \ X⊆freeFor K f (!c):=wideMixedSubset.trans Finset.sdiff_subset
  have cnt:=Finset.card_le_card (Finset.union_subset r.pool sub)
  rw [Finset.card_union_of_disjoint cut] at cnt
  have loss:=Finset.card_sdiff_add_card_inter W X
  have cap : (W∩X).card≤(unpairedVertices K f c).card:=(Finset.card_le_card Finset.inter_subset_right).trans Finset.card_image_le
  have sz:=unpairedSize K ho pref c; change U.card+W.card≤_; omega

theorem pureCoveredByGroups {d U} {D : Packing (tagged f d) (tagged f (!d)) U}
    (r : LabelRoute K f d D) (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (all : pureSigns K f d⊆U) (three : ∀s∈U,(D.group s).card=3) :
    (tagged f d).card≤3*(pureSigns K f d).card := by
  classical
  let P:=pureSigns K f d
  have cv : tagged f d⊆P.biUnion D.group:=by
    intro b bt
    obtain ⟨s,sp,_,bh⟩:=corePureSign K ho (taggedInCore ho pref d bt)
    have h:=r.tripleHolds (three s (all sp)).ge bt (Finset.mem_inter.mp bh).1
    exact Finset.mem_biUnion.mpr ⟨s,sp,Finset.mem_filter.mpr ⟨bt,h⟩⟩
  have h:=(Finset.card_le_card cv).trans Finset.card_biUnion_le
  have eq:=Finset.sum_congr (s₁:=P) rfl (fun s sm => three s (all sm))
  rw [eq,Finset.sum_const,smul_eq_mul,Nat.mul_comm] at h; exact h

theorem uniqueNineSquareImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool)
    (k : (paired f).card=9) (full : ∀d,core K.A K.B d=tagged f d) (one : (pureSigns K f c).card=1) : False := by
  classical
  obtain ⟨j,js⟩:=Finset.card_eq_one.mp one
  have tc (d) : (tagged f d).card=9:=(taggedCount ho d).trans k
  obtain ⟨R⟩:=uniqueRows K ho pref c one
  have floor:=R.threeWideNine (tc c).ge
  have empty : unpairedCoreSigns K f c=∅:=by unfold unpairedCoreSigns; rw [full,Finset.sdiff_self,Finset.image_empty]
  let W:=wideSpares K f c
  have wm : W⊆mixed K f (!c):=by simpa only [empty,Finset.sdiff_empty] using (wideMixedSubset (K:=K) (f:=f) (c:=c))
  obtain ⟨Vv,E,rr⟩:=fullRoute K ho pref (!c) (full _)
  have dis : Disjoint Vv W:=wideInactive rr ho pref tight
  have incl:=Finset.union_subset rr.pool (wm.trans Finset.sdiff_subset)
  have pf:=freePartition K f (!c); simp only [Bool.not_not,one] at pf
  have unused : (unusedSigns f).card+2=(paired f).card:=sharedUnusedCount ho
  have sf : (freeFor K f (!c)).card=6:=by omega
  have count:=Finset.card_le_card incl; rw [Finset.card_union_of_disjoint dis,sf] at count
  change 3≤W.card at floor
  obtain ⟨size,trip⟩:=E.allTriples (tc (!c)) (by omega)
  have eq:=Finset.eq_of_subset_of_card_le incl (by rw [Finset.card_union_of_disjoint dis,sf]; omega)
  have broad : pureSigns K f (!c)⊆Vv:=by
    intro s sp
    exact (Finset.mem_union.mp (eq.ge (pureSubsetFree sp))).resolve_right (fun sw => (Finset.mem_sdiff.mp (wm sw)).2 sp)
  have cost:=pureCoveredByGroups rr ho pref broad trip
  have parts:=partsCount K ho c; rw [tc] at cost
  have mix : (mixed K f c).card≤3:=by omega
  obtain ⟨U,D,r⟩:=fullRoute K ho pref c (full _)
  obtain ⟨big,bp,out⟩:=largeUnused K ho pref r (d:=5) (fun m _ => maxDegree _ m) (by rw [one,tc]; decide)
  have sub : U⊆mixed K f c:=by
    intro s su; apply Finset.mem_sdiff.mpr; refine ⟨r.pool su,?_⟩
    intro sp; exact out (((Finset.mem_singleton.mp (js ▸ sp)).trans (Finset.mem_singleton.mp (js ▸ bp)).symm) ▸ su)
  obtain ⟨sz,all⟩:=D.allTriples (tc c) ((Finset.card_le_card sub).trans mix)
  have eqU:=Finset.eq_of_subset_of_card_le sub (by omega)
  exact r.spreadTriples ho pref js eqU.symm (tc c) all
end Cached8101.Cross
#print axioms Cached8101.Cross.widePalette
#print axioms Cached8101.Cross.uniqueNineSquareImpossible
