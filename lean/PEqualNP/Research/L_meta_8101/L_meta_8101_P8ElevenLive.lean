import PEqualNP.Research.L_meta_8101.L_meta_8101_P8Exterior
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8ElevenShape
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 700000

/-- An eleven-crossing nine-by-nine shore with internal degree at most
two has at least two unavailable labels on the other shore, even when
it has just one pure label. In the latter case three are unavailable. -/
theorem sparseLiveLabels (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B (!c)).card=9) (b : (core K.A K.B c).card=9)
    (e : edges (core K.A K.B (!c)) (core K.A K.B c)=11)
    (inside : ∀y∈core K.A K.B c,degree (core K.A K.B (!c)) y≤2) :
    (liveLabels K f c).card+4≤(paired f).card ∧
    ((pureSigns K f (!c)).card=1 → (liveLabels K f c).card+5≤(paired f).card) := by
  classical
  let A:=core K.A K.B (!c)
  let B:=core K.A K.B c
  have ap : A⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp' : B⊆sameColor (!(!c)):=by simpa only [Bool.not_not] using bp
  have cap (y) (yc : color y=c) : degree A y≤4 := by
    by_cases ym : y∈B
    · exact (inside y ym).trans (by decide)
    · have yr : y∈sameColor (!(!c)) \ B:=Finset.mem_sdiff.mpr ⟨mem_sameColor.mpr (by simpa only [Bool.not_not] using yc),ym⟩
      have d:=exteriorDegree ap bp' yr
      change A.card=9 at a; change B.card=9 at b; change edges A B=11 at e
      rw [a,b,e] at d
      exact (by decide : ∀u : Fin 6,admissibleDegree 9 12 34 u.val=true → u.val≤4)
        ⟨degree A y,Nat.lt_succ_of_le (maxDegree _ _)⟩ d
  have lo : ∃m∈tagged f c,degree A m≤1 := by
    by_contra! none
    have sum:=Finset.sum_le_sum (s:=tagged f c) (fun m mt => (show 2≤degree A m from none m mt))
    rw [Finset.sum_const,smul_eq_mul,taggedCount ho] at sum
    have cover : edges A (tagged f c)≤edges A B:=edgesMono (Finset.Subset.refl A) (taggedInCore ho pref c)
    change _≤edges A (tagged f c) at sum
    have six:=allAtLeastSix K ho pref
    change edges A B=11 at e; omega
  obtain ⟨m,mt,md⟩:=lo
  obtain ⟨p,pc,pm,_⟩:=tagPartner ho mt
  have pt : p∈tagged f (!c):=Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pm ▸ (Finset.mem_filter.mp mt).2⟩
  have mc:=mem_sameColor.mp (Finset.mem_filter.mp mt).1
  have parts:=freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  have one (h : (pureSigns K f (!c)).card=1) : (liveLabels K f c).card+5≤(paired f).card := by
    obtain ⟨fr⟩:=NineAxes.frameOfPure K ho h
    have diff : 1+degree A m+4+2<A.card:=by change A.card=9 at a; omega
    have z:=twoExteriorSpares K ho pref fr pt mc pm.symm cap inside diff
    omega
  refine ⟨?_,one⟩
  have pos : 0<(pureSigns K f (!c)).card := by
    obtain ⟨s,sm,_⟩:=corePureSign K ho (taggedInCore ho pref (!c) pt)
    exact Finset.card_pos.mpr ⟨s,sm⟩
  by_cases h : (pureSigns K f (!c)).card=1
  · have z:=one h; omega
  · have sub : liveLabels K f c⊆freeFor K f c:=Finset.filter_subset _ _
    have count:=Finset.card_le_card sub
    omega
end Cached8101.Cross
#print axioms Cached8101.Cross.sparseLiveLabels
