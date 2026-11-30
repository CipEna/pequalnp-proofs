import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ActualScores
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Quad
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 800000
theorem FreeRoute.missingAssignments {K:Candidate} {f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) :
    (∑s∈freeFor K f c,(F.t s-FreeRoute.g K f c s))≤edges (tagged f c) (fringe K f (!c)):=by
  classical
  let D:=freeAssigned F ho pref
  have cap (s) : D.a s≤FreeRoute.g K f c s:=by
    apply Finset.card_le_card
    intro p pm
    obtain ⟨cl,lab⟩:=Finset.mem_filter.mp pm
    change p∈clearOf (tagged f c) (fringe K f (!c)) at cl
    have pt:=(Finset.mem_sdiff.mp cl).1
    change F.label p=s at lab
    apply Finset.mem_sdiff.mpr
    exact ⟨F.inHeld s (Finset.mem_filter.mpr ⟨pt,lab⟩),(Finset.mem_sdiff.mp cl).2⟩
  have sum:=Finset.sum_le_sum (s:=freeFor K f c) (fun s _=>Nat.sub_le_sub_left (cap s) (F.t s))
  have en (s) (_:s∈freeFor K f c) : D.n s-D.a s+D.a s=D.n s:=Nat.sub_add_cancel (D.le s)
  have eq:=Finset.sum_congr rfl en
  rw [Finset.sum_add_distrib,D.counts.2,D.counts.1] at eq
  have cost:=missedCost (tagged f c) (fringe K f (!c))
  change (tagged f c).card≤D.C.card+_ at cost
  change _≤∑s∈freeFor K f c,(D.n s-D.a s) at sum
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.FreeRoute.missingAssignments
