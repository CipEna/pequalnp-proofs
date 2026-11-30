import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ClearEnergy
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near vertices core pureSigns
set_option maxHeartbeats 700000
/-- With no crossings to the opposite fringe, three-spaced saturation of
the spare sign palette forces at most three core vertices per pure sign. -/
theorem fringeContact (K : Candidate) {f : V→OperandId 20}
    (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f) (c)
    (sat : 3*(freeFor K f c).card≤(paired f).card+1)
    (large : 3*(pureSigns K f c).card<(core K.A K.B c).card) :
    0<edges (core K.A K.B c) (fringe K f (!c)) := by
  classical
  by_contra no
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let P:=pureSigns K f c; let J:=freeFor K f c
  let A:=core K.A K.B c; let T:=tagged f c; let U:=fringe K f c; let Y:=fringe K f (!c)
  have split : edges U Y+edges T Y=edges A Y:=splitShore (taggedInCore ho pref c) _
  have nil : edges A Y=0:=Nat.eq_zero_of_not_pos no
  have y : edges T Y=0:=by omega
  have w : edges U Y=0:=by omega
  have bound (s) : F.t s≤3:=by
    have h:=FreeRoute.clearBounds K f c s
    have tg:=Finset.card_le_card (F.inHeld s)
    change F.t s≤ProfileRoute.h K f c s at tg
    have cg:=h.2.2.1
    change ProfileRoute.h K f c s≤FreeRoute.g K f c s+edges T Y at cg
    by_cases two : 2≤F.t s
    · have a:=(F.cuts ho pref s).1 two; omega
    · omega
  have full (s) (sj : s∈J) : 2≤F.t s:=by
    have other:=Finset.sum_le_sum (s:=J.erase s) (fun i _ => bound i)
    rw [Finset.sum_const,smul_eq_mul] at other
    have total:=Finset.sum_erase_add J F.t sj
    have cnt:=F.count ho
    have pre:=Finset.card_erase_add_one sj
    change ∑s∈J,F.t s=(paired f).card at cnt
    change 3*J.card≤(paired f).card+1 at sat
    omega
  have each (s) (sp : s∈P) : FreeRoute.g K f c s+FreeRoute.b K f c s≤3:=by
    have z:=(F.cuts ho pref s).1 (full s (pureSubsetFree sp)); omega
  have cap:=Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at cap
  obtain ⟨ta,ub⟩:=FreeRoute.pureCover K ho pref c
  change (paired f).card≤(∑s∈P,FreeRoute.g K f c s)+edges T Y at ta
  change U.card≤(∑s∈P,FreeRoute.b K f c s)+edges U Y at ub
  have sz : U.card+(paired f).card=A.card:=by
    rw [←taggedCount ho c]; exact Finset.card_sdiff_add_card_eq_card (taggedInCore ho pref c)
  change 3*P.card<A.card at large
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.fringeContact
