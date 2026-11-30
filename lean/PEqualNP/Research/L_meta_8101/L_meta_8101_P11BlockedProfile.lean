import PEqualNP.Research.L_meta_8101.L_meta_8101_P11FringeContact
namespace Cached8101.Cross
open SixCore (core)
open ProfileRoute (h v)
open FreeRoute (g b)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 700000
def BlockedProfile (K : Candidate) (f : V→OperandId 20) (c : Bool) : Prop :=
  (∀R : ProfileRoute K f c, ∃F : FreeRoute K f c R,
    (∑s∈freeFor K f c,F.t s)=(paired f).card ∧
    (∀s,(2≤F.t s → g K f c s+b K f c s≤1+(2-(F.t s-g K f c s))) ∧
        (2≤g K f c s+b K f c s → F.t s≤1+(2-b K f c s))) ∧
    (∑s∈freeFor K f c,(F.t s*g K f c s-min (F.t s) (g K f c s)))≤edges (tagged f c) (tagged f (!c)) ∧
    (∑s∈freeFor K f c,F.t s*b K f c s)≤edges (fringe K f c) (tagged f (!c))) ∧
  (3*(freeFor K f c).card≤(paired f).card+1 → 3*(pureSigns K f c).card<(core K.A K.B c).card →
    0<edges (core K.A K.B c) (fringe K f (!c)))
theorem blockedProfile (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p))
    (pref : PrefersSingles K.A K.B f) (c) : BlockedProfile K f c:=by
  refine ⟨?_,fringeContact K ho pref c⟩
  intro R; obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  exact ⟨F,F.count ho,F.cuts ho pref,F.totals ho pref⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.blockedProfile
