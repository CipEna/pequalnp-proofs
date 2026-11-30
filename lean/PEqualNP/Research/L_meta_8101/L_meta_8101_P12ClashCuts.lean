import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ActualScores
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000
theorem cutScore (K : Candidate) {f} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (c : Bool) (h) {k p q m D} (shared:(paired f).card=k) (pure:(pureSigns K f c).card=p)
    (other:(pureSigns K f (!c)).card=q) (mix:(mixed K f c).card=m) (allocation:actual K f c=D)
    (bad:Assigned.Clash h (m+p) (m+q) k D.y D.x D.z) : False:=by
  have no:=freeNoClash K ho pref c h D.y D.x
  have p0:=Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=c))
  change (mixed K f c).card+(pureSigns K f c).card=(freeFor K f c).card at p0
  have p1:=Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=!c))
  change (mixed K f (!c)).card+(pureSigns K f (!c)).card=(freeFor K f (!c)).card at p1
  rw [mixed_swap] at p1
  have hz:=congrArg Caps.z allocation; have hx:=congrArg Caps.x allocation; have hy:=congrArg Caps.y allocation
  change edges (tagged f c) (tagged f (!c))=D.z at hz
  change edges (fringe K f c) (tagged f (!c))=D.x at hx
  change edges (tagged f c) (fringe K f (!c))=D.y at hy
  specialize no hy.le ((symmetric _ _).trans hx).le
  rw [←p0,←p1,mix,pure,other,shared,hz] at no
  exact no bad

theorem eightThreeCuts (K : Candidate) {f} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (c : Bool) (shared:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3) :
    actual K f c≠⟨10,2,2,1⟩ ∧ actual K f c≠⟨11,1,1,2⟩:=by
  have parts:=partsCount K ho c
  have m : (mixed K f c).card=0:=by omega
  constructor <;> intro alloc <;>
    exact cutScore K ho pref c 1 shared p q m alloc (by decide +kernel)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.eightThreeCuts
