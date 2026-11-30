import PEqualNP.Research.L_meta_8101.L_meta_8101_P19CommonHolder
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19LoosePair
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Six18 (dep)
attribute [local irreducible] core vertices near pureSigns actual
set_option maxHeartbeats 1100000

theorem physicalCut {K f c d D U bank bank' D'} (P:Routes K f c) (Q:Routes K f d) (J:Frame U) (side:U=fringe K f c)
    (op:(!c)=d) (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (a:(core K.A K.B c).card=9) (k:(paired f).card=6) (eq:actual K f c=D)
    {E} (L:Linked K bank D P.left P.right E f c) (H:Linked K bank' D' Q.left Q.right (extrasFor Q J) f d):
    profileCut D ⟨P.left,P.right,E⟩ ⟨Q.left,Q.right,extrasFor Q J⟩:=by
  intro v g0 g1
  have cnt:(fringe K f c).card=3:=by rw [Fringe18.fringeCount ho pref,a,k]
  have per (j): ProfileRoute.h K f d (f (J.p j))+dep f d 1≤D.z+1:=by
    have me:=uniqueFringeMax P ho pref (side.subset (J.mem j)) (by rw [cnt];exact v) g0 g1
    rw [op,eq] at me;exact me
  have inb:=L.inward 1;rw [op] at inb
  have bound:=max_le (H.outward 1) inb
  have ub (j):ProfileRoute.h K f d (f (J.p j))+max (own Q.left Q.right (extrasFor Q J) 1) (incoming D P.left P.right 1)≤D.z+1:=
    (Nat.add_le_add_left bound _).trans (per j)
  have x:=ub 0;have y:=ub 1;have z:=ub 2
  change max (ProfileRoute.h K f d (f (J.p 0))) (max (ProfileRoute.h K f d (f (J.p 1))) (ProfileRoute.h K f d (f (J.p 2))))+
    max (own Q.left Q.right (extrasFor Q J) 1) (incoming D P.left P.right 1)≤D.z+1
  omega

def fitsBoth (D:Caps) (l r:Key) (L R:List (Three Site)):Bool:=
  decide (profileCut D l r ∧ profileCut D.flip r l) && potential D l r L R
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.physicalCut
