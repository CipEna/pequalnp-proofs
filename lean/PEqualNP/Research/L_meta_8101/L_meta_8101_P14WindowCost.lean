import PEqualNP.Research.L_meta_8101.L_meta_8101_P14TagPre
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Join
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross.Hall
open SixCore (core taggedInCore)
open BlockBudget
attribute [local irreducible] core near vertices pureSigns tagged pre fringe edges cross
set_option maxHeartbeats 100000
theorem taggedCost (K:Candidate) (f:V→OperandId 20) (c:Bool):
    edges (tagged f c) (tagged f (!c))=(actual K f c).z:=rfl

theorem windowCost {K:Candidate} {f c E} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (Vw:View (core K.A K.B c) (core K.A K.B (!c)) E):
    cross E (Finset.univ\pre Vw.p (fringe K f c)) (Finset.univ\pre Vw.l (fringe K f (!c)))=(actual K f c).z:=calc
  _ = cross E (pre Vw.p (tagged f c)) (pre Vw.l (tagged f (!c))) :=
    congrArg₂ (cross E) (preTagged (K:=K) (f:=f) (d:=c) Vw.points) (preTagged (K:=K) (f:=f) (d:=!c) Vw.lines)
  _ = edges (tagged f c) (tagged f (!c)) := crossView Vw (P:=tagged f c) (Q:=tagged f (!c))
    (taggedInCore ho pref c) (taggedInCore ho pref (!c))
  _ = _ := taggedCost K f c
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.windowCost

