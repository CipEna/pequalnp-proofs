import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Canonical
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19PanelPool
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Fast
namespace Cached8101.Cross.BlockBudget.Owner19
set_option maxHeartbeats 1500000

def restrictTo (D:Caps) (ks:List Key) (r s:Item) (E:Extras):Bool:=
  !decide (ordered r s E ∧ light D.z (signature D r s E)) || decide (⟨r,s,E⟩∈ks)
theorem listed {D ks r s E} (h:restrictTo D ks r s E=true) (o:ordered r s E)
    (l:light D.z (signature D r s E)):(⟨r,s,E⟩:Key)∈ks:=by
  simpa only [restrictTo,decide_eq_true (And.intro o l),Bool.not_true,Bool.false_or,decide_eq_true_eq] using h
def thin (W:Three Site):Prop:=W.a.w≤1 ∧ W.b.w≤1 ∧ W.c.w≤1
instance (W):Decidable (thin W):=by unfold thin;infer_instance
def agreesWith (D:Caps) (k t:Key) (W:Three Site):Bool:=
  decide (localBounds W k.r k.s (weights t.E) ∧ prices W (weights t.E) D t.r t.s)
def possible (D:Caps) (l r:Key) (L R:List (Three Site)):Bool:=
  decide (compatible D.z (sigOf D l) (sigOf D.flip r)) &&
  (L.any fun W=>agreesWith D.flip l r W && decide (thin W → penOK D.flip r)) &&
  (R.any fun W=>agreesWith D r l W && decide (thin W → penOK D l)) &&
  ((L.any fun W=>agreesWith D.flip l r W && decide (thin W ∧ penOK D.flip r)) ||
   (R.any fun W=>agreesWith D r l W && decide (thin W ∧ penOK D l)))
theorem pairedPossible {D l r L R X Y} (xm:X∈L) (ym:Y∈R) (left:agreesWith D.flip l r X=true)
    (right:agreesWith D r l Y=true) (ok:compatible D.z (sigOf D l) (sigOf D.flip r))
    (lpen:thin X → penOK D.flip r) (rpen:thin Y → penOK D l) (cut:thin X ∨ thin Y):
    possible D l r L R=true:=by
  simp only [possible,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  refine ⟨⟨⟨ok,⟨X,xm,left,lpen⟩⟩,⟨Y,ym,right,rpen⟩⟩,?_⟩
  rcases cut with h|h;exact Or.inl ⟨X,xm,left,h,lpen h⟩;exact Or.inr ⟨Y,ym,right,h,rpen h⟩
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.pairedPossible
