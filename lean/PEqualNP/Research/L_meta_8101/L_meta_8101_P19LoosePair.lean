import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Inspector
namespace Cached8101.Cross.BlockBudget.Owner19
def potential (D:Caps) (l r:Key) (L R:List (Three Site)):Bool:=
  decide (compatible D.z (sigOf D l) (sigOf D.flip r)) &&
  (L.any fun W=>agreesWith D.flip l r W && decide (thin W → penOK D.flip r)) &&
  (R.any fun W=>agreesWith D r l W && decide (thin W → penOK D l))
theorem potentialOf {D l r L R X Y} (xm:X∈L) (ym:Y∈R) (left:agreesWith D.flip l r X=true)
    (right:agreesWith D r l Y=true) (ok:compatible D.z (sigOf D l) (sigOf D.flip r))
    (lpen:thin X → penOK D.flip r) (rpen:thin Y → penOK D l):
    potential D l r L R=true:=by
  simp only [potential,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
  exact ⟨⟨ok,⟨X,xm,left,lpen⟩⟩,⟨Y,ym,right,rpen⟩⟩
end Cached8101.Cross.BlockBudget.Owner19
