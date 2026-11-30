import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Pair
namespace Cached8101.Cross.BlockBudget.Owners20.Single
open ProfileRoute (h v)
attribute [local irreducible] vertices near pureSigns
set_option maxHeartbeats 1500000
structure Signature where
  tags:Nat
  fringeCount:Nat
  sameClass:Nat
  baseline:Nat
  extraTags:Nat
  extraFringe:Nat
deriving DecidableEq,Repr
def compatible (k:Nat) (D:Caps) (L R:Signature):Prop:=
 (L.fringeCount=1 → L.extraFringe=0 → 2≤L.sameClass → R.extraTags≤1) ∧
 (L.fringeCount=1 → L.extraFringe=0 → L.tags=k → 0<L.sameClass →
  L.baseline+R.extraTags≤D.z+L.extraTags*D.y)
instance (k D L R):Decidable (compatible k D L R):=by unfold compatible;infer_instance

end Cached8101.Cross.BlockBudget.Owners20.Single
