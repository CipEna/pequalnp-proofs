import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SpillLedger
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24HolderSpill
namespace Cached8101.Cross.BlockBudget.Front21
def holderWeight (t g:Nat):Nat:=g*(t-3)
theorem holderWeight_zero : holderWeight 0 0=0:=rfl
def Atom.weightedHolderCost (a:Atom):Nat:=a.n*(a.n-1)+holderWeight a.t a.g
def HolderFits (m:Params) (L:Ledger):Prop:=
  L.total (fun a=>(a.weightedHolderCost:Int))≤m.D.z
attribute [local irreducible] SixCore.core near vertices pureSigns paired
set_option maxHeartbeats 450000
theorem holderMassT {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (rev:Bool):
    (deck F rev).mass (fun a=>holderWeight a.t a.g)=
      ∑s∈freeFor K f c,holderWeight (F.t s) (FreeRoute.g K f c s):=by
  conv_rhs => rw [freeParts]
  have m (re x y):sideKind re x y≠1:=(kindFacts re x y).2.1
  simp only [Ledger.mass,deck,point,m,ite_false,ite_true,show (0:Fin 5)≠1 by decide,
    holderWeight_zero,Finset.sum_const_zero,Nat.add_zero]
theorem actualHolderFits {K:Candidate} {f:V→OperandId 20} {c:Bool} {e r n:Nat}
    {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (rev:Bool):
    HolderFits (paramsOf K f c rev e r n) (deck F rev):=by
  change (deck F rev).total (fun a=>(a.weightedHolderCost:Int))≤((actual K f c).z:Int)
  let L:=deck F rev
  let primary (a:Atom):=a.n*(a.n-1)
  let spill (a:Atom):=holderWeight a.t a.g
  have mass:L.mass Atom.weightedHolderCost≤(actual K f c).z:=calc
    L.mass Atom.weightedHolderCost=L.mass primary+L.mass spill:=spillMassAdd L primary spill
    _=(∑s∈labelsAll K f c,R.n s*(R.n s-1))+(∑s∈freeFor K f c,holderWeight (F.t s) (FreeRoute.g K f c s)):=
      congrArg₂ Nat.add (spillMassN F rev) (holderMassT F rev)
    _≤_:=weightedTagSpill F ho pref
  exact (castMass L Atom.weightedHolderCost).trans_le (Int.ofNat_le.mpr mass)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualHolderFits
