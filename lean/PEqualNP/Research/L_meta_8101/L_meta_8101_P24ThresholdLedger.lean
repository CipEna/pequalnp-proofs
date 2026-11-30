import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SpillLedger
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24ThresholdHolder
namespace Cached8101.Cross.BlockBudget.Front21
def holderAt (d t g:Nat):Nat:=g*(t-d)
theorem holderAt_zero (d:Nat) : holderAt d 0 0=0:=by simp [holderAt]
def Atom.holderCostAt (d:Nat) (a:Atom):Nat:=a.n*min (a.n-1) (d-1)+holderAt d a.t a.g
def ThresholdFits (d:Nat) (m:Params) (L:Ledger):Prop:=
  L.total (fun a=>(Atom.holderCostAt d a:Int))≤m.D.z
attribute [local irreducible] SixCore.core near vertices pureSigns paired
set_option maxHeartbeats 450000
theorem thresholdMassN {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (rev:Bool) (d:Nat):
    (deck F rev).mass (fun a=>a.n*min (a.n-1) (d-1))=∑s∈labelsAll K f c,R.n s*min (R.n s-1) (d-1):=by
  conv_rhs => rw [orderedParts]
  rfl
theorem thresholdMassT {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (rev:Bool) (d:Nat):
    (deck F rev).mass (fun a=>holderAt d a.t a.g)=
      ∑s∈freeFor K f c,holderAt d (F.t s) (FreeRoute.g K f c s):=by
  conv_rhs => rw [freeParts]
  have m (re x y):sideKind re x y≠1:=(kindFacts re x y).2.1
  simp only [Ledger.mass,deck,point,m,ite_false,ite_true,show (0:Fin 5)≠1 by decide,
    holderAt_zero,Finset.sum_const_zero,Nat.add_zero]
theorem actualThresholdFits {K:Candidate} {f:V→OperandId 20} {c:Bool} {e r n:Nat}
    {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (rev:Bool) (d:Nat) (hd:0<d):
    ThresholdFits d (paramsOf K f c rev e r n) (deck F rev):=by
  change (deck F rev).total (fun a=>(Atom.holderCostAt d a:Int))≤((actual K f c).z:Int)
  let L:=deck F rev
  let primary (a:Atom):=a.n*min (a.n-1) (d-1)
  let spill (a:Atom):=holderAt d a.t a.g
  have mass:L.mass (Atom.holderCostAt d)≤(actual K f c).z:=calc
    L.mass (Atom.holderCostAt d)=L.mass primary+L.mass spill:=spillMassAdd L primary spill
    _=(∑s∈labelsAll K f c,R.n s*min (R.n s-1) (d-1))+(∑s∈freeFor K f c,holderAt d (F.t s) (FreeRoute.g K f c s)):=
      congrArg₂ Nat.add (thresholdMassN F rev d) (thresholdMassT F rev d)
    _≤_:=thresholdTagSpill F d hd ho pref
  exact (castMass L (Atom.holderCostAt d)).trans_le (Int.ofNat_le.mpr mass)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualThresholdFits
