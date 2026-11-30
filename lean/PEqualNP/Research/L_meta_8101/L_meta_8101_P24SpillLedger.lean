import PEqualNP.Research.L_meta_8101.L_meta_8101_P24BackupSpill
namespace Cached8101.Cross.BlockBudget.Front21
theorem backupSpill_zero : backupSpill 0 0=0:=rfl
def Atom.tagSpillCost (a:Atom):Nat:=a.n*(a.n-1)+backupSpill a.t a.g
def SpillFits (m:Params) (L:Ledger):Prop:=
  m.k≤7 → L.total (fun a=>(a.tagSpillCost:Int))≤m.D.z
attribute [local irreducible] SixCore.core near vertices pureSigns paired
set_option maxHeartbeats 450000
theorem spillMassAdd (L:Ledger) (a b:Atom→Nat):
    L.mass (fun u=>a u+b u)=L.mass a+L.mass b:=by
  simp only [Ledger.mass,Finset.sum_add_distrib];ac_rfl
theorem spillMassN {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (rev:Bool):
    (deck F rev).mass (fun a=>a.n*(a.n-1))=∑s∈labelsAll K f c,R.n s*(R.n s-1):=by
  conv_rhs => rw [orderedParts]
  rfl
theorem spillMassT {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) (rev:Bool):
    (deck F rev).mass (fun a=>backupSpill a.t a.g)=
      ∑s∈freeFor K f c,backupSpill (F.t s) (FreeRoute.g K f c s):=by
  conv_rhs => rw [freeParts]
  have m (re x y):sideKind re x y≠1:=(kindFacts re x y).2.1
  simp only [Ledger.mass,deck,point,m,ite_false,ite_true,show (0:Fin 5)≠1 by decide,
    backupSpill_zero,Finset.sum_const_zero,Nat.add_zero]
theorem actualSpillFits {K:Candidate} {f:V→OperandId 20} {c:Bool} {e r n:Nat}
    {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f) (rev:Bool):
    SpillFits (paramsOf K f c rev e r n) (deck F rev):=by
  change (paired f).card≤7 → (deck F rev).total (fun a=>(a.tagSpillCost:Int))≤((actual K f c).z:Int)
  intro hk
  let L:=deck F rev
  let primary (a:Atom):=a.n*(a.n-1)
  let spill (a:Atom):=backupSpill a.t a.g
  have mass:L.mass Atom.tagSpillCost≤(actual K f c).z:=calc
    L.mass Atom.tagSpillCost=L.mass primary+L.mass spill:=spillMassAdd L primary spill
    _=(∑s∈labelsAll K f c,R.n s*(R.n s-1))+(∑s∈freeFor K f c,backupSpill (F.t s) (FreeRoute.g K f c s)):=
      congrArg₂ Nat.add (spillMassN F rev) (spillMassT F rev)
    _≤_:=tagSpillBudget F ho pref hk
  exact (castMass L Atom.tagSpillCost).trans_le (Int.ofNat_le.mpr mass)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualSpillFits
