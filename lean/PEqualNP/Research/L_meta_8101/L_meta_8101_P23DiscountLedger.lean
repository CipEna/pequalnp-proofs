import PEqualNP.Research.L_meta_8101.L_meta_8101_P23TaggedDiscount
namespace Cached8101.Cross.BlockBudget.Front21
def Atom.fringeDebit (d:Nat) (a:Atom):Nat:=if a.role=1 then Owner23.fee d a.mt a.mf else 0
def Atom.fringeRefund (d:Nat) (a:Atom):Nat:=if a.role=0 then a.b*(d-max a.n a.t) else 0
def Atom.tagDebit (d:Nat) (a:Atom):Nat:=Owner23.backFee d a.t a.g a.b
def Atom.tagRefund (d:Nat) (a:Atom):Nat:=if a.role=0 then a.g*(d-(max a.n a.t-1)) else 0
structure DiscountFits (m:Params) (L R:Ledger):Prop where
  fringe:∀d,L.total (fun a=>(a.fringeDebit d:Int))≤(m.D.y+d*m.D.w:Nat)+R.total (fun a=>(a.fringeRefund d:Int))
  tag:∀d,L.total (fun a=>(a.tagDebit d:Int))≤(m.D.z+d*m.D.x:Nat)+R.total (fun a=>(a.tagRefund d:Int))
theorem actualDiscountFits {K f c e r n} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    {S:ProfileRoute K f (!c)} (H:FreeRoute K f (!c) S) (ho:∀x,Owns K.A K.B x (f x)) (pref:PrefersSingles K.A K.B f)
    (rev rev':Bool): DiscountFits (paramsOf K f c rev e r n) (deck F rev) (deck H rev'):=by
  classical
  have nz (re x y):sideKind re x y≠0:=(kindFacts re x y).1
  have no (re x y):sideKind re x y≠1:=(kindFacts re x y).2.1
  constructor
  · intro d;rw [castMass,castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
    simpa [Ledger.mass,deck,point,paramsOf,Atom.fringeDebit,Atom.fringeRefund,nz,no,show (0:Fin 5)≠1 by decide,
      show (1:Fin 5)≠0 by decide] using Owner23.ownerFringe S H ho d
  · intro d;rw [castMass,castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
    have bound:=Owner23.taggedPrice F S H ho pref d
    rw [freeParts] at bound
    have z:Owner23.backFee d 0 0 0=0:=by simp [Owner23.backFee]
    simpa [Ledger.mass,deck,point,paramsOf,Atom.tagDebit,Atom.tagRefund,nz,no,z,show (0:Fin 5)≠1 by decide,
      show (1:Fin 5)≠0 by decide] using bound
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.actualDiscountFits
