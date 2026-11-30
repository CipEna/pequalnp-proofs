import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SmallCert
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SqCert17 (Pr Ba pr ba balanced)
set_option maxHeartbeats 8000000
set_option maxRecDepth 60000
structure Key where
  a:Nat
  v:Nat
  b:Nat
  w:Nat
  m:Nat
  mv:Nat
  floor:Nat
deriving DecidableEq,Repr
structure State where
  zero:Bool
  otherZero:Bool
  floor:Nat
  cap:Nat
deriving DecidableEq,Repr
def Match (x y:State):Prop:=x.zero=y.otherZero ∧ x.otherZero=y.zero ∧ x.floor≤y.cap ∧ y.floor≤x.cap
instance (x y):Decidable (Match x y):=by unfold Match;infer_instance
def expCost : Nat→Nat→Nat
| 0,h=>[0,0,0,0,0,0,0,0].getD h 100
| 1,h=>[100,0,0,0,0,0,0,0].getD h 100
| 2,h=>[100,0,1,2,2,2,2,2].getD h 100
| 3,h=>[100,100,2,4,5,6,6,6].getD h 100
| 4,h=>[100,100,4,6,9,10,11,100].getD h 100
| 5,h=>[100,100,100,8,100,100,100,100].getD h 100
| 6,h=>[100,100,100,12,100,100,100,100].getD h 100
| 7,h=>[100,100,100,100,100,100,100,100].getD h 100
| _,_=>100
theorem extraBound {a b h j:Nat} (ac:a≤3) (bc:b≤3) (hl:h≤7) (jl:j≤7)
    (ah:a≤h) (bj:b≤j) (a1:0<a → h≤6) (b1:0<b → j≤6) (a2:2≤a → h≤3) (b2:2≤b → j≤3):
    expCost (a+b) (max h j)≤en a h+en b j:=
  (by decide +kernel : ∀a b:Fin 4,∀h j:Fin 8,a.val≤h.val → b.val≤j.val →
    (0<a.val → h.val≤6) → (0<b.val → j.val≤6) → (2≤a.val → h.val≤3) → (2≤b.val → j.val≤3) →
    expCost (a.val+b.val) (max h.val j.val)≤en a.val h.val+en b.val j.val)
    ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ ⟨_,by omega⟩ ah bj a1 b1 a2 b2

def pre (D:Caps) (r s m:Pr):Prop:=r.n+s.n+m.n≤7 ∧ 7≤r.h+s.h ∧ 2≤r.v+s.v ∧
  r.n*r.v+s.n*s.v≤D.x ∧ 0<m.h ∧ en r.n r.h+en s.n s.h+en m.n m.h≤D.z
instance (D r s m):Decidable (pre D r s m):=by unfold pre;infer_instance
def accepts (D:Caps) (r s m:Pr) (vm H:Nat):Prop:=
  en r.n r.h+en s.n s.h+en m.n m.h+expCost (7-(r.n+s.n+m.n)) H≤D.z ∧
  r.n*r.v+s.n*s.v+m.n*vm≤D.x ∧
  56≤D.z+D.x+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+m.h*min 1 (9-m.h-vm)+H*(D.y+D.w) ∧
  42≤D.z+r.h*(7-r.h)+s.h*(7-s.h)+m.h*min 1 (7-m.h)+H*D.y ∧
  14≤D.x+r.h*(2-r.v)+s.h*(2-s.v)+m.h*min 1 (2-vm)+H*D.w
instance (D r s m v H):Decidable (accepts D r s m v H):=by unfold accepts;infer_instance
def shape (q:Key) (r s m:Pr) (vm H:Nat):Prop:=
  q.a=r.h ∧ q.v=r.v ∧ q.b=s.h ∧ q.w=s.v ∧ q.m=m.h ∧ q.mv=vm ∧ q.floor≤H
instance (q r s m v H):Decidable (shape q r s m v H):=by unfold shape;infer_instance
def primaryTest (D:Caps) (P M:List Pr) (ks:List Key):Prop:=
 ∀r∈P,∀s∈P,∀m∈M,pre D r s m → ∀vm:Fin 3,∀H:Fin 8,accepts D r s m vm H → ∃q∈ks,shape q r s m vm H
instance (D P M ks):Decidable (primaryTest D P M ks):=by unfold primaryTest;infer_instance
def weak (t g v:Nat) (allowed:Bool):Nat:=if allowed ∧ (t≤1 ∨ g≤2) then v else 0
def slots (t g v:Nat) (allowed:Bool):Nat:=
 if v=0 ∨ allowed=false ∨ (2≤t ∧ 3≤g) then 0 else if 2≤g then 1 else 7
def upper (q:Key) (a b m:Ba) (yes:Bool):Nat:=min 7
 (slots a.t a.g q.v true+slots b.t b.g q.w true+slots m.t m.g q.mv yes)
def backFit (D:Caps) (q:Key) (a b m:Ba) (yes:Bool):Prop:=
 balanced 7 D a b m ∧ (0<m.t → yes=true) ∧
 2≤weak a.t a.g q.v true+weak b.t b.g q.w true+weak m.t m.g q.mv yes
instance (D q a b m y):Decidable (backFit D q a b m y):=by unfold backFit;infer_instance
def backTest (D:Caps) (B:Nat→Nat→List Ba) (ks:List Key) (out:List State):Prop:=
 ∀q∈ks,∀a∈B q.a q.v,∀b∈B q.b q.w,∀m∈B q.m 0,∀yes:Bool,backFit D q a b m yes →
 (⟨decide (q.mv=0),yes,q.floor,upper q a b m yes⟩:State)∈out
instance (D B ks out):Decidable (backTest D B ks out):=by unfold backTest;infer_instance
def Permits (xs:List State) (localZero otherZero:Bool) (own other:Nat):Prop:=
 ∃s∈xs,s.zero=localZero ∧ s.otherZero=otherZero ∧ s.floor≤own ∧ other≤s.cap
theorem reject {L R localZero otherZero a b} (left:Permits L localZero otherZero a b)
    (right:Permits R otherZero localZero b a) (no:∀l∈L,∀r∈R,¬Match l r):False:=by
  obtain ⟨l,lm,ea,eb,lo,hi⟩:=left;obtain ⟨r,rm,ec,ed,lo',hi'⟩:=right
  exact no _ lm _ rm ⟨ea.trans ed.symm,eb.trans ec.symm,lo.trans hi',lo'.trans hi⟩
end Cached8101.Cross.BlockBudget.Owners20.Seven
