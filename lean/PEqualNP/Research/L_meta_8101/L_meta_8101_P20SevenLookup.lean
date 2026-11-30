import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SevenNumbers
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SqCert17 (Pr Ba pr ba)
set_option maxHeartbeats 1200000
structure Tables (D:Caps) (out:List State) where
  P:List Pr
  M:List Pr
  B:Nat→Nat→List Ba
  keys:List Key
  pureOK:∀r:Item,Five17.Valid 7 2 D r → pr r∈P
  mixOK:∀r:Item,Five17.Valid 7 0 D r → pr r∈M
  backOK:∀h:Fin 8,∀v:Fin 3,∀t g:Fin (h.val+1),∀b:Fin (v.val+1),
      clear D 5 5 h v t g b → (⟨t,g,b⟩:Ba)∈B h v
  primaryOK:primaryTest D P M keys
  secondaryOK:backTest D B keys out
def factors (r s m:Item) (vm:Nat):Key:=⟨r.h,r.v,s.h,s.v,m.h,vm,0⟩
structure Physical (D:Caps) (localZero otherZero:Bool) (own other:Nat) where
  r:Item
  s:Item
  m:Item
  vm:Fin 3
  zero_eq:localZero=decide (vm.val=0)
  own_le:own≤7
  pureL:Five17.Valid 7 2 D r
  pureR:Five17.Valid 7 2 D s
  mix:Five17.Valid 7 0 D m
  preOK:pre D (pr r) (pr s) (pr m)
  cost:accepts D (pr r) (pr s) (pr m) vm own
  backs:backFit D (factors r s m vm) (ba r) (ba s) (ba m) otherZero
  cap:other≤upper (factors r s m vm) (ba r) (ba s) (ba m) otherZero
theorem lookup {D L lz rz a b} (T:Tables D L) (U:Physical D lz rz a b):Permits L lz rz a b:=by
  obtain ⟨r,s,m,vm,rfl,ca,rv,sv,mv,pre,cost,backs,cap⟩:=U
  obtain ⟨q,mem,ha,hv,hb,hw,hm,hu,hfloor⟩:=T.primaryOK _ (T.pureOK _ rv) _ (T.pureOK _ sv)
    _ (T.mixOK _ mv) pre vm ⟨a,Nat.lt_succ_of_le ca⟩ cost
  have take {u:Nat} (uu:u≤2) {j:Item} (valid:Five17.Valid 7 u D j):ba j∈T.B j.h j.v:=by
    obtain ⟨h,v,_,t,g,b,_,ok⟩:=valid
    exact T.backOK ⟨_,Nat.lt_succ_of_le h⟩ ⟨_,Nat.lt_succ_of_le (v.trans uu)⟩
      ⟨_,Nat.lt_succ_of_le t⟩ ⟨_,Nat.lt_succ_of_le g⟩ ⟨_,Nat.lt_succ_of_le b⟩ ok
  have mixed:=take (by decide : 0≤2) mv
  rw [Nat.eq_zero_of_le_zero mv.2.1] at mixed
  obtain ⟨a',v',b',w',m',mv',floor⟩:=q
  dsimp only [pr, SqCert17.pr] at ha hv hb hw hm hu
  subst a';subst v';subst b';subst w';subst m';subst mv'
  exact ⟨_,T.secondaryOK _ mem _ (take le_rfl rv) _ (take le_rfl sv) _ mixed rz backs,rfl,rfl,hfloor,cap⟩
end Cached8101.Cross.BlockBudget.Owners20.Seven
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.lookup
