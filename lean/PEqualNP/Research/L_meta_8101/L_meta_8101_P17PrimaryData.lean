import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ThreeRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16ThreeBankData
namespace Cached8101.Cross.BlockBudget.Cert17
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
abbrev D:Caps:=⟨10,1,3,1⟩
structure Prim where
  n:Nat
  h:Nat
  v:Nat
deriving DecidableEq,Repr
def project (r:Item):Prim:=⟨r.n,r.h,r.v⟩
def purePool:List Prim:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨2,2,0⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨2,3,0⟩,⟨3,3,0⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨1,4,0⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,7,0⟩,⟨0,7,1⟩,⟨0,8,0⟩,⟨0,8,1⟩]
def mixedPool:List Prim:=[⟨0,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨2,2,0⟩,⟨0,3,0⟩,⟨1,3,0⟩,⟨2,3,0⟩,⟨3,3,0⟩,⟨0,4,0⟩,⟨1,4,0⟩,⟨0,5,0⟩,⟨0,6,0⟩,⟨0,7,0⟩,⟨0,8,0⟩]
def shapes:List (Prim×Prim×Prim):=[(⟨0,5,1⟩,⟨2,3,0⟩,⟨2,2,0⟩),(⟨0,5,1⟩,⟨3,3,0⟩,⟨1,1,0⟩),(⟨0,5,1⟩,⟨3,3,0⟩,⟨2,2,0⟩),(⟨2,3,0⟩,⟨0,5,1⟩,⟨2,2,0⟩),(⟨3,3,0⟩,⟨0,5,1⟩,⟨1,1,0⟩),(⟨3,3,0⟩,⟨0,5,1⟩,⟨2,2,0⟩)]
def profiles:List (Item×Item×Item):=[(⟨0,5,1,3,2,0⟩,⟨2,3,0,3,3,0⟩,⟨2,2,0,2,0,0⟩),(⟨2,3,0,3,3,0⟩,⟨0,5,1,3,2,0⟩,⟨2,2,0,2,0,0⟩),(⟨0,5,1,3,2,0⟩,⟨3,3,0,3,3,0⟩,⟨2,2,0,2,0,0⟩),(⟨3,3,0,3,3,0⟩,⟨0,5,1,3,2,0⟩,⟨2,2,0,2,0,0⟩),(⟨0,5,1,3,3,0⟩,⟨2,3,0,3,2,0⟩,⟨2,2,0,2,0,0⟩),(⟨2,3,0,3,2,0⟩,⟨0,5,1,3,3,0⟩,⟨2,2,0,2,0,0⟩),(⟨0,5,1,3,3,0⟩,⟨3,3,0,3,2,0⟩,⟨2,2,0,2,0,0⟩),(⟨3,3,0,3,2,0⟩,⟨0,5,1,3,3,0⟩,⟨2,2,0,2,0,0⟩)]
def pay:Nat→Nat→Nat
| 0=>fun e=>[31,31,31,31,31,31,31,31,31,31,31].getD e 0
| 1=>fun e=>[29,29,29,29,29,29,29,29,29,29,29].getD e 0
| 2=>fun e=>[20,21,29,29,29,29,29,29,29,29,29].getD e 0
| 3=>fun e=>[5,8,21,21,22,23,29,29,29,29,29].getD e 0
| 4=>fun e=>[0,0,8,9,21,21,22,22,22,23,23].getD e 0
| 5=>fun e=>[0,0,0,0,9,9,12,15,22,22,22].getD e 0
| 6=>fun e=>[0,0,0,0,0,0,9,9,12,12,13].getD e 0
| 7=>fun e=>[0,0,0,0,0,0,0,0,0,0,12].getD e 0
| 8=>fun e=>[0,0,0,0,0,0,0,0,0,0,0].getD e 0
| _=>fun _=>0
theorem payEq:∀n:Fin 9,∀e:Fin 11,pay n e=ThreeBank.bound 3 n e 4:=by decide +kernel
def enough (r s l:Prim):Prop:=
  let n:=r.n+s.n+l.n
  let e:=en r.n r.h+en s.n s.h+en l.n l.h
  n≤8 ∧ 8≤r.h+s.h ∧ 1≤r.v+s.v ∧ e≤10 ∧ r.n*r.v+s.n*s.v≤1 ∧
  65≤11+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+l.h*min 1 (9-l.h)+pay (8-n) (10-e)
instance (r s l):Decidable (enough r s l):=by unfold enough;infer_instance
theorem primaryPure {r:Item} (h:Three.Valid 8 1 D r):project r∈purePool:=by
  obtain ⟨hk,vu,n3,_,_,_,p,_⟩:=h
  exact (by decide +kernel :∀n:Fin 4,∀h:Fin 9,∀v:Fin 2,primary D 3 n h v → (⟨n,h,v⟩:Prim)∈purePool)
    ⟨_,Nat.lt_succ_of_le n3⟩ ⟨_,Nat.lt_succ_of_le hk⟩ ⟨_,Nat.lt_succ_of_le vu⟩ p
theorem primaryMixed {r:Item} (h:Three.Valid 8 0 D r):project r∈mixedPool:=by
  obtain ⟨hk,vu,n3,_,_,_,p,_⟩:=h
  exact (by decide +kernel :∀n:Fin 4,∀h:Fin 9,∀v:Fin 1,primary D 3 n h v → (⟨n,h,v⟩:Prim)∈mixedPool)
    ⟨_,Nat.lt_succ_of_le n3⟩ ⟨_,Nat.lt_succ_of_le hk⟩ ⟨_,Nat.lt_succ_of_le vu⟩ p
def primaryLane (r:Prim):Bool:=purePool.all fun s=>mixedPool.all fun l=>decide (enough r s l → (r,s,l)∈shapes)
end Cached8101.Cross.BlockBudget.Cert17
