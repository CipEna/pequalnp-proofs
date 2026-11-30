import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TripleTag
namespace Cached8101.Cross.BlockBudget.Triple16
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
structure P where
  n:Nat
  h:Nat
  v:Nat
deriving DecidableEq,Repr
abbrev pr (r:Item):P:=⟨r.n,r.h,r.v⟩
def opts:Nat→List P
| 0=>[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,0,4⟩]
| 1=>[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨0,1,2⟩,⟨1,1,2⟩,⟨0,1,3⟩,⟨1,1,3⟩,⟨0,1,4⟩]
| 2=>[⟨0,2,0⟩,⟨1,2,0⟩,⟨2,2,0⟩,⟨0,2,1⟩,⟨1,2,1⟩,⟨2,2,1⟩,⟨0,2,2⟩,⟨1,2,2⟩,⟨0,2,3⟩,⟨0,2,4⟩]
| 3=>[⟨0,3,0⟩,⟨1,3,0⟩,⟨2,3,0⟩,⟨3,3,0⟩,⟨0,3,1⟩,⟨1,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,3,4⟩]
| 4=>[⟨0,4,0⟩,⟨1,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,4,4⟩]
| 5=>[⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,5,4⟩]
| 6=>[⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨0,6,4⟩]
| 7=>[⟨0,7,0⟩,⟨0,7,1⟩,⟨0,7,2⟩,⟨0,7,3⟩,⟨0,7,4⟩]
| _=>[]
def bb:Nat→Nat→Nat
| 0 => fun e=>[22,22,22,22,22,22,22].getD e 0
| 1 => fun e=>[19,19,19,19,20,20,20].getD e 0
| 2 => fun e=>[4,7,19,19,19,19,19].getD e 0
| 3 => fun e=>[0,0,7,7,10,13,19].getD e 0
| 4 => fun e=>[0,0,0,0,7,7,10].getD e 0
| 5 => fun e=>[0,0,0,0,0,0,0].getD e 0
| 6 => fun e=>[0,0,0,0,0,0,0].getD e 0
| 7 => fun e=>[0,0,0,0,0,0,0].getD e 0
| _=>fun _=>0
theorem bbEq:∀n:Fin 8,∀e:Fin 7,bb n e=BankA9.bound 2 n e 3:=by decide +kernel
theorem memOpts {r:Item} (good:Three.Valid 7 4 D r):pr r∈opts r.h:=by
  obtain ⟨hk,vu,n3,_,_,_,p,_⟩:=good
  exact (by decide +kernel : ∀h:Fin 8,∀n:Fin 4,∀v:Fin 5,primary D 3 n h v → (⟨n,h,v⟩:P)∈opts h)
    ⟨_,Nat.lt_succ_of_le hk⟩ ⟨_,Nat.lt_succ_of_le n3⟩ ⟨_,Nat.lt_succ_of_le vu⟩ p
def allOpts:List P:=(List.range 8).flatMap opts
theorem inAll {r:Item} (v:Three.Valid 7 4 D r):pr r∈allOpts:=
  List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le v.1),memOpts v⟩
def shape (r s l:P):Prop:=(r.h≤2 ∧ s.h≤2 ∧ 2≤l.v) ∨ (r.h≤2 ∧ l.h≤2 ∧ 2≤s.v) ∨ (s.h≤2 ∧ l.h≤2 ∧ 2≤r.v)
instance (r s l):Decidable (shape r s l):=by unfold shape;infer_instance
def enough (r s l:P):Prop:=
  let n:=r.n+s.n+l.n;let e:=en r.n r.h+en s.n s.h+en l.n l.h
  n≤7 ∧ e≤6 ∧ r.n*r.v+s.n*s.v+l.n*l.v≤5 ∧ 7≤r.h+s.h+l.h ∧ 4≤r.v+s.v+l.v ∧
  43≤6+(r.h*(7-r.h)+s.h*(7-s.h)+l.h*(7-l.h))+bb (7-n) (6-e)
instance (r s l):Decidable (enough r s l):=by unfold enough;infer_instance
def lane (h:Nat):Bool:=(opts h).all fun r=>allOpts.all fun s=>allOpts.all fun l=>decide (enough r s l → shape r s l)

end Cached8101.Cross.BlockBudget.Triple16
