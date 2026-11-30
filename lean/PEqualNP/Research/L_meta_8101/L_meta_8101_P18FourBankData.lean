import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.FourBank18
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
def v0 : Nat→Nat := fun i => [1,1,1,1,1,1,1,1].getD i 0
def p0 : Nat→Nat→Nat
  | 0 => v0
  | 1 => v0
  | 2 => v0
  | 3 => v0
  | 4 => v0
  | 5 => v0
  | 6 => v0
  | _ => fun _ => 0
def v1 : Nat→Nat := fun i => [0,0,0,0,0,0,0,0].getD i 0
def p1 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | _ => fun _ => 0
def s0 : Nat→Nat→Nat→Nat
  | 0 => p0
  | 1 => p1
  | 2 => p1
  | 3 => p1
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | _ => fun _ _ => 0
def v2 : Nat→Nat := fun i => [1,7,13,19,21,21,21,21].getD i 0
def p2 : Nat→Nat→Nat
  | 0 => v2
  | 1 => v2
  | 2 => v2
  | 3 => v2
  | 4 => v2
  | 5 => v2
  | 6 => v2
  | _ => fun _ => 0
def v3 : Nat→Nat := fun i => [1,2,3,4,5,6,6,6].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5,7,9,11,11,11].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7,10,13,16,16,16].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9,13,17,21,21,21].getD i 0
def v7 : Nat→Nat := fun i => [1,6,11,16,21,21,21,21].getD i 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v7
  | 5 => v2
  | 6 => v2
  | _ => fun _ => 0
def p4 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v4
  | 3 => v4
  | 4 => v5
  | 5 => v5
  | 6 => v5
  | _ => fun _ => 0
def p5 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v5
  | _ => fun _ => 0
def s1 : Nat→Nat→Nat→Nat
  | 0 => p2
  | 1 => p3
  | 2 => p4
  | 3 => p5
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | _ => fun _ _ => 0
def v8 : Nat→Nat := fun i => [1,7,13,19,25,31,37,39].getD i 0
def p6 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v8
  | 2 => v8
  | 3 => v8
  | 4 => v8
  | 5 => v8
  | 6 => v8
  | _ => fun _ => 0
def v9 : Nat→Nat := fun i => [1,7,13,19,21,22,23,24].getD i 0
def v10 : Nat→Nat := fun i => [1,7,13,19,21,23,25,27].getD i 0
def v11 : Nat→Nat := fun i => [1,7,13,19,22,25,28,31].getD i 0
def v12 : Nat→Nat := fun i => [1,7,13,19,23,27,31,35].getD i 0
def v13 : Nat→Nat := fun i => [1,7,13,19,24,29,34,39].getD i 0
def p7 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v10
  | 2 => v11
  | 3 => v12
  | 4 => v13
  | 5 => v8
  | 6 => v8
  | _ => fun _ => 0
def v14 : Nat→Nat := fun i => [1,2,3,4,5,6,7,8].getD i 0
def v15 : Nat→Nat := fun i => [1,3,5,7,9,11,12,13].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v14
  | 1 => v15
  | 2 => v10
  | 3 => v10
  | 4 => v11
  | 5 => v11
  | 6 => v11
  | _ => fun _ => 0
def v16 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15].getD i 0
def v17 : Nat→Nat := fun i => [1,4,7,10,13,16,18,20].getD i 0
def v18 : Nat→Nat := fun i => [1,5,9,13,17,21,23,25].getD i 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v15
  | 3 => v16
  | 4 => v17
  | 5 => v18
  | 6 => v11
  | _ => fun _ => 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v16
  | 5 => v16
  | 6 => v17
  | _ => fun _ => 0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p6
  | 1 => p7
  | 2 => p8
  | 3 => p9
  | 4 => p10
  | 5 => p1
  | 6 => p1
  | _ => fun _ _ => 0
def v19 : Nat→Nat := fun i => [1,7,13,19,25,31,37,43].getD i 0
def p11 : Nat→Nat→Nat
  | 0 => v19
  | 1 => v19
  | 2 => v19
  | 3 => v19
  | 4 => v19
  | 5 => v19
  | 6 => v19
  | _ => fun _ => 0
def v20 : Nat→Nat := fun i => [1,7,13,19,25,31,37,40].getD i 0
def v21 : Nat→Nat := fun i => [1,7,13,19,25,31,37,41].getD i 0
def v22 : Nat→Nat := fun i => [1,7,13,19,25,31,37,42].getD i 0
def p12 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v8
  | 2 => v20
  | 3 => v21
  | 4 => v22
  | 5 => v19
  | 6 => v19
  | _ => fun _ => 0
def p13 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v10
  | 2 => v8
  | 3 => v8
  | 4 => v20
  | 5 => v20
  | 6 => v20
  | _ => fun _ => 0
def p14 : Nat→Nat→Nat
  | 0 => v14
  | 1 => v15
  | 2 => v10
  | 3 => v10
  | 4 => v11
  | 5 => v12
  | 6 => v20
  | _ => fun _ => 0
def p15 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v15
  | 3 => v16
  | 4 => v10
  | 5 => v10
  | 6 => v11
  | _ => fun _ => 0
def p16 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v16
  | _ => fun _ => 0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p11
  | 1 => p12
  | 2 => p13
  | 3 => p14
  | 4 => p15
  | 5 => p10
  | 6 => p16
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _ => fun _ _ _ => 0
def At (h:Nat):Prop:=∀n:Fin (min 3 h+1),∀o:Fin (min 5 (9-h)+1),
    Deposit 9 6 5 n h o → en n h≤6 → o.val≤7 → ∀j:Fin 3,∀v:Fin (6-n.val+1),∀e:Fin (6-en n h+1),∀b:Fin (7-o.val+1),
      0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h):Decidable (At h):=by unfold At;infer_instance
end Cached8101.Cross.BlockBudget.FourBank18
