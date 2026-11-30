import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.LowBank18
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
def v0 : Nat→Nat := fun i => [1,1,1,1,1,1,1,1,1,1].getD i 0
def p0 : Nat→Nat→Nat
  | 0 => v0
  | 1 => v0
  | 2 => v0
  | 3 => v0
  | 4 => v0
  | 5 => v0
  | _ => fun _ => 0
def v1 : Nat→Nat := fun i => [0,0,0,0,0,0,0,0,0,0].getD i 0
def p1 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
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
def v2 : Nat→Nat := fun i => [1,7,13,19,21,21,21,21,21,21].getD i 0
def p2 : Nat→Nat→Nat
  | 0 => v2
  | 1 => v2
  | 2 => v2
  | 3 => v2
  | 4 => v2
  | 5 => v2
  | _ => fun _ => 0
def v3 : Nat→Nat := fun i => [1,2,3,4,5,6,6,6,6,6].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5,7,9,11,11,11,11,11].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7,10,13,16,16,16,16,16].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9,13,17,21,21,21,21,21].getD i 0
def v7 : Nat→Nat := fun i => [1,6,11,16,21,21,21,21,21,21].getD i 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v7
  | 5 => v2
  | _ => fun _ => 0
def p4 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v4
  | 3 => v4
  | 4 => v5
  | 5 => v5
  | _ => fun _ => 0
def s1 : Nat→Nat→Nat→Nat
  | 0 => p2
  | 1 => p3
  | 2 => p4
  | 3 => p1
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | _ => fun _ _ => 0
def v8 : Nat→Nat := fun i => [1,7,13,19,25,31,37,39,41,41].getD i 0
def p5 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v8
  | 2 => v8
  | 3 => v8
  | 4 => v8
  | 5 => v8
  | _ => fun _ => 0
def v9 : Nat→Nat := fun i => [1,7,13,19,21,22,23,24,25,26].getD i 0
def v10 : Nat→Nat := fun i => [1,7,13,19,21,23,25,27,29,31].getD i 0
def v11 : Nat→Nat := fun i => [1,7,13,19,22,25,28,31,34,36].getD i 0
def v12 : Nat→Nat := fun i => [1,7,13,19,23,27,31,35,39,41].getD i 0
def v13 : Nat→Nat := fun i => [1,7,13,19,24,29,34,39,41,41].getD i 0
def p6 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v10
  | 2 => v11
  | 3 => v12
  | 4 => v13
  | 5 => v8
  | _ => fun _ => 0
def v14 : Nat→Nat := fun i => [1,2,3,4,5,6,7,8,9,10].getD i 0
def v15 : Nat→Nat := fun i => [1,3,5,7,9,11,12,13,14,15].getD i 0
def p7 : Nat→Nat→Nat
  | 0 => v14
  | 1 => v15
  | 2 => v10
  | 3 => v10
  | 4 => v11
  | 5 => v11
  | _ => fun _ => 0
def v16 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,19].getD i 0
def v17 : Nat→Nat := fun i => [1,4,7,10,13,16,18,20,22,24].getD i 0
def v18 : Nat→Nat := fun i => [1,5,9,13,17,21,23,25,27,29].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v15
  | 3 => v16
  | 4 => v17
  | 5 => v18
  | _ => fun _ => 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v16
  | 5 => v16
  | _ => fun _ => 0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p5
  | 1 => p6
  | 2 => p7
  | 3 => p8
  | 4 => p9
  | 5 => p1
  | 6 => p1
  | _ => fun _ _ => 0
def v19 : Nat→Nat := fun i => [1,7,13,19,25,31,37,43,49,55].getD i 0
def p10 : Nat→Nat→Nat
  | 0 => v19
  | 1 => v19
  | 2 => v19
  | 3 => v19
  | 4 => v19
  | 5 => v19
  | _ => fun _ => 0
def v20 : Nat→Nat := fun i => [1,7,13,19,25,31,37,39,41,42].getD i 0
def v21 : Nat→Nat := fun i => [1,7,13,19,25,31,37,39,41,43].getD i 0
def v22 : Nat→Nat := fun i => [1,7,13,19,25,31,37,40,43,46].getD i 0
def v23 : Nat→Nat := fun i => [1,7,13,19,25,31,37,41,45,49].getD i 0
def v24 : Nat→Nat := fun i => [1,7,13,19,25,31,37,42,47,52].getD i 0
def p11 : Nat→Nat→Nat
  | 0 => v20
  | 1 => v21
  | 2 => v22
  | 3 => v23
  | 4 => v24
  | 5 => v19
  | _ => fun _ => 0
def p12 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v10
  | 2 => v21
  | 3 => v21
  | 4 => v22
  | 5 => v22
  | _ => fun _ => 0
def p13 : Nat→Nat→Nat
  | 0 => v14
  | 1 => v15
  | 2 => v10
  | 3 => v10
  | 4 => v11
  | 5 => v12
  | _ => fun _ => 0
def p14 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v15
  | 3 => v16
  | 4 => v10
  | 5 => v10
  | _ => fun _ => 0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p10
  | 1 => p11
  | 2 => p12
  | 3 => p13
  | 4 => p14
  | 5 => p9
  | 6 => p1
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _ => fun _ _ _ => 0
def At (h:Nat):Prop:=∀n:Fin (min 3 h+1),∀o:Fin (min 5 (9-h)+1),
    Deposit 9 6 5 n h o → en n h≤5 → o.val≤9 → ∀j:Fin 3,∀v:Fin (6-n.val+1),∀e:Fin (5-en n h+1),∀b:Fin (9-o.val+1),
      0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h):Decidable (At h):=by unfold At;infer_instance
end Cached8101.Cross.BlockBudget.LowBank18
