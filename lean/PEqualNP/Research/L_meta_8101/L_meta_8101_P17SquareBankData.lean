import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.SquareBank17
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
def v0 : Nat→Nat := fun i => [1,1,1,1,1,1,1].getD i 0
def p0 : Nat→Nat→Nat
  | 0 => v0
  | 1 => v0
  | 2 => v0
  | 3 => v0
  | 4 => v0
  | 5 => v0
  | 6 => v0
  | 7 => v0
  | 8 => v0
  | 9 => v0
  | 10 => v0
  | 11 => v0
  | 12 => v0
  | _ => fun _ => 0
def v1 : Nat→Nat := fun i => [0,0,0,0,0,0,0].getD i 0
def p1 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v1
  | 9 => v1
  | 10 => v1
  | 11 => v1
  | 12 => v1
  | _ => fun _ => 0
def s0 : Nat→Nat→Nat→Nat
  | 0 => p0
  | 1 => p1
  | 2 => p1
  | 3 => p1
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | 7 => p1
  | _ => fun _ _ => 0
def v2 : Nat→Nat := fun i => [1,8,15,19,21,21,21].getD i 0
def p2 : Nat→Nat→Nat
  | 0 => v2
  | 1 => v2
  | 2 => v2
  | 3 => v2
  | 4 => v2
  | 5 => v2
  | 6 => v2
  | 7 => v2
  | 8 => v2
  | 9 => v2
  | 10 => v2
  | 11 => v2
  | 12 => v2
  | _ => fun _ => 0
def v3 : Nat→Nat := fun i => [1,2,3,4,5,6,6].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5,7,9,11,11].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7,10,13,16,16].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9,13,17,21,21].getD i 0
def v7 : Nat→Nat := fun i => [1,6,11,16,21,21,21].getD i 0
def v8 : Nat→Nat := fun i => [1,7,13,19,21,21,21].getD i 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v7
  | 5 => v8
  | 6 => v8
  | 7 => v8
  | 8 => v8
  | 9 => v8
  | 10 => v8
  | 11 => v8
  | 12 => v8
  | _ => fun _ => 0
def p4 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v4
  | 3 => v4
  | 4 => v5
  | 5 => v5
  | 6 => v5
  | 7 => v5
  | 8 => v5
  | 9 => v5
  | 10 => v5
  | 11 => v5
  | 12 => v5
  | _ => fun _ => 0
def p5 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v5
  | 7 => v5
  | 8 => v5
  | 9 => v5
  | 10 => v5
  | 11 => v5
  | 12 => v5
  | _ => fun _ => 0
def s1 : Nat→Nat→Nat→Nat
  | 0 => p2
  | 1 => p3
  | 2 => p4
  | 3 => p5
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | 7 => p1
  | _ => fun _ _ => 0
def v9 : Nat→Nat := fun i => [1,8,15,22,29,33,37].getD i 0
def p6 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v9
  | 2 => v9
  | 3 => v9
  | 4 => v9
  | 5 => v9
  | 6 => v9
  | 7 => v9
  | 8 => v9
  | 9 => v9
  | 10 => v9
  | 11 => v9
  | 12 => v9
  | _ => fun _ => 0
def v10 : Nat→Nat := fun i => [1,8,15,19,21,22,23].getD i 0
def v11 : Nat→Nat := fun i => [1,8,15,19,21,23,25].getD i 0
def v12 : Nat→Nat := fun i => [1,8,15,19,22,25,28].getD i 0
def v13 : Nat→Nat := fun i => [1,8,15,19,23,27,31].getD i 0
def v14 : Nat→Nat := fun i => [1,8,15,20,25,30,35].getD i 0
def v15 : Nat→Nat := fun i => [1,8,15,21,27,33,37].getD i 0
def p7 : Nat→Nat→Nat
  | 0 => v10
  | 1 => v11
  | 2 => v12
  | 3 => v13
  | 4 => v14
  | 5 => v15
  | 6 => v15
  | 7 => v15
  | 8 => v15
  | 9 => v15
  | 10 => v15
  | 11 => v15
  | 12 => v15
  | _ => fun _ => 0
def v16 : Nat→Nat := fun i => [1,2,3,4,5,6,7].getD i 0
def v17 : Nat→Nat := fun i => [1,3,5,7,9,11,12].getD i 0
def v18 : Nat→Nat := fun i => [1,8,15,19,22,25,29].getD i 0
def v19 : Nat→Nat := fun i => [1,8,15,19,24,29,34].getD i 0
def v20 : Nat→Nat := fun i => [1,8,15,19,25,31,37].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v16
  | 1 => v17
  | 2 => v11
  | 3 => v11
  | 4 => v12
  | 5 => v12
  | 6 => v12
  | 7 => v18
  | 8 => v13
  | 9 => v19
  | 10 => v20
  | 11 => v20
  | 12 => v20
  | _ => fun _ => 0
def v21 : Nat→Nat := fun i => [1,3,5,7,9,11,13].getD i 0
def v22 : Nat→Nat := fun i => [1,4,7,10,13,16,18].getD i 0
def v23 : Nat→Nat := fun i => [1,5,9,13,17,21,23].getD i 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v17
  | 3 => v21
  | 4 => v22
  | 5 => v23
  | 6 => v12
  | 7 => v12
  | 8 => v12
  | 9 => v12
  | 10 => v12
  | 11 => v12
  | 12 => v12
  | _ => fun _ => 0
def v24 : Nat→Nat := fun i => [1,4,7,10,13,16,19].getD i 0
def v25 : Nat→Nat := fun i => [1,5,9,13,17,21,24].getD i 0
def v26 : Nat→Nat := fun i => [1,6,11,16,21,24,27].getD i 0
def v27 : Nat→Nat := fun i => [1,7,13,19,22,25,28].getD i 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v21
  | 5 => v21
  | 6 => v22
  | 7 => v22
  | 8 => v24
  | 9 => v25
  | 10 => v26
  | 11 => v27
  | 12 => v27
  | _ => fun _ => 0
def p11 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v22
  | 9 => v22
  | 10 => v24
  | 11 => v24
  | 12 => v24
  | _ => fun _ => 0
def p12 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v1
  | 9 => v1
  | 10 => v1
  | 11 => v1
  | 12 => v24
  | _ => fun _ => 0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p6
  | 1 => p7
  | 2 => p8
  | 3 => p9
  | 4 => p10
  | 5 => p11
  | 6 => p12
  | 7 => p1
  | _ => fun _ _ => 0
def v28 : Nat→Nat := fun i => [1,8,15,22,29,36,43].getD i 0
def p13 : Nat→Nat→Nat
  | 0 => v28
  | 1 => v28
  | 2 => v28
  | 3 => v28
  | 4 => v28
  | 5 => v28
  | 6 => v28
  | 7 => v28
  | 8 => v28
  | 9 => v28
  | 10 => v28
  | 11 => v28
  | 12 => v28
  | _ => fun _ => 0
def v29 : Nat→Nat := fun i => [1,8,15,22,29,34,39].getD i 0
def v30 : Nat→Nat := fun i => [1,8,15,22,29,35,41].getD i 0
def p14 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v9
  | 2 => v9
  | 3 => v9
  | 4 => v29
  | 5 => v30
  | 6 => v30
  | 7 => v30
  | 8 => v30
  | 9 => v30
  | 10 => v30
  | 11 => v30
  | 12 => v30
  | _ => fun _ => 0
def v31 : Nat→Nat := fun i => [1,8,15,22,29,33,38].getD i 0
def v32 : Nat→Nat := fun i => [1,8,15,22,29,33,39].getD i 0
def p15 : Nat→Nat→Nat
  | 0 => v10
  | 1 => v11
  | 2 => v9
  | 3 => v9
  | 4 => v9
  | 5 => v9
  | 6 => v9
  | 7 => v9
  | 8 => v9
  | 9 => v31
  | 10 => v32
  | 11 => v32
  | 12 => v32
  | _ => fun _ => 0
def p16 : Nat→Nat→Nat
  | 0 => v16
  | 1 => v17
  | 2 => v11
  | 3 => v11
  | 4 => v12
  | 5 => v13
  | 6 => v9
  | 7 => v9
  | 8 => v9
  | 9 => v9
  | 10 => v9
  | 11 => v9
  | 12 => v9
  | _ => fun _ => 0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v17
  | 3 => v21
  | 4 => v11
  | 5 => v11
  | 6 => v12
  | 7 => v12
  | 8 => v12
  | 9 => v13
  | 10 => v14
  | 11 => v15
  | 12 => v15
  | _ => fun _ => 0
def p18 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v21
  | 5 => v21
  | 6 => v22
  | 7 => v23
  | 8 => v12
  | 9 => v12
  | 10 => v12
  | 11 => v12
  | 12 => v12
  | _ => fun _ => 0
def p19 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v21
  | 7 => v21
  | 8 => v22
  | 9 => v22
  | 10 => v24
  | 11 => v25
  | 12 => v12
  | _ => fun _ => 0
def p20 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v1
  | 9 => v1
  | 10 => v22
  | 11 => v22
  | 12 => v24
  | _ => fun _ => 0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p13
  | 1 => p14
  | 2 => p15
  | 3 => p16
  | 4 => p17
  | 5 => p18
  | 6 => p19
  | 7 => p20
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _ => fun _ _ _ => 0
def At (h:Nat):Prop:=∀n:Fin (min 3 h+1),∀o:Fin (min 5 (9-h)+1),
    Deposit 9 7 5 n h o → en n h≤12 → o.val≤6 → ∀j:Fin 3,∀v:Fin (7-n.val+1),∀e:Fin (12-en n h+1),∀b:Fin (6-o.val+1),
      0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h):Decidable (At h):=by unfold At;infer_instance
end Cached8101.Cross.BlockBudget.SquareBank17
