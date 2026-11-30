import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.TagBank
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
def v0 : Nat→Nat := fun i => [1,1,1,1,1,1].getD i 0
def p0 : Nat→Nat→Nat
  | 0 => v0
  | 1 => v0
  | 2 => v0
  | 3 => v0
  | 4 => v0
  | 5 => v0
  | 6 => v0
  | 7 => v0
  | _ => fun _ => 0
def v1 : Nat→Nat := fun i => [0,0,0,0,0,0].getD i 0
def p1 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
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
def v2 : Nat→Nat := fun i => [1,6,9,10,10,10].getD i 0
def p2 : Nat→Nat→Nat
  | 0 => v2
  | 1 => v2
  | 2 => v2
  | 3 => v2
  | 4 => v2
  | 5 => v2
  | 6 => v2
  | 7 => v2
  | _ => fun _ => 0
def v3 : Nat→Nat := fun i => [1,2,3,4,5,5].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5,7,9,9].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7,10,10,10].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9,10,10,10].getD i 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v2
  | 5 => v2
  | 6 => v2
  | 7 => v2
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
def v7 : Nat→Nat := fun i => [1,6,11,14,17,18].getD i 0
def p6 : Nat→Nat→Nat
  | 0 => v7
  | 1 => v7
  | 2 => v7
  | 3 => v7
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | _ => fun _ => 0
def v8 : Nat→Nat := fun i => [1,6,9,10,11,12].getD i 0
def v9 : Nat→Nat := fun i => [1,6,9,11,13,15].getD i 0
def v10 : Nat→Nat := fun i => [1,6,9,12,15,18].getD i 0
def v11 : Nat→Nat := fun i => [1,6,10,14,17,18].getD i 0
def p7 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v10
  | 3 => v11
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | _ => fun _ => 0
def v12 : Nat→Nat := fun i => [1,2,3,4,5,6].getD i 0
def v13 : Nat→Nat := fun i => [1,3,5,7,9,10].getD i 0
def v14 : Nat→Nat := fun i => [1,6,9,13,17,18].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v10
  | 5 => v10
  | 6 => v14
  | 7 => v11
  | _ => fun _ => 0
def v15 : Nat→Nat := fun i => [1,3,5,7,9,11].getD i 0
def v16 : Nat→Nat := fun i => [1,4,7,10,12,14].getD i 0
def v17 : Nat→Nat := fun i => [1,5,9,11,13,15].getD i 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v15
  | 4 => v16
  | 5 => v17
  | 6 => v10
  | 7 => v10
  | _ => fun _ => 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v15
  | 5 => v15
  | 6 => v16
  | 7 => v16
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
def v18 : Nat→Nat := fun i => [1,6,11,16,19,22].getD i 0
def p11 : Nat→Nat→Nat
  | 0 => v18
  | 1 => v18
  | 2 => v18
  | 3 => v18
  | 4 => v18
  | 5 => v18
  | 6 => v18
  | 7 => v18
  | _ => fun _ => 0
def v19 : Nat→Nat := fun i => [1,6,11,14,17,19].getD i 0
def v20 : Nat→Nat := fun i => [1,6,11,14,17,20].getD i 0
def v21 : Nat→Nat := fun i => [1,6,11,15,19,22].getD i 0
def p12 : Nat→Nat→Nat
  | 0 => v7
  | 1 => v19
  | 2 => v20
  | 3 => v21
  | 4 => v18
  | 5 => v18
  | 6 => v18
  | 7 => v18
  | _ => fun _ => 0
def v22 : Nat→Nat := fun i => [1,6,11,14,18,22].getD i 0
def p13 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v19
  | 3 => v19
  | 4 => v20
  | 5 => v20
  | 6 => v22
  | 7 => v21
  | _ => fun _ => 0
def v23 : Nat→Nat := fun i => [1,6,10,14,17,19].getD i 0
def p14 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v10
  | 5 => v23
  | 6 => v20
  | 7 => v20
  | _ => fun _ => 0
def p15 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v15
  | 4 => v9
  | 5 => v9
  | 6 => v10
  | 7 => v10
  | _ => fun _ => 0
def p16 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v15
  | 5 => v15
  | 6 => v16
  | 7 => v17
  | _ => fun _ => 0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v15
  | 7 => v15
  | _ => fun _ => 0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p11
  | 1 => p12
  | 2 => p13
  | 3 => p14
  | 4 => p15
  | 5 => p16
  | 6 => p17
  | _ => fun _ _ => 0
def v24 : Nat→Nat := fun i => [1,6,11,16,21,24].getD i 0
def p18 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v24
  | 2 => v24
  | 3 => v24
  | 4 => v24
  | 5 => v24
  | 6 => v24
  | 7 => v24
  | _ => fun _ => 0
def v25 : Nat→Nat := fun i => [1,6,11,16,20,24].getD i 0
def p19 : Nat→Nat→Nat
  | 0 => v18
  | 1 => v18
  | 2 => v18
  | 3 => v25
  | 4 => v24
  | 5 => v24
  | 6 => v24
  | 7 => v24
  | _ => fun _ => 0
def v26 : Nat→Nat := fun i => [1,6,11,16,19,23].getD i 0
def p20 : Nat→Nat→Nat
  | 0 => v7
  | 1 => v19
  | 2 => v18
  | 3 => v18
  | 4 => v18
  | 5 => v18
  | 6 => v26
  | 7 => v25
  | _ => fun _ => 0
def p21 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v19
  | 3 => v19
  | 4 => v20
  | 5 => v21
  | 6 => v18
  | 7 => v18
  | _ => fun _ => 0
def p22 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v19
  | 5 => v19
  | 6 => v20
  | 7 => v20
  | _ => fun _ => 0
def p23 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v15
  | 4 => v9
  | 5 => v9
  | 6 => v10
  | 7 => v23
  | _ => fun _ => 0
def p24 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v15
  | 5 => v15
  | 6 => v9
  | 7 => v9
  | _ => fun _ => 0
def s4 : Nat→Nat→Nat→Nat
  | 0 => p18
  | 1 => p19
  | 2 => p20
  | 3 => p21
  | 4 => p22
  | 5 => p23
  | 6 => p24
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | _ => fun _ _ _ => 0
theorem checked : BankOK bound 6 6 4 4 7 5 := by decide +kernel
end Cached8101.Cross.BlockBudget.TagBank
#print axioms Cached8101.Cross.BlockBudget.TagBank.checked
