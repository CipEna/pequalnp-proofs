import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.ThreeBank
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
  | 8 => p1
  | _ => fun _ _ => 0
def v2 : Nat→Nat := fun i => [1,9,15,19,19,19,19].getD i 0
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
def v3 : Nat→Nat := fun i => [1,2,3,4,4,4,4].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5,7,7,7,7].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7,10,10,10,10].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9,13,13,13,13].getD i 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v6
  | 5 => v6
  | 6 => v6
  | 7 => v6
  | 8 => v6
  | 9 => v6
  | 10 => v6
  | 11 => v6
  | 12 => v6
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
  | 8 => p1
  | _ => fun _ _ => 0
def v7 : Nat→Nat := fun i => [1,9,17,23,29,33,37].getD i 0
def p6 : Nat→Nat→Nat
  | 0 => v7
  | 1 => v7
  | 2 => v7
  | 3 => v7
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | 8 => v7
  | 9 => v7
  | 10 => v7
  | 11 => v7
  | 12 => v7
  | _ => fun _ => 0
def v8 : Nat→Nat := fun i => [1,9,15,19,20,21,22].getD i 0
def v9 : Nat→Nat := fun i => [1,9,15,19,21,23,25].getD i 0
def v10 : Nat→Nat := fun i => [1,9,15,19,22,25,28].getD i 0
def v11 : Nat→Nat := fun i => [1,9,15,19,23,27,31].getD i 0
def p7 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v10
  | 3 => v11
  | 4 => v11
  | 5 => v11
  | 6 => v11
  | 7 => v11
  | 8 => v11
  | 9 => v11
  | 10 => v11
  | 11 => v11
  | 12 => v11
  | _ => fun _ => 0
def v12 : Nat→Nat := fun i => [1,2,3,4,5,6,7].getD i 0
def v13 : Nat→Nat := fun i => [1,3,5,7,8,9,10].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v10
  | 5 => v10
  | 6 => v10
  | 7 => v10
  | 8 => v10
  | 9 => v10
  | 10 => v10
  | 11 => v10
  | 12 => v10
  | _ => fun _ => 0
def v14 : Nat→Nat := fun i => [1,3,5,7,9,11,13].getD i 0
def v15 : Nat→Nat := fun i => [1,4,7,10,12,14,16].getD i 0
def v16 : Nat→Nat := fun i => [1,5,9,13,15,17,19].getD i 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v14
  | 4 => v15
  | 5 => v16
  | 6 => v10
  | 7 => v10
  | 8 => v10
  | 9 => v10
  | 10 => v10
  | 11 => v10
  | 12 => v10
  | _ => fun _ => 0
def v17 : Nat→Nat := fun i => [1,4,7,10,13,16,19].getD i 0
def v18 : Nat→Nat := fun i => [1,5,9,13,16,19,22].getD i 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v14
  | 5 => v14
  | 6 => v15
  | 7 => v15
  | 8 => v17
  | 9 => v18
  | 10 => v18
  | 11 => v18
  | 12 => v18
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
  | 8 => v15
  | 9 => v15
  | 10 => v17
  | 11 => v17
  | 12 => v17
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
  | 12 => v17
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
  | 8 => p1
  | _ => fun _ _ => 0
def v19 : Nat→Nat := fun i => [1,9,17,25,31,37,43].getD i 0
def p13 : Nat→Nat→Nat
  | 0 => v19
  | 1 => v19
  | 2 => v19
  | 3 => v19
  | 4 => v19
  | 5 => v19
  | 6 => v19
  | 7 => v19
  | 8 => v19
  | 9 => v19
  | 10 => v19
  | 11 => v19
  | 12 => v19
  | _ => fun _ => 0
def p14 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v7
  | 3 => v7
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | 8 => v7
  | 9 => v7
  | 10 => v7
  | 11 => v7
  | 12 => v7
  | _ => fun _ => 0
def p15 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v10
  | 5 => v11
  | 6 => v7
  | 7 => v7
  | 8 => v7
  | 9 => v7
  | 10 => v7
  | 11 => v7
  | 12 => v7
  | _ => fun _ => 0
def p16 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v14
  | 4 => v9
  | 5 => v9
  | 6 => v10
  | 7 => v10
  | 8 => v10
  | 9 => v11
  | 10 => v11
  | 11 => v11
  | 12 => v11
  | _ => fun _ => 0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v14
  | 5 => v14
  | 6 => v15
  | 7 => v16
  | 8 => v10
  | 9 => v10
  | 10 => v10
  | 11 => v10
  | 12 => v10
  | _ => fun _ => 0
def p18 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v14
  | 7 => v14
  | 8 => v15
  | 9 => v15
  | 10 => v17
  | 11 => v18
  | 12 => v10
  | _ => fun _ => 0
def p19 : Nat→Nat→Nat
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
  | 10 => v15
  | 11 => v15
  | 12 => v17
  | _ => fun _ => 0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p13
  | 1 => p6
  | 2 => p14
  | 3 => p15
  | 4 => p16
  | 5 => p17
  | 6 => p18
  | 7 => p19
  | 8 => p1
  | _ => fun _ _ => 0
def v20 : Nat→Nat := fun i => [1,9,17,25,33,39,45].getD i 0
def p20 : Nat→Nat→Nat
  | 0 => v20
  | 1 => v20
  | 2 => v20
  | 3 => v20
  | 4 => v20
  | 5 => v20
  | 6 => v20
  | 7 => v20
  | 8 => v20
  | 9 => v20
  | 10 => v20
  | 11 => v20
  | 12 => v20
  | _ => fun _ => 0
def p21 : Nat→Nat→Nat
  | 0 => v7
  | 1 => v7
  | 2 => v19
  | 3 => v19
  | 4 => v19
  | 5 => v19
  | 6 => v19
  | 7 => v19
  | 8 => v19
  | 9 => v19
  | 10 => v19
  | 11 => v19
  | 12 => v19
  | _ => fun _ => 0
def p22 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v7
  | 3 => v7
  | 4 => v7
  | 5 => v7
  | 6 => v19
  | 7 => v19
  | 8 => v19
  | 9 => v19
  | 10 => v19
  | 11 => v19
  | 12 => v19
  | _ => fun _ => 0
def p23 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | 8 => v7
  | 9 => v7
  | 10 => v7
  | 11 => v7
  | 12 => v7
  | _ => fun _ => 0
def p24 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v14
  | 4 => v9
  | 5 => v9
  | 6 => v10
  | 7 => v11
  | 8 => v7
  | 9 => v7
  | 10 => v7
  | 11 => v7
  | 12 => v7
  | _ => fun _ => 0
def p25 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v14
  | 5 => v14
  | 6 => v9
  | 7 => v9
  | 8 => v10
  | 9 => v10
  | 10 => v10
  | 11 => v11
  | 12 => v7
  | _ => fun _ => 0
def p26 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v14
  | 7 => v14
  | 8 => v15
  | 9 => v16
  | 10 => v10
  | 11 => v10
  | 12 => v10
  | _ => fun _ => 0
def p27 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v14
  | 9 => v14
  | 10 => v15
  | 11 => v15
  | 12 => v17
  | _ => fun _ => 0
def s4 : Nat→Nat→Nat→Nat
  | 0 => p20
  | 1 => p13
  | 2 => p21
  | 3 => p22
  | 4 => p23
  | 5 => p24
  | 6 => p25
  | 7 => p26
  | 8 => p27
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | _ => fun _ _ _ => 0
end Cached8101.Cross.BlockBudget.ThreeBank
