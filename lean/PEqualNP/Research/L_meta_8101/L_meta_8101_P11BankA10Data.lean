import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.BankA10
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
  | 6 => v0
  | 7 => v0
  | 8 => v0
  | 9 => v0
  | 10 => v0
  | 11 => v0
  | _ => fun _ => 0
def v1 : Nat→Nat := fun i => [0,0,0,0,0,0,0,0,0,0].getD i 0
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
def v2 : Nat→Nat := fun i => [1,8,15,22,25,25,25,25,25,25].getD i 0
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
  | _ => fun _ => 0
def v3 : Nat→Nat := fun i => [1,2,3,4,5,5,5,5,5,5].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5,7,9,9,9,9,9,9].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7,10,13,13,13,13,13,13].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9,13,17,17,17,17,17,17].getD i 0
def v7 : Nat→Nat := fun i => [1,6,11,16,21,21,21,21,21,21].getD i 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | 8 => v7
  | 9 => v7
  | 10 => v7
  | 11 => v7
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
def v8 : Nat→Nat := fun i => [1,8,15,22,29,36,43,46,49,49].getD i 0
def p6 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v8
  | 2 => v8
  | 3 => v8
  | 4 => v8
  | 5 => v8
  | 6 => v8
  | 7 => v8
  | 8 => v8
  | 9 => v8
  | 10 => v8
  | 11 => v8
  | _ => fun _ => 0
def v9 : Nat→Nat := fun i => [1,8,15,22,25,26,27,28,29,29].getD i 0
def v10 : Nat→Nat := fun i => [1,8,15,22,25,27,29,31,33,33].getD i 0
def v11 : Nat→Nat := fun i => [1,8,15,22,25,28,31,34,37,37].getD i 0
def v12 : Nat→Nat := fun i => [1,8,15,22,26,30,34,38,41,41].getD i 0
def v13 : Nat→Nat := fun i => [1,8,15,22,27,32,37,42,45,45].getD i 0
def p7 : Nat→Nat→Nat
  | 0 => v9
  | 1 => v10
  | 2 => v11
  | 3 => v12
  | 4 => v13
  | 5 => v13
  | 6 => v13
  | 7 => v13
  | 8 => v13
  | 9 => v13
  | 10 => v13
  | 11 => v13
  | _ => fun _ => 0
def v14 : Nat→Nat := fun i => [1,2,3,4,5,6,7,8,9,9].getD i 0
def v15 : Nat→Nat := fun i => [1,3,5,7,9,10,11,12,13,13].getD i 0
def v16 : Nat→Nat := fun i => [1,8,15,22,25,28,31,36,41,41].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v14
  | 1 => v15
  | 2 => v10
  | 3 => v10
  | 4 => v11
  | 5 => v11
  | 6 => v11
  | 7 => v11
  | 8 => v16
  | 9 => v16
  | 10 => v16
  | 11 => v16
  | _ => fun _ => 0
def v17 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,17].getD i 0
def v18 : Nat→Nat := fun i => [1,4,7,10,13,15,17,19,21,21].getD i 0
def v19 : Nat→Nat := fun i => [1,5,9,13,17,19,21,23,25,25].getD i 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v15
  | 3 => v17
  | 4 => v18
  | 5 => v19
  | 6 => v11
  | 7 => v11
  | 8 => v11
  | 9 => v11
  | 10 => v11
  | 11 => v11
  | _ => fun _ => 0
def v20 : Nat→Nat := fun i => [1,4,7,10,13,16,19,22,25,25].getD i 0
def v21 : Nat→Nat := fun i => [1,5,9,13,17,20,23,26,29,29].getD i 0
def v22 : Nat→Nat := fun i => [1,6,11,16,21,24,27,30,33,33].getD i 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v17
  | 5 => v17
  | 6 => v18
  | 7 => v18
  | 8 => v20
  | 9 => v21
  | 10 => v22
  | 11 => v22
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
  | 8 => v18
  | 9 => v18
  | 10 => v20
  | 11 => v20
  | _ => fun _ => 0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p6
  | 1 => p7
  | 2 => p8
  | 3 => p9
  | 4 => p10
  | 5 => p11
  | 6 => p1
  | 7 => p1
  | _ => fun _ _ => 0
def v23 : Nat→Nat := fun i => [1,8,15,22,29,36,43,50,57,64].getD i 0
def p12 : Nat→Nat→Nat
  | 0 => v23
  | 1 => v23
  | 2 => v23
  | 3 => v23
  | 4 => v23
  | 5 => v23
  | 6 => v23
  | 7 => v23
  | 8 => v23
  | 9 => v23
  | 10 => v23
  | 11 => v23
  | _ => fun _ => 0
def v24 : Nat→Nat := fun i => [1,8,15,22,29,36,43,46,49,50].getD i 0
def v25 : Nat→Nat := fun i => [1,8,15,22,29,36,43,46,49,51].getD i 0
def v26 : Nat→Nat := fun i => [1,8,15,22,29,36,43,46,49,52].getD i 0
def v27 : Nat→Nat := fun i => [1,8,15,22,29,36,43,47,51,55].getD i 0
def v28 : Nat→Nat := fun i => [1,8,15,22,29,36,43,48,53,58].getD i 0
def p13 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v25
  | 2 => v26
  | 3 => v27
  | 4 => v28
  | 5 => v28
  | 6 => v28
  | 7 => v28
  | 8 => v28
  | 9 => v28
  | 10 => v28
  | 11 => v28
  | _ => fun _ => 0
def v29 : Nat→Nat := fun i => [1,8,15,22,25,26,27,28,29,30].getD i 0
def v30 : Nat→Nat := fun i => [1,8,15,22,25,27,29,31,33,34].getD i 0
def p14 : Nat→Nat→Nat
  | 0 => v29
  | 1 => v30
  | 2 => v25
  | 3 => v25
  | 4 => v26
  | 5 => v26
  | 6 => v26
  | 7 => v26
  | 8 => v26
  | 9 => v26
  | 10 => v26
  | 11 => v26
  | _ => fun _ => 0
def v31 : Nat→Nat := fun i => [1,2,3,4,5,6,7,8,9,10].getD i 0
def v32 : Nat→Nat := fun i => [1,3,5,7,9,10,11,12,13,14].getD i 0
def v33 : Nat→Nat := fun i => [1,8,15,22,25,27,29,31,33,35].getD i 0
def v34 : Nat→Nat := fun i => [1,8,15,22,25,28,31,34,37,39].getD i 0
def v35 : Nat→Nat := fun i => [1,8,15,22,26,30,34,38,41,43].getD i 0
def p15 : Nat→Nat→Nat
  | 0 => v31
  | 1 => v32
  | 2 => v30
  | 3 => v33
  | 4 => v34
  | 5 => v35
  | 6 => v26
  | 7 => v26
  | 8 => v26
  | 9 => v26
  | 10 => v26
  | 11 => v26
  | _ => fun _ => 0
def v36 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,18].getD i 0
def v37 : Nat→Nat := fun i => [1,8,15,22,25,28,31,34,37,40].getD i 0
def v38 : Nat→Nat := fun i => [1,8,15,22,26,30,34,38,41,44].getD i 0
def v39 : Nat→Nat := fun i => [1,8,15,22,27,32,37,42,45,48].getD i 0
def p16 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v32
  | 3 => v36
  | 4 => v33
  | 5 => v33
  | 6 => v34
  | 7 => v34
  | 8 => v37
  | 9 => v38
  | 10 => v39
  | 11 => v39
  | _ => fun _ => 0
def v40 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,19].getD i 0
def v41 : Nat→Nat := fun i => [1,4,7,10,13,15,17,19,21,23].getD i 0
def v42 : Nat→Nat := fun i => [1,5,9,13,17,19,21,23,25,27].getD i 0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v36
  | 5 => v40
  | 6 => v41
  | 7 => v42
  | 8 => v34
  | 9 => v34
  | 10 => v37
  | 11 => v37
  | _ => fun _ => 0
def v43 : Nat→Nat := fun i => [1,4,7,10,13,16,19,22,25,27].getD i 0
def v44 : Nat→Nat := fun i => [1,5,9,13,17,20,23,26,29,31].getD i 0
def p18 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v40
  | 7 => v40
  | 8 => v41
  | 9 => v41
  | 10 => v43
  | 11 => v44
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
  | 10 => v41
  | 11 => v41
  | _ => fun _ => 0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p12
  | 1 => p13
  | 2 => p14
  | 3 => p15
  | 4 => p16
  | 5 => p17
  | 6 => p18
  | 7 => p19
  | _ => fun _ _ => 0
def p20 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v25
  | 2 => v23
  | 3 => v23
  | 4 => v23
  | 5 => v23
  | 6 => v23
  | 7 => v23
  | 8 => v23
  | 9 => v23
  | 10 => v23
  | 11 => v23
  | _ => fun _ => 0
def p21 : Nat→Nat→Nat
  | 0 => v29
  | 1 => v30
  | 2 => v25
  | 3 => v25
  | 4 => v26
  | 5 => v27
  | 6 => v23
  | 7 => v23
  | 8 => v23
  | 9 => v23
  | 10 => v23
  | 11 => v23
  | _ => fun _ => 0
def p22 : Nat→Nat→Nat
  | 0 => v31
  | 1 => v32
  | 2 => v30
  | 3 => v33
  | 4 => v25
  | 5 => v25
  | 6 => v26
  | 7 => v26
  | 8 => v26
  | 9 => v27
  | 10 => v28
  | 11 => v28
  | _ => fun _ => 0
def p23 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v32
  | 3 => v36
  | 4 => v33
  | 5 => v33
  | 6 => v34
  | 7 => v35
  | 8 => v26
  | 9 => v26
  | 10 => v26
  | 11 => v26
  | _ => fun _ => 0
def p24 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v36
  | 5 => v40
  | 6 => v33
  | 7 => v33
  | 8 => v34
  | 9 => v34
  | 10 => v37
  | 11 => v38
  | _ => fun _ => 0
def p25 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v40
  | 7 => v40
  | 8 => v41
  | 9 => v42
  | 10 => v34
  | 11 => v34
  | _ => fun _ => 0
def s4 : Nat→Nat→Nat→Nat
  | 0 => p12
  | 1 => p12
  | 2 => p20
  | 3 => p21
  | 4 => p22
  | 5 => p23
  | 6 => p24
  | 7 => p25
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | _ => fun _ _ _ => 0
end Cached8101.Cross.BlockBudget.BankA10
