import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.BankA9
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
def v2 : Nat→Nat := fun i => [1,8,15,19,21,21,21,21,21,21].getD i 0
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
def v8 : Nat→Nat := fun i => [1,8,15,22,29,33,37,39,41,41].getD i 0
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
def v9 : Nat→Nat := fun i => [1,8,15,19,21,22,23,24,25,25].getD i 0
def v10 : Nat→Nat := fun i => [1,8,15,19,21,23,25,27,29,29].getD i 0
def v11 : Nat→Nat := fun i => [1,8,15,19,22,25,28,31,33,33].getD i 0
def v12 : Nat→Nat := fun i => [1,8,15,19,23,27,31,35,37,37].getD i 0
def v13 : Nat→Nat := fun i => [1,8,15,20,25,30,35,39,41,41].getD i 0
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
def v16 : Nat→Nat := fun i => [1,8,15,19,22,25,29,33,37,37].getD i 0
def v17 : Nat→Nat := fun i => [1,8,15,19,22,26,31,36,41,41].getD i 0
def p8 : Nat→Nat→Nat
  | 0 => v14
  | 1 => v15
  | 2 => v10
  | 3 => v10
  | 4 => v11
  | 5 => v11
  | 6 => v11
  | 7 => v16
  | 8 => v17
  | 9 => v17
  | 10 => v17
  | 11 => v17
  | _ => fun _ => 0
def v18 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,17].getD i 0
def v19 : Nat→Nat := fun i => [1,4,7,10,13,15,17,19,21,21].getD i 0
def v20 : Nat→Nat := fun i => [1,5,9,13,17,19,21,23,25,25].getD i 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v15
  | 3 => v18
  | 4 => v19
  | 5 => v20
  | 6 => v11
  | 7 => v11
  | 8 => v11
  | 9 => v11
  | 10 => v11
  | 11 => v11
  | _ => fun _ => 0
def v21 : Nat→Nat := fun i => [1,4,7,10,13,16,19,22,25,25].getD i 0
def v22 : Nat→Nat := fun i => [1,5,9,13,17,20,23,26,29,29].getD i 0
def v23 : Nat→Nat := fun i => [1,6,11,16,21,24,27,30,33,33].getD i 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v18
  | 5 => v18
  | 6 => v19
  | 7 => v19
  | 8 => v21
  | 9 => v22
  | 10 => v23
  | 11 => v23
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
  | 8 => v19
  | 9 => v19
  | 10 => v21
  | 11 => v21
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
def v24 : Nat→Nat := fun i => [1,8,15,22,29,36,43,47,51,55].getD i 0
def p12 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v24
  | 2 => v24
  | 3 => v24
  | 4 => v24
  | 5 => v24
  | 6 => v24
  | 7 => v24
  | 8 => v24
  | 9 => v24
  | 10 => v24
  | 11 => v24
  | _ => fun _ => 0
def v25 : Nat→Nat := fun i => [1,8,15,22,29,33,37,39,41,42].getD i 0
def v26 : Nat→Nat := fun i => [1,8,15,22,29,33,37,39,41,43].getD i 0
def v27 : Nat→Nat := fun i => [1,8,15,22,29,33,37,40,43,46].getD i 0
def v28 : Nat→Nat := fun i => [1,8,15,22,29,33,37,41,45,49].getD i 0
def v29 : Nat→Nat := fun i => [1,8,15,22,29,34,39,44,49,53].getD i 0
def p13 : Nat→Nat→Nat
  | 0 => v25
  | 1 => v26
  | 2 => v27
  | 3 => v28
  | 4 => v29
  | 5 => v29
  | 6 => v29
  | 7 => v29
  | 8 => v29
  | 9 => v29
  | 10 => v29
  | 11 => v29
  | _ => fun _ => 0
def v30 : Nat→Nat := fun i => [1,8,15,19,21,22,23,24,25,26].getD i 0
def v31 : Nat→Nat := fun i => [1,8,15,19,21,23,25,27,29,30].getD i 0
def v32 : Nat→Nat := fun i => [1,8,15,22,29,33,37,40,43,47].getD i 0
def v33 : Nat→Nat := fun i => [1,8,15,22,29,33,37,40,45,50].getD i 0
def p14 : Nat→Nat→Nat
  | 0 => v30
  | 1 => v31
  | 2 => v26
  | 3 => v26
  | 4 => v27
  | 5 => v27
  | 6 => v27
  | 7 => v32
  | 8 => v33
  | 9 => v33
  | 10 => v33
  | 11 => v33
  | _ => fun _ => 0
def v34 : Nat→Nat := fun i => [1,2,3,4,5,6,7,8,9,10].getD i 0
def v35 : Nat→Nat := fun i => [1,3,5,7,9,10,11,12,13,14].getD i 0
def v36 : Nat→Nat := fun i => [1,8,15,19,21,23,25,27,29,31].getD i 0
def v37 : Nat→Nat := fun i => [1,8,15,19,22,25,28,31,33,35].getD i 0
def v38 : Nat→Nat := fun i => [1,8,15,19,23,27,31,35,37,39].getD i 0
def p15 : Nat→Nat→Nat
  | 0 => v34
  | 1 => v35
  | 2 => v31
  | 3 => v36
  | 4 => v37
  | 5 => v38
  | 6 => v27
  | 7 => v27
  | 8 => v27
  | 9 => v27
  | 10 => v27
  | 11 => v27
  | _ => fun _ => 0
def v39 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,18].getD i 0
def v40 : Nat→Nat := fun i => [1,8,15,19,22,25,28,31,34,37].getD i 0
def v41 : Nat→Nat := fun i => [1,8,15,19,23,27,31,35,38,41].getD i 0
def v42 : Nat→Nat := fun i => [1,8,15,20,25,30,35,39,42,45].getD i 0
def p16 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v35
  | 3 => v39
  | 4 => v36
  | 5 => v36
  | 6 => v37
  | 7 => v37
  | 8 => v40
  | 9 => v41
  | 10 => v42
  | 11 => v42
  | _ => fun _ => 0
def v43 : Nat→Nat := fun i => [1,3,5,7,9,11,13,15,17,19].getD i 0
def v44 : Nat→Nat := fun i => [1,4,7,10,13,15,17,19,21,23].getD i 0
def v45 : Nat→Nat := fun i => [1,5,9,13,17,19,21,23,25,27].getD i 0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v39
  | 5 => v43
  | 6 => v44
  | 7 => v45
  | 8 => v37
  | 9 => v37
  | 10 => v40
  | 11 => v40
  | _ => fun _ => 0
def v46 : Nat→Nat := fun i => [1,4,7,10,13,16,19,22,25,27].getD i 0
def v47 : Nat→Nat := fun i => [1,5,9,13,17,20,23,26,29,31].getD i 0
def p18 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v43
  | 7 => v43
  | 8 => v44
  | 9 => v44
  | 10 => v46
  | 11 => v47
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
  | 10 => v44
  | 11 => v44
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
def v48 : Nat→Nat := fun i => [1,8,15,22,29,36,43,50,57,61].getD i 0
def p20 : Nat→Nat→Nat
  | 0 => v48
  | 1 => v48
  | 2 => v48
  | 3 => v48
  | 4 => v48
  | 5 => v48
  | 6 => v48
  | 7 => v48
  | 8 => v48
  | 9 => v48
  | 10 => v48
  | 11 => v48
  | _ => fun _ => 0
def v49 : Nat→Nat := fun i => [1,8,15,22,29,36,43,48,53,58].getD i 0
def p21 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v24
  | 2 => v24
  | 3 => v24
  | 4 => v49
  | 5 => v49
  | 6 => v49
  | 7 => v49
  | 8 => v49
  | 9 => v49
  | 10 => v49
  | 11 => v49
  | _ => fun _ => 0
def p22 : Nat→Nat→Nat
  | 0 => v25
  | 1 => v26
  | 2 => v24
  | 3 => v24
  | 4 => v24
  | 5 => v24
  | 6 => v24
  | 7 => v24
  | 8 => v24
  | 9 => v24
  | 10 => v24
  | 11 => v24
  | _ => fun _ => 0
def p23 : Nat→Nat→Nat
  | 0 => v30
  | 1 => v31
  | 2 => v26
  | 3 => v26
  | 4 => v27
  | 5 => v28
  | 6 => v24
  | 7 => v24
  | 8 => v24
  | 9 => v24
  | 10 => v24
  | 11 => v24
  | _ => fun _ => 0
def p24 : Nat→Nat→Nat
  | 0 => v34
  | 1 => v35
  | 2 => v31
  | 3 => v36
  | 4 => v26
  | 5 => v26
  | 6 => v27
  | 7 => v27
  | 8 => v27
  | 9 => v28
  | 10 => v29
  | 11 => v29
  | _ => fun _ => 0
def p25 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v35
  | 3 => v39
  | 4 => v36
  | 5 => v36
  | 6 => v37
  | 7 => v38
  | 8 => v27
  | 9 => v27
  | 10 => v27
  | 11 => v27
  | _ => fun _ => 0
def p26 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v39
  | 5 => v43
  | 6 => v36
  | 7 => v36
  | 8 => v37
  | 9 => v37
  | 10 => v40
  | 11 => v41
  | _ => fun _ => 0
def p27 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v43
  | 7 => v43
  | 8 => v44
  | 9 => v45
  | 10 => v37
  | 11 => v37
  | _ => fun _ => 0
def s4 : Nat→Nat→Nat→Nat
  | 0 => p20
  | 1 => p21
  | 2 => p22
  | 3 => p23
  | 4 => p24
  | 5 => p25
  | 6 => p26
  | 7 => p27
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | _ => fun _ _ _ => 0
end Cached8101.Cross.BlockBudget.BankA9
