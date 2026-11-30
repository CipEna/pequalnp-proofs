import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Envelope
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12QuadCheck
namespace Cached8101.Cross.BlockBudget.Deposit7A7
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
def v0 (o:Nat) : Nat := [1,1,1,1,1,1,1,1,1,1].getD o 0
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
  | 13 => v0
  | 14 => v0
  | 15 => v0
  | _ => fun _=>0
def v1 (o:Nat) : Nat := [0,0,0,0,0,0,0,0,0,0].getD o 0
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
  | 13 => v1
  | 14 => v1
  | 15 => v1
  | _ => fun _=>0
def s0 : Nat→Nat→Nat→Nat
  | 0 => p0
  | 1 => p1
  | 2 => p1
  | 3 => p1
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | 7 => p1
  | _ => fun _ _=>0
def v2 (o:Nat) : Nat := [1,7,11,13,13,13,13,13,13,13].getD o 0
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
  | 13 => v2
  | 14 => v2
  | 15 => v2
  | _ => fun _=>0
def v3 (o:Nat) : Nat := [1,2,3,4,4,4,4,4,4,4].getD o 0
def v4 (o:Nat) : Nat := [1,3,5,7,7,7,7,7,7,7].getD o 0
def v5 (o:Nat) : Nat := [1,4,7,10,10,10,10,10,10,10].getD o 0
def v6 (o:Nat) : Nat := [1,5,9,13,13,13,13,13,13,13].getD o 0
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
  | 13 => v6
  | 14 => v6
  | 15 => v6
  | _ => fun _=>0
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
  | 13 => v5
  | 14 => v5
  | 15 => v5
  | _ => fun _=>0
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
  | 13 => v5
  | 14 => v5
  | 15 => v5
  | _ => fun _=>0
def s1 : Nat→Nat→Nat→Nat
  | 0 => p2
  | 1 => p3
  | 2 => p4
  | 3 => p5
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | 7 => p1
  | _ => fun _ _=>0
def v7 (o:Nat) : Nat := [1,7,13,17,21,23,25,25,25,25].getD o 0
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
  | 13 => v7
  | 14 => v7
  | 15 => v7
  | _ => fun _=>0
def v8 (o:Nat) : Nat := [1,7,11,13,14,15,16,16,16,16].getD o 0
def v9 (o:Nat) : Nat := [1,7,11,13,15,17,19,19,19,19].getD o 0
def v10 (o:Nat) : Nat := [1,7,11,14,17,20,22,22,22,22].getD o 0
def v11 (o:Nat) : Nat := [1,7,11,15,19,23,25,25,25,25].getD o 0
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
  | 13 => v11
  | 14 => v11
  | 15 => v11
  | _ => fun _=>0
def v12 (o:Nat) : Nat := [1,2,3,4,5,6,7,7,7,7].getD o 0
def v13 (o:Nat) : Nat := [1,3,5,7,8,9,10,10,10,10].getD o 0
def v14 (o:Nat) : Nat := [1,7,11,14,17,21,25,25,25,25].getD o 0
def p8 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v10
  | 5 => v10
  | 6 => v14
  | 7 => v14
  | 8 => v14
  | 9 => v14
  | 10 => v14
  | 11 => v14
  | 12 => v14
  | 13 => v14
  | 14 => v14
  | 15 => v14
  | _ => fun _=>0
def v15 (o:Nat) : Nat := [1,3,5,7,9,11,13,13,13,13].getD o 0
def v16 (o:Nat) : Nat := [1,4,7,10,12,14,16,16,16,16].getD o 0
def v17 (o:Nat) : Nat := [1,5,9,13,15,17,19,19,19,19].getD o 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v15
  | 4 => v16
  | 5 => v17
  | 6 => v10
  | 7 => v10
  | 8 => v10
  | 9 => v10
  | 10 => v10
  | 11 => v10
  | 12 => v10
  | 13 => v10
  | 14 => v10
  | 15 => v10
  | _ => fun _=>0
def v18 (o:Nat) : Nat := [1,4,7,10,13,16,19,19,19,19].getD o 0
def v19 (o:Nat) : Nat := [1,5,9,13,16,19,22,22,22,22].getD o 0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v15
  | 5 => v15
  | 6 => v16
  | 7 => v16
  | 8 => v18
  | 9 => v19
  | 10 => v19
  | 11 => v19
  | 12 => v19
  | 13 => v19
  | 14 => v19
  | 15 => v19
  | _ => fun _=>0
def p11 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v16
  | 9 => v16
  | 10 => v18
  | 11 => v18
  | 12 => v18
  | 13 => v18
  | 14 => v18
  | 15 => v18
  | _ => fun _=>0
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
  | 12 => v18
  | 13 => v18
  | 14 => v18
  | 15 => v18
  | _ => fun _=>0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p6
  | 1 => p7
  | 2 => p8
  | 3 => p9
  | 4 => p10
  | 5 => p11
  | 6 => p12
  | 7 => p1
  | _ => fun _ _=>0
def v20 (o:Nat) : Nat := [1,7,13,19,23,27,31,33,35,37].getD o 0
def p13 : Nat→Nat→Nat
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
  | 13 => v20
  | 14 => v20
  | 15 => v20
  | _ => fun _=>0
def v21 (o:Nat) : Nat := [1,7,13,17,21,23,25,26,27,28].getD o 0
def v22 (o:Nat) : Nat := [1,7,13,17,21,23,25,27,29,31].getD o 0
def v23 (o:Nat) : Nat := [1,7,13,17,21,24,27,30,32,34].getD o 0
def v24 (o:Nat) : Nat := [1,7,13,17,21,25,29,33,35,37].getD o 0
def p14 : Nat→Nat→Nat
  | 0 => v21
  | 1 => v22
  | 2 => v23
  | 3 => v24
  | 4 => v24
  | 5 => v24
  | 6 => v24
  | 7 => v24
  | 8 => v24
  | 9 => v24
  | 10 => v24
  | 11 => v24
  | 12 => v24
  | 13 => v24
  | 14 => v24
  | 15 => v24
  | _ => fun _=>0
def v25 (o:Nat) : Nat := [1,7,11,13,14,15,16,17,18,19].getD o 0
def v26 (o:Nat) : Nat := [1,7,11,13,15,17,19,20,21,22].getD o 0
def v27 (o:Nat) : Nat := [1,7,13,17,21,24,27,31,35,37].getD o 0
def p15 : Nat→Nat→Nat
  | 0 => v25
  | 1 => v26
  | 2 => v22
  | 3 => v22
  | 4 => v23
  | 5 => v23
  | 6 => v27
  | 7 => v27
  | 8 => v27
  | 9 => v27
  | 10 => v27
  | 11 => v27
  | 12 => v27
  | 13 => v27
  | 14 => v27
  | 15 => v27
  | _ => fun _=>0
def v28 (o:Nat) : Nat := [1,2,3,4,5,6,7,8,9,10].getD o 0
def v29 (o:Nat) : Nat := [1,3,5,7,8,9,10,11,12,13].getD o 0
def v30 (o:Nat) : Nat := [1,7,11,13,15,17,19,21,23,25].getD o 0
def v31 (o:Nat) : Nat := [1,7,11,14,17,20,22,24,26,28].getD o 0
def v32 (o:Nat) : Nat := [1,7,11,15,19,23,25,27,29,31].getD o 0
def v33 (o:Nat) : Nat := [1,7,13,17,21,24,27,30,33,37].getD o 0
def p16 : Nat→Nat→Nat
  | 0 => v28
  | 1 => v29
  | 2 => v26
  | 3 => v30
  | 4 => v31
  | 5 => v32
  | 6 => v23
  | 7 => v23
  | 8 => v23
  | 9 => v33
  | 10 => v33
  | 11 => v33
  | 12 => v33
  | 13 => v33
  | 14 => v33
  | 15 => v33
  | _ => fun _=>0
def v34 (o:Nat) : Nat := [1,3,5,7,9,11,13,14,15,16].getD o 0
def v35 (o:Nat) : Nat := [1,7,11,14,17,21,25,27,29,31].getD o 0
def v36 (o:Nat) : Nat := [1,7,11,15,19,23,26,29,32,34].getD o 0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v29
  | 3 => v34
  | 4 => v30
  | 5 => v30
  | 6 => v31
  | 7 => v31
  | 8 => v35
  | 9 => v36
  | 10 => v36
  | 11 => v36
  | 12 => v36
  | 13 => v36
  | 14 => v36
  | 15 => v36
  | _ => fun _=>0
def v37 (o:Nat) : Nat := [1,3,5,7,9,11,13,15,17,19].getD o 0
def v38 (o:Nat) : Nat := [1,4,7,10,12,14,16,18,20,22].getD o 0
def v39 (o:Nat) : Nat := [1,5,9,13,15,17,19,21,23,25].getD o 0
def v40 (o:Nat) : Nat := [1,7,11,14,17,20,23,26,29,31].getD o 0
def v41 (o:Nat) : Nat := [1,7,11,14,17,21,25,28,31,34].getD o 0
def p18 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v34
  | 5 => v37
  | 6 => v38
  | 7 => v39
  | 8 => v31
  | 9 => v31
  | 10 => v40
  | 11 => v40
  | 12 => v41
  | 13 => v41
  | 14 => v41
  | 15 => v41
  | _ => fun _=>0
def v42 (o:Nat) : Nat := [1,4,7,10,13,16,19,21,23,25].getD o 0
def v43 (o:Nat) : Nat := [1,5,9,13,16,19,22,24,26,28].getD o 0
def p19 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v37
  | 7 => v37
  | 8 => v38
  | 9 => v38
  | 10 => v42
  | 11 => v43
  | 12 => v40
  | 13 => v40
  | 14 => v40
  | 15 => v40
  | _ => fun _=>0
def v44 (o:Nat) : Nat := [1,4,7,10,13,16,19,22,25,28].getD o 0
def v45 (o:Nat) : Nat := [1,5,9,13,16,19,22,25,28,31].getD o 0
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
  | 10 => v38
  | 11 => v38
  | 12 => v42
  | 13 => v42
  | 14 => v44
  | 15 => v45
  | _ => fun _=>0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p13
  | 1 => p14
  | 2 => p15
  | 3 => p16
  | 4 => p17
  | 5 => p18
  | 6 => p19
  | 7 => p20
  | _ => fun _ _=>0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | _=>fun _ _ _=>0
def At (h:Nat) : Prop := ∀n:Fin (min 3 h+1),∀o:Fin (min 3 (7-h)+1),Deposit 7 7 3 n h o → en n h≤15 → o.val≤9 → ∀j:Fin 3,∀v:Fin (7-n.val+1),∀e:Fin (15-en n h+1),∀b:Fin (9-o.val+1),0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h:Nat):Decidable (At h):=by unfold At; infer_instance

end Cached8101.Cross.BlockBudget.Deposit7A7

namespace Cached8101.Cross.BlockBudget.Deposit7A7
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem h0 : At 0:=by decide +kernel
theorem h1 : At 1:=by decide +kernel
theorem h2 : At 2:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit7A7

namespace Cached8101.Cross.BlockBudget.Deposit7A7
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem h3 : At 3:=by decide +kernel
theorem h4 : At 4:=by decide +kernel
theorem h5 : At 5:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit7A7

namespace Cached8101.Cross.BlockBudget.Deposit7A7
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem h6 : At 6:=by decide +kernel
theorem h7 : At 7:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit7A7

namespace Cached8101.Cross.BlockBudget.Deposit7A7
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem checked : BankOK bound 7 7 3 3 15 9:=by
  constructor
  · decide +kernel
  · intro h; change At h.val; fin_cases h
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
theorem mono : ∀z:Fin 16,∀o:Fin 10,BankMon bound 3 7 z o:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit7A7


namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 10000000
theorem sevenOutside7:BankOutside Deposit7A7.bound 3 7 15 9:=by decide +kernel
end Cached8101.Cross.BlockBudget
