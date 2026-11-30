import PEqualNP.Research.L_meta_8101.L_meta_8101_P13TightEnvelope
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12QuadCheck
namespace Cached8101.Cross.BlockBudget.Deposit6A10
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
def v0 (o:Nat) : Nat := [1,1,1,1,1,1,1,1,1].getD o 0
def p0 : Nat→Nat→Nat
  | 0 => v0
  | 1 => v0
  | 2 => v0
  | 3 => v0
  | 4 => v0
  | 5 => v0
  | 6 => v0
  | 7 => v0
  | _ => fun _=>0
def v1 (o:Nat) : Nat := [0,0,0,0,0,0,0,0,0].getD o 0
def p1 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | _ => fun _=>0
def s0 : Nat→Nat→Nat→Nat
  | 0 => p0
  | 1 => p1
  | 2 => p1
  | 3 => p1
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | _ => fun _ _=>0
def v2 (o:Nat) : Nat := [1,7,13,19,19,19,19,19,19].getD o 0
def p2 : Nat→Nat→Nat
  | 0 => v2
  | 1 => v2
  | 2 => v2
  | 3 => v2
  | 4 => v2
  | 5 => v2
  | 6 => v2
  | 7 => v2
  | _ => fun _=>0
def v3 (o:Nat) : Nat := [1,2,3,4,4,4,4,4,4].getD o 0
def v4 (o:Nat) : Nat := [1,3,5,7,7,7,7,7,7].getD o 0
def v5 (o:Nat) : Nat := [1,4,7,10,10,10,10,10,10].getD o 0
def v6 (o:Nat) : Nat := [1,5,9,13,13,13,13,13,13].getD o 0
def p3 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
  | 2 => v5
  | 3 => v6
  | 4 => v6
  | 5 => v6
  | 6 => v6
  | 7 => v6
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
  | _ => fun _=>0
def s1 : Nat→Nat→Nat→Nat
  | 0 => p2
  | 1 => p3
  | 2 => p4
  | 3 => p5
  | 4 => p1
  | 5 => p1
  | 6 => p1
  | _ => fun _ _=>0
def v7 (o:Nat) : Nat := [1,7,13,19,25,31,37,37,37].getD o 0
def p6 : Nat→Nat→Nat
  | 0 => v7
  | 1 => v7
  | 2 => v7
  | 3 => v7
  | 4 => v7
  | 5 => v7
  | 6 => v7
  | 7 => v7
  | _ => fun _=>0
def v8 (o:Nat) : Nat := [1,7,13,19,20,21,22,22,22].getD o 0
def v9 (o:Nat) : Nat := [1,7,13,19,21,23,25,25,25].getD o 0
def v10 (o:Nat) : Nat := [1,7,13,19,22,25,28,28,28].getD o 0
def v11 (o:Nat) : Nat := [1,7,13,19,23,27,31,31,31].getD o 0
def p7 : Nat→Nat→Nat
  | 0 => v8
  | 1 => v9
  | 2 => v10
  | 3 => v11
  | 4 => v11
  | 5 => v11
  | 6 => v11
  | 7 => v11
  | _ => fun _=>0
def v12 (o:Nat) : Nat := [1,2,3,4,5,6,7,7,7].getD o 0
def v13 (o:Nat) : Nat := [1,3,5,7,8,9,10,10,10].getD o 0
def p8 : Nat→Nat→Nat
  | 0 => v12
  | 1 => v13
  | 2 => v9
  | 3 => v9
  | 4 => v10
  | 5 => v10
  | 6 => v10
  | 7 => v10
  | _ => fun _=>0
def v14 (o:Nat) : Nat := [1,3,5,7,9,11,13,13,13].getD o 0
def v15 (o:Nat) : Nat := [1,4,7,10,12,14,16,16,16].getD o 0
def v16 (o:Nat) : Nat := [1,5,9,13,15,17,19,19,19].getD o 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v13
  | 3 => v14
  | 4 => v15
  | 5 => v16
  | 6 => v10
  | 7 => v10
  | _ => fun _=>0
def p10 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v14
  | 5 => v14
  | 6 => v15
  | 7 => v15
  | _ => fun _=>0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p6
  | 1 => p7
  | 2 => p8
  | 3 => p9
  | 4 => p10
  | 5 => p1
  | 6 => p1
  | _ => fun _ _=>0
def v17 (o:Nat) : Nat := [1,7,13,19,25,31,37,43,49].getD o 0
def p11 : Nat→Nat→Nat
  | 0 => v17
  | 1 => v17
  | 2 => v17
  | 3 => v17
  | 4 => v17
  | 5 => v17
  | 6 => v17
  | 7 => v17
  | _ => fun _=>0
def v18 (o:Nat) : Nat := [1,7,13,19,25,31,37,38,39].getD o 0
def v19 (o:Nat) : Nat := [1,7,13,19,25,31,37,39,41].getD o 0
def v20 (o:Nat) : Nat := [1,7,13,19,25,31,37,40,43].getD o 0
def v21 (o:Nat) : Nat := [1,7,13,19,25,31,37,41,45].getD o 0
def p12 : Nat→Nat→Nat
  | 0 => v18
  | 1 => v19
  | 2 => v20
  | 3 => v21
  | 4 => v21
  | 5 => v21
  | 6 => v21
  | 7 => v21
  | _ => fun _=>0
def v22 (o:Nat) : Nat := [1,7,13,19,20,21,22,23,24].getD o 0
def v23 (o:Nat) : Nat := [1,7,13,19,21,23,25,26,27].getD o 0
def p13 : Nat→Nat→Nat
  | 0 => v22
  | 1 => v23
  | 2 => v19
  | 3 => v19
  | 4 => v20
  | 5 => v20
  | 6 => v20
  | 7 => v20
  | _ => fun _=>0
def v24 (o:Nat) : Nat := [1,2,3,4,5,6,7,8,9].getD o 0
def v25 (o:Nat) : Nat := [1,3,5,7,8,9,10,11,12].getD o 0
def v26 (o:Nat) : Nat := [1,7,13,19,21,23,25,27,29].getD o 0
def v27 (o:Nat) : Nat := [1,7,13,19,22,25,28,30,32].getD o 0
def v28 (o:Nat) : Nat := [1,7,13,19,23,27,31,33,35].getD o 0
def p14 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v25
  | 2 => v23
  | 3 => v26
  | 4 => v27
  | 5 => v28
  | 6 => v20
  | 7 => v20
  | _ => fun _=>0
def v29 (o:Nat) : Nat := [1,3,5,7,9,11,13,14,15].getD o 0
def p15 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v25
  | 3 => v29
  | 4 => v26
  | 5 => v26
  | 6 => v27
  | 7 => v27
  | _ => fun _=>0
def v30 (o:Nat) : Nat := [1,3,5,7,9,11,13,15,17].getD o 0
def v31 (o:Nat) : Nat := [1,4,7,10,12,14,16,18,20].getD o 0
def v32 (o:Nat) : Nat := [1,5,9,13,15,17,19,21,23].getD o 0
def p16 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v29
  | 5 => v30
  | 6 => v31
  | 7 => v32
  | _ => fun _=>0
def p17 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v30
  | 7 => v30
  | _ => fun _=>0
def s3 : Nat→Nat→Nat→Nat
  | 0 => p11
  | 1 => p12
  | 2 => p13
  | 3 => p14
  | 4 => p15
  | 5 => p16
  | 6 => p17
  | _ => fun _ _=>0
def p18 : Nat→Nat→Nat
  | 0 => v18
  | 1 => v19
  | 2 => v17
  | 3 => v17
  | 4 => v17
  | 5 => v17
  | 6 => v17
  | 7 => v17
  | _ => fun _=>0
def p19 : Nat→Nat→Nat
  | 0 => v22
  | 1 => v23
  | 2 => v19
  | 3 => v19
  | 4 => v20
  | 5 => v21
  | 6 => v17
  | 7 => v17
  | _ => fun _=>0
def p20 : Nat→Nat→Nat
  | 0 => v24
  | 1 => v25
  | 2 => v23
  | 3 => v26
  | 4 => v19
  | 5 => v19
  | 6 => v20
  | 7 => v20
  | _ => fun _=>0
def p21 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v25
  | 3 => v29
  | 4 => v26
  | 5 => v26
  | 6 => v27
  | 7 => v28
  | _ => fun _=>0
def p22 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v29
  | 5 => v30
  | 6 => v26
  | 7 => v26
  | _ => fun _=>0
def s4 : Nat→Nat→Nat→Nat
  | 0 => p11
  | 1 => p11
  | 2 => p18
  | 3 => p19
  | 4 => p20
  | 5 => p21
  | 6 => p22
  | _ => fun _ _=>0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | 3 => s3
  | 4 => s4
  | _=>fun _ _ _=>0
def At (h:Nat) : Prop := ∀n:Fin (min 3 h+1),∀o:Fin (min 3 (10-h)+1),Deposit 10 6 3 n h o → en n h≤7 → o.val≤8 → ∀j:Fin 4,∀v:Fin (6-n.val+1),∀e:Fin (7-en n h+1),∀b:Fin (8-o.val+1),0<bound j v e b → bound j v e b+h*o.val≤bound (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val)
instance (h:Nat):Decidable (At h):=by unfold At; infer_instance

end Cached8101.Cross.BlockBudget.Deposit6A10
namespace Cached8101.Cross.BlockBudget.Deposit6A10
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem h0 : At 0:=by decide +kernel
theorem h1 : At 1:=by decide +kernel
theorem h2 : At 2:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit6A10
namespace Cached8101.Cross.BlockBudget.Deposit6A10
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem h3 : At 3:=by decide +kernel
theorem h4 : At 4:=by decide +kernel
theorem h5 : At 5:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit6A10
namespace Cached8101.Cross.BlockBudget.Deposit6A10
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem h6 : At 6:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit6A10
namespace Cached8101.Cross.BlockBudget.Deposit6A10
set_option maxHeartbeats 80000000
set_option maxRecDepth 150000
theorem checked : BankOK bound 10 6 3 4 7 8:=by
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
theorem mono : ∀z:Fin 8,∀o:Fin 9,BankMon bound 4 6 z o:=by decide +kernel

end Cached8101.Cross.BlockBudget.Deposit6A10
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000
theorem sixOutside:BankOutside Deposit6A10.bound 4 6 7 8:=by decide +kernel

end Cached8101.Cross.BlockBudget
