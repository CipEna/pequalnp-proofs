import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget.TwelveA10
set_option maxHeartbeats 30000000
set_option maxRecDepth 100000
def v0 : Nat→Nat := fun i => [1,1,1].getD i 0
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
def v1 : Nat→Nat := fun i => [0,0,0].getD i 0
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
def v2 : Nat→Nat := fun i => [1,8,15].getD i 0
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
def v3 : Nat→Nat := fun i => [1,2,3].getD i 0
def v4 : Nat→Nat := fun i => [1,3,5].getD i 0
def v5 : Nat→Nat := fun i => [1,4,7].getD i 0
def v6 : Nat→Nat := fun i => [1,5,9].getD i 0
def v7 : Nat→Nat := fun i => [1,6,11].getD i 0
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
  | 12 => v7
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
def p6 : Nat→Nat→Nat
  | 0 => v3
  | 1 => v4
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
def p7 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v4
  | 3 => v4
  | 4 => v5
  | 5 => v6
  | 6 => v2
  | 7 => v2
  | 8 => v2
  | 9 => v2
  | 10 => v2
  | 11 => v2
  | 12 => v2
  | _ => fun _ => 0
def p8 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v4
  | 5 => v4
  | 6 => v5
  | 7 => v5
  | 8 => v5
  | 9 => v6
  | 10 => v7
  | 11 => v7
  | 12 => v7
  | _ => fun _ => 0
def p9 : Nat→Nat→Nat
  | 0 => v1
  | 1 => v1
  | 2 => v1
  | 3 => v1
  | 4 => v1
  | 5 => v1
  | 6 => v1
  | 7 => v1
  | 8 => v5
  | 9 => v5
  | 10 => v5
  | 11 => v5
  | 12 => v5
  | _ => fun _ => 0
def p10 : Nat→Nat→Nat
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
  | 12 => v5
  | _ => fun _ => 0
def s2 : Nat→Nat→Nat→Nat
  | 0 => p2
  | 1 => p2
  | 2 => p6
  | 3 => p7
  | 4 => p8
  | 5 => p9
  | 6 => p10
  | 7 => p1
  | _ => fun _ _ => 0
def bound : Bank
  | 0 => s0
  | 1 => s1
  | 2 => s2
  | _ => fun _ _ _ => 0
end Cached8101.Cross.BlockBudget.TwelveA10
