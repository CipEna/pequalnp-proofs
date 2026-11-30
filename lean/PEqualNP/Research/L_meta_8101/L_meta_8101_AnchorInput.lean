import PEqualNP.Defs

namespace Cached8101.SixAnchor

set_option maxRecDepth 16000
set_option linter.unusedVariables false
theorem neg2 {p : Prop} (h : p) : ¬¬p := fun bad => bad h

theorem u1x0 {p0 : Prop} (h : p0)  : p0 :=
  h

theorem u2x0 {p0 p1 : Prop} (h : p0 ∨ p1) (n1 : ¬ p1) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (False.elim (n1 rest))))

theorem u2x1 {p0 p1 : Prop} (h : p0 ∨ p1) (n0 : ¬ p0) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => rest))

theorem u2x2 {p0 p1 : Prop} (h : p0 ∨ p1) (n0 : ¬ p0) (n1 : ¬ p1) : False :=
  (Or.elim h n0 (fun rest => (n1 rest)))

theorem u3x0 {p0 p1 p2 : Prop} (h : p0 ∨ p1 ∨ p2) (n1 : ¬ p1) (n2 : ¬ p2) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (False.elim (n2 rest))))))

theorem u3x1 {p0 p1 p2 : Prop} (h : p0 ∨ p1 ∨ p2) (n0 : ¬ p0) (n2 : ¬ p2) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n2 rest))))))

theorem u3x2 {p0 p1 p2 : Prop} (h : p0 ∨ p1 ∨ p2) (n0 : ¬ p0) (n1 : ¬ p1) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => rest))))

theorem u3x3 {p0 p1 p2 : Prop} (h : p0 ∨ p1 ∨ p2) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (n2 rest)))))

theorem u4x0 {p0 p1 p2 p3 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (False.elim (n3 rest))))))))

theorem u4x1 {p0 p1 p2 p3 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (False.elim (n3 rest))))))))

theorem u4x2 {p0 p1 p2 p3 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n3 rest))))))))

theorem u4x3 {p0 p1 p2 p3 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => rest))))))

theorem u4x4 {p0 p1 p2 p3 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (n3 rest)))))))

theorem u5x0 {p0 p1 p2 p3 p4 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (False.elim (n4 rest))))))))))

theorem u5x1 {p0 p1 p2 p3 p4 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (False.elim (n4 rest))))))))))

theorem u5x2 {p0 p1 p2 p3 p4 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (False.elim (n4 rest))))))))))

theorem u5x3 {p0 p1 p2 p3 p4 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n4 rest))))))))))

theorem u5x4 {p0 p1 p2 p3 p4 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => rest))))))))

theorem u5x5 {p0 p1 p2 p3 p4 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (n4 rest)))))))))

theorem u6x0 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (False.elim (n5 rest))))))))))))

theorem u6x1 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (False.elim (n5 rest))))))))))))

theorem u6x2 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (False.elim (n5 rest))))))))))))

theorem u6x5 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => rest))))))))))

theorem u6x6 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (n5 rest)))))))))))

theorem u7x0 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x1 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x2 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x7 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (n6 rest)))))))))))))

theorem u8x0 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u9x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c10 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c11 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c22 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 14 ∨ ¬ v 16
  c36 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21
  c41 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 23
  c42 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 21 ∨ ¬ v 24
  c51 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 27
  c52 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 28
  c53 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 26 ∨ ¬ v 29
  c54 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 30
  c55 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 27 ∨ ¬ v 28
  c56 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 27 ∨ ¬ v 29
  c58 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 28 ∨ ¬ v 29
  c66 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 32 ∨ ¬ v 33
  c67 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 34
  c68 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 35
  c70 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 34
  c71 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 35
  c72 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 36
  c81 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 39
  c82 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 40
  c83 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 41
  c84 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 42
  c85 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 39 ∨ ¬ v 40
  c86 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 41
  c87 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 42
  c88 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 41
  c89 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 42
  c93 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 16
  c104 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 18
  c107 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21
  c116 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23
  c122 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27
  c123 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28
  c124 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29
  c130 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28
  c132 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30
  c133 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29
  c134 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30
  c137 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 33
  c138 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 34
  c139 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 35
  c140 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 36
  c145 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 34
  c152 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 39
  c153 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40
  c155 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 42
  c160 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 40
  c161 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 41
  c163 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 41
  c164 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 42
  c166 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 20
  c173 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 23
  c181 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 26
  c183 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 28
  c184 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 29
  c187 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 28
  c188 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 29
  c189 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 30
  c194 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 30
  c196 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 32
  c198 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 34
  c199 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 35
  c200 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36
  c202 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 34
  c203 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 35
  c204 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 36
  c208 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 35
  c209 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36
  c211 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 38
  c213 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 40
  c215 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 42
  c217 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40
  c218 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 41
  c219 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 42
  c224 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 40 ∨ ¬ v 42
  c226 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 26
  c227 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 27
  c229 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 29
  c231 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 27

structure Input1 (v : Nat → Prop) : Prop where
  c233 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 29
  c236 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 29
  c241 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 32
  c242 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 33
  c244 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 35
  c245 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 36
  c246 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 33
  c248 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 32 ∨ ¬ v 35
  c251 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 35
  c252 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 36
  c256 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 38
  c257 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 39
  c259 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 41
  c260 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 42
  c261 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 39
  c263 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 41
  c266 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 41
  c267 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 42
  c270 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 42
  c271 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 32
  c272 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 33
  c273 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 34
  c274 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 35
  c275 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 36
  c276 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 33
  c277 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 34
  c278 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 35
  c279 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 36
  c280 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 34
  c281 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 35
  c282 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 36
  c283 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 35
  c284 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 36
  c285 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 36
  c286 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 38
  c287 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 39
  c288 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 37 ∨ ¬ v 40
  c289 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 37 ∨ ¬ v 41
  c290 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 42
  c291 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 39
  c292 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 40
  c293 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 38 ∨ ¬ v 41
  c294 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 42
  c295 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 39 ∨ ¬ v 40
  c296 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 39 ∨ ¬ v 41
  c297 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 39 ∨ ¬ v 42
  c298 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 40 ∨ ¬ v 41
  c299 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 40 ∨ ¬ v 42
  c300 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 41 ∨ ¬ v 42
  c301 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 38
  c302 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 39
  c303 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 40
  c304 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 41
  c305 : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 42
  c307 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 40
  c308 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 41
  c309 : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 42
  c310 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 40
  c311 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 41
  c312 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 42
  c313 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 41
  c314 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 42
  c315 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 42
  c317 : v 2 ∨ v 43 ∨ ¬ v 46
  c318 : v 2 ∨ v 43 ∨ v 11
  c319 : v 2 ∨ ¬ v 44 ∨ v 45
  c320 : v 2 ∨ ¬ v 44 ∨ ¬ v 46
  c321 : v 2 ∨ ¬ v 44 ∨ v 11
  c323 : v 2 ∨ v 9 ∨ ¬ v 46
  c326 : v 5 ∨ v 47 ∨ ¬ v 46
  c327 : v 5 ∨ v 47 ∨ v 11
  c328 : v 5 ∨ ¬ v 44 ∨ v 48
  c329 : v 5 ∨ ¬ v 44 ∨ ¬ v 46
  c330 : v 5 ∨ ¬ v 44 ∨ v 11
  c332 : v 5 ∨ v 9 ∨ ¬ v 46
  c335 : v 7 ∨ v 49 ∨ ¬ v 46
  c336 : v 7 ∨ v 49 ∨ v 11
  c337 : v 7 ∨ ¬ v 44 ∨ v 50
  c338 : v 7 ∨ ¬ v 44 ∨ ¬ v 46
  c339 : v 7 ∨ ¬ v 44 ∨ v 11

structure Input2 (v : Nat → Prop) : Prop where
  c340 : v 7 ∨ v 9 ∨ v 50
  c341 : v 7 ∨ v 9 ∨ ¬ v 46
  c344 : v 3 ∨ v 44 ∨ ¬ v 45
  c346 : v 3 ∨ ¬ v 43 ∨ v 46
  c347 : v 3 ∨ ¬ v 43 ∨ ¬ v 45
  c348 : v 3 ∨ ¬ v 43 ∨ v 12
  c349 : v 3 ∨ v 10 ∨ v 46
  c350 : v 3 ∨ v 10 ∨ ¬ v 45
  c353 : v 6 ∨ v 47 ∨ ¬ v 45
  c354 : v 6 ∨ v 47 ∨ v 12
  c355 : v 6 ∨ ¬ v 43 ∨ v 48
  c356 : v 6 ∨ ¬ v 43 ∨ ¬ v 45
  c357 : v 6 ∨ ¬ v 43 ∨ v 12
  c359 : v 6 ∨ v 10 ∨ ¬ v 45
  c361 : v 8 ∨ v 49 ∨ v 50
  c362 : v 8 ∨ v 49 ∨ ¬ v 45
  c363 : v 8 ∨ v 49 ∨ v 12
  c364 : v 8 ∨ ¬ v 43 ∨ v 50
  c365 : v 8 ∨ ¬ v 43 ∨ ¬ v 45
  c366 : v 8 ∨ ¬ v 43 ∨ v 12
  c368 : v 8 ∨ v 10 ∨ ¬ v 45
  c371 : v 13 ∨ v 44 ∨ ¬ v 48
  c373 : v 13 ∨ ¬ v 47 ∨ v 46
  c374 : v 13 ∨ ¬ v 47 ∨ ¬ v 48
  c375 : v 13 ∨ ¬ v 47 ∨ v 18
  c376 : v 13 ∨ v 17 ∨ v 46
  c377 : v 13 ∨ v 17 ∨ ¬ v 48
  c380 : v 14 ∨ v 43 ∨ ¬ v 48
  c381 : v 14 ∨ v 43 ∨ v 18
  c382 : v 14 ∨ ¬ v 47 ∨ v 45
  c383 : v 14 ∨ ¬ v 47 ∨ ¬ v 48
  c384 : v 14 ∨ ¬ v 47 ∨ v 18
  c386 : v 14 ∨ v 17 ∨ ¬ v 48
  c388 : v 16 ∨ v 49 ∨ v 50
  c389 : v 16 ∨ v 49 ∨ ¬ v 48
  c390 : v 16 ∨ v 49 ∨ v 18
  c391 : v 16 ∨ ¬ v 47 ∨ v 50
  c392 : v 16 ∨ ¬ v 47 ∨ ¬ v 48
  c393 : v 16 ∨ ¬ v 47 ∨ v 18
  c394 : v 16 ∨ v 17 ∨ v 50
  c395 : v 16 ∨ v 17 ∨ ¬ v 48
  c398 : v 19 ∨ v 44 ∨ ¬ v 50
  c399 : v 19 ∨ v 44 ∨ v 24
  c400 : v 19 ∨ ¬ v 49 ∨ v 46
  c401 : v 19 ∨ ¬ v 49 ∨ ¬ v 50
  c402 : v 19 ∨ ¬ v 49 ∨ v 24
  c403 : v 19 ∨ v 23 ∨ v 46
  c404 : v 19 ∨ v 23 ∨ ¬ v 50
  c406 : v 20 ∨ v 43 ∨ v 45
  c407 : v 20 ∨ v 43 ∨ ¬ v 50
  c408 : v 20 ∨ v 43 ∨ v 24
  c409 : v 20 ∨ ¬ v 49 ∨ v 45
  c410 : v 20 ∨ ¬ v 49 ∨ ¬ v 50
  c413 : v 20 ∨ v 23 ∨ ¬ v 50
  c415 : v 21 ∨ v 47 ∨ v 48
  c416 : v 21 ∨ v 47 ∨ ¬ v 50
  c417 : v 21 ∨ v 47 ∨ v 24
  c418 : v 21 ∨ ¬ v 49 ∨ v 48
  c419 : v 21 ∨ ¬ v 49 ∨ ¬ v 50
  c421 : v 21 ∨ v 23 ∨ v 48
  c422 : v 21 ∨ v 23 ∨ ¬ v 50
  c423 : v 21 ∨ v 23 ∨ v 24
  c424 : v 25 ∨ v 44 ∨ v 46
  c426 : v 25 ∨ v 44 ∨ v 30
  c430 : v 25 ∨ v 29 ∨ v 46
  c432 : v 25 ∨ v 29 ∨ v 30
  c433 : v 26 ∨ v 43 ∨ v 45
  c435 : v 26 ∨ v 43 ∨ v 30
  c439 : v 26 ∨ v 29 ∨ v 45
  c441 : v 26 ∨ v 29 ∨ v 30
  c442 : v 27 ∨ v 47 ∨ v 48
  c444 : v 27 ∨ v 47 ∨ v 30
  c448 : v 27 ∨ v 29 ∨ v 48
  c450 : v 27 ∨ v 29 ∨ v 30
  c451 : v 28 ∨ v 49 ∨ v 50
  c453 : v 28 ∨ v 49 ∨ v 30
  c457 : v 28 ∨ v 29 ∨ v 50
  c459 : v 28 ∨ v 29 ∨ v 30
  c460 : v 31 ∨ v 44 ∨ v 46
  c462 : v 31 ∨ v 44 ∨ v 36

structure Input3 (v : Nat → Prop) : Prop where
  c466 : v 31 ∨ v 35 ∨ v 46
  c468 : v 31 ∨ v 35 ∨ v 36
  c469 : v 32 ∨ v 43 ∨ v 45
  c471 : v 32 ∨ v 43 ∨ v 36
  c475 : v 32 ∨ v 35 ∨ v 45
  c477 : v 32 ∨ v 35 ∨ v 36
  c478 : v 33 ∨ v 47 ∨ v 48
  c480 : v 33 ∨ v 47 ∨ v 36
  c484 : v 33 ∨ v 35 ∨ v 48
  c486 : v 33 ∨ v 35 ∨ v 36
  c489 : v 34 ∨ v 49 ∨ v 36
  c493 : v 34 ∨ v 35 ∨ v 50
  c495 : v 34 ∨ v 35 ∨ v 36
  c496 : v 37 ∨ v 44 ∨ v 46
  c498 : v 37 ∨ v 44 ∨ v 42
  c502 : v 37 ∨ v 41 ∨ v 46
  c504 : v 37 ∨ v 41 ∨ v 42
  c505 : v 38 ∨ v 43 ∨ v 45
  c507 : v 38 ∨ v 43 ∨ v 42
  c511 : v 38 ∨ v 41 ∨ v 45
  c513 : v 38 ∨ v 41 ∨ v 42
  c514 : v 39 ∨ v 47 ∨ v 48
  c516 : v 39 ∨ v 47 ∨ v 42
  c520 : v 39 ∨ v 41 ∨ v 48
  c522 : v 39 ∨ v 41 ∨ v 42
  c523 : v 40 ∨ v 49 ∨ v 50
  c525 : v 40 ∨ v 49 ∨ v 42
  c529 : v 40 ∨ v 41 ∨ v 50
  c531 : v 40 ∨ v 41 ∨ v 42

structure Inputs (v : Nat → Prop) : Prop where
  g0 : Input0 v
  g1 : Input1 v
  g2 : Input2 v
  g3 : Input3 v

end Cached8101.SixAnchor
