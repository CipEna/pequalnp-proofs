import PEqualNP.Defs

namespace Cached8101.EightSquare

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

theorem u6x3 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (False.elim (n5 rest))))))))))))

theorem u6x4 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n5 rest))))))))))))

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

theorem u7x3 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x4 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x5 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x6 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => rest))))))))))))

theorem u7x7 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (n6 rest)))))))))))))

theorem u8x0 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x1 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x2 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x3 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x4 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x5 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x6 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x7 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => rest))))))))))))))

theorem u8x8 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (n7 rest)))))))))))))))

theorem u9x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => rest))))))))))))))))

theorem u9x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (n8 rest)))))))))))))))))

theorem u10x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => rest))))))))))))))))))

theorem u10x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (n9 rest)))))))))))))))))))

theorem u11x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => rest))))))))))))))))))))

theorem u11x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (n10 rest)))))))))))))))))))))

theorem u12x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (n11 rest)))))))))))))))))))))))

theorem u13x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => rest))))))))))))))))))))))))

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => rest))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (n16 rest)))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (n19 rest)))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (n20 rest)))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (n21 rest)))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (n22 rest)))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (n23 rest)))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (n24 rest)))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (n25 rest)))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (n26 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (n27 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u37x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (False.elim (n36 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c4 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10
  c5 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12
  c6 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 14
  c7 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 3 ∨ ¬ v 16
  c8 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6
  c9 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8
  c10 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10
  c11 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12
  c12 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 14
  c13 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 4 ∨ ¬ v 16
  c14 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c15 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c16 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c17 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c18 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 16
  c19 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10
  c20 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12
  c21 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 14
  c22 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 8 ∨ ¬ v 16
  c23 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12
  c24 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 14
  c25 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 10 ∨ ¬ v 16
  c26 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 12 ∨ ¬ v 14
  c27 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 16
  c28 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 16
  c29 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 18
  c30 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 19
  c31 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 20
  c32 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 21
  c33 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 22
  c34 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 23
  c35 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 24
  c36 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 19
  c37 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 20
  c38 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 21
  c39 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 22
  c40 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 23
  c41 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 24
  c42 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 19 ∨ ¬ v 20
  c43 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 19 ∨ ¬ v 21
  c44 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 22
  c45 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 23
  c46 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 24
  c47 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 21
  c48 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 20 ∨ ¬ v 22
  c49 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 23
  c50 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 24
  c51 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 21 ∨ ¬ v 22
  c52 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 23
  c53 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 24
  c54 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 23
  c55 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 24
  c56 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 23 ∨ ¬ v 24
  c57 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 25 ∨ ¬ v 26
  c58 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 25 ∨ ¬ v 27
  c59 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 25 ∨ ¬ v 28
  c60 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 29
  c61 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 30
  c62 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 25 ∨ ¬ v 31
  c63 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 32
  c64 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 27
  c65 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 28
  c66 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 26 ∨ ¬ v 29
  c67 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 30
  c68 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 26 ∨ ¬ v 31
  c69 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 32
  c70 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 27 ∨ ¬ v 28
  c71 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 27 ∨ ¬ v 29
  c72 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 30
  c73 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 31
  c74 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 27 ∨ ¬ v 32
  c75 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 28 ∨ ¬ v 29
  c76 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 28 ∨ ¬ v 30
  c77 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 28 ∨ ¬ v 31
  c78 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 28 ∨ ¬ v 32
  c79 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 30
  c80 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 31

structure Input1 (v : Nat → Prop) : Prop where
  c81 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 32
  c82 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 31
  c83 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 30 ∨ ¬ v 32
  c84 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 32
  c85 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 33 ∨ ¬ v 34
  c86 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 35
  c87 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 36
  c88 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 37
  c89 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 38
  c90 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 39
  c91 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 33 ∨ ¬ v 40
  c92 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 34 ∨ ¬ v 35
  c93 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 34 ∨ ¬ v 36
  c94 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 37
  c95 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 34 ∨ ¬ v 38
  c96 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 34 ∨ ¬ v 39
  c97 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 34 ∨ ¬ v 40
  c98 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 35 ∨ ¬ v 36
  c99 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 35 ∨ ¬ v 37
  c100 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 38
  c101 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 35 ∨ ¬ v 39
  c102 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 35 ∨ ¬ v 40
  c103 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 36 ∨ ¬ v 37
  c104 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 36 ∨ ¬ v 38
  c105 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 36 ∨ ¬ v 39
  c106 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 40
  c107 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 38
  c108 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 37 ∨ ¬ v 39
  c109 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 37 ∨ ¬ v 40
  c110 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 39
  c111 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 40
  c113 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 41 ∨ ¬ v 42
  c114 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 41 ∨ ¬ v 43
  c115 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 41 ∨ ¬ v 44
  c116 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 41 ∨ ¬ v 45
  c117 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 46
  c118 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 47
  c119 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 41 ∨ ¬ v 48
  c120 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 42 ∨ ¬ v 43
  c121 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 42 ∨ ¬ v 44
  c122 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 42 ∨ ¬ v 45
  c123 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 42 ∨ ¬ v 46
  c124 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 42 ∨ ¬ v 47
  c125 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 42 ∨ ¬ v 48
  c126 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 44
  c127 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 43 ∨ ¬ v 45
  c128 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 46
  c129 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 43 ∨ ¬ v 47
  c130 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 48
  c131 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 45
  c132 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 46
  c133 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 47
  c134 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 44 ∨ ¬ v 48
  c135 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 45 ∨ ¬ v 46
  c136 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 47
  c137 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 45 ∨ ¬ v 48
  c138 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 46 ∨ ¬ v 47
  c139 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 46 ∨ ¬ v 48
  c140 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 48
  c141 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 49 ∨ ¬ v 50
  c142 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 49 ∨ ¬ v 51
  c143 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 49 ∨ ¬ v 52
  c144 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 49 ∨ ¬ v 53
  c145 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 49 ∨ ¬ v 54
  c146 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 49 ∨ ¬ v 55
  c147 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 49 ∨ ¬ v 56
  c148 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 50 ∨ ¬ v 51
  c149 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 50 ∨ ¬ v 52
  c150 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 50 ∨ ¬ v 53
  c151 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 50 ∨ ¬ v 54
  c152 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 50 ∨ ¬ v 55
  c153 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 50 ∨ ¬ v 56
  c154 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 51 ∨ ¬ v 52
  c155 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 51 ∨ ¬ v 53
  c156 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 51 ∨ ¬ v 54
  c157 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 51 ∨ ¬ v 55
  c158 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 51 ∨ ¬ v 56
  c159 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 52 ∨ ¬ v 53
  c160 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 52 ∨ ¬ v 54
  c161 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 52 ∨ ¬ v 55

structure Input2 (v : Nat → Prop) : Prop where
  c163 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 53 ∨ ¬ v 54
  c164 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 55
  c165 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 53 ∨ ¬ v 56
  c166 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 54 ∨ ¬ v 55
  c167 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 54 ∨ ¬ v 56
  c168 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 56
  c169 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 57 ∨ ¬ v 58
  c170 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 57 ∨ ¬ v 59
  c171 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 57 ∨ ¬ v 60
  c172 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 61
  c173 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 62
  c174 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 63
  c175 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 57 ∨ ¬ v 64
  c176 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 59
  c177 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 58 ∨ ¬ v 60
  c178 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 61
  c179 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 62
  c180 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 58 ∨ ¬ v 63
  c181 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 64
  c182 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 59 ∨ ¬ v 60
  c183 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 59 ∨ ¬ v 61
  c184 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 62
  c185 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 59 ∨ ¬ v 63
  c186 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 59 ∨ ¬ v 64
  c187 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 60 ∨ ¬ v 61
  c188 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 60 ∨ ¬ v 62
  c189 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 60 ∨ ¬ v 63
  c191 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 61 ∨ ¬ v 62
  c192 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 61 ∨ ¬ v 63
  c193 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 61 ∨ ¬ v 64
  c194 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 62 ∨ ¬ v 63
  c195 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 62 ∨ ¬ v 64
  c196 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 63 ∨ ¬ v 64
  c197 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 17 ∨ ¬ v 18
  c198 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 19
  c199 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 20
  c200 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 21
  c201 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 22
  c202 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 23
  c203 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 24
  c204 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 19
  c205 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 20
  c206 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 21
  c207 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 22
  c208 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 23
  c209 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 24
  c210 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 20
  c211 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 21
  c212 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 22
  c213 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 23
  c214 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 24
  c215 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 21
  c216 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 22
  c217 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 23
  c218 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 24
  c219 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 22
  c220 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 21 ∨ ¬ v 23
  c221 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 24
  c222 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 23
  c223 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 24
  c224 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 23 ∨ ¬ v 24
  c225 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26
  c226 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27
  c227 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28
  c228 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29
  c229 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 25 ∨ ¬ v 30
  c230 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 31
  c231 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 32
  c232 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27
  c233 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28
  c234 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29
  c235 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 30
  c236 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 26 ∨ ¬ v 31
  c237 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 32
  c238 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28
  c239 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 29
  c240 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30
  c241 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 31
  c242 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 32
  c243 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29

structure Input3 (v : Nat → Prop) : Prop where
  c244 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30
  c245 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 28 ∨ ¬ v 31
  c247 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30
  c248 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 31
  c249 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 32
  c250 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 31
  c252 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 32
  c253 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 33 ∨ ¬ v 34
  c254 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 35
  c255 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 36
  c256 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 37
  c257 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 38
  c258 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 39
  c259 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 40
  c260 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 35
  c261 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 34 ∨ ¬ v 36
  c262 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 37
  c263 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 34 ∨ ¬ v 38
  c264 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 39
  c265 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 34 ∨ ¬ v 40
  c266 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 35 ∨ ¬ v 36
  c267 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 35 ∨ ¬ v 37
  c268 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 38
  c269 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 39
  c270 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 35 ∨ ¬ v 40
  c271 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 37
  c272 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 38
  c273 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 36 ∨ ¬ v 39
  c274 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 40
  c275 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 38
  c276 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 39
  c277 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 40
  c278 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 39
  c279 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40
  c280 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 40
  c281 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 41 ∨ ¬ v 42
  c282 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 41 ∨ ¬ v 43
  c283 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 44
  c284 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 41 ∨ ¬ v 45
  c285 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 46
  c286 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 47
  c287 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 48
  c288 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 42 ∨ ¬ v 43
  c289 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 42 ∨ ¬ v 44
  c290 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 42 ∨ ¬ v 45
  c291 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 42 ∨ ¬ v 46
  c292 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 42 ∨ ¬ v 47
  c293 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 42 ∨ ¬ v 48
  c294 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 44
  c295 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 43 ∨ ¬ v 45
  c296 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 46
  c297 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 43 ∨ ¬ v 47
  c298 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 48
  c299 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 44 ∨ ¬ v 45
  c300 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 44 ∨ ¬ v 46
  c301 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 44 ∨ ¬ v 47
  c303 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 46
  c304 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 45 ∨ ¬ v 47
  c305 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 45 ∨ ¬ v 48
  c306 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 46 ∨ ¬ v 47
  c308 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 47 ∨ ¬ v 48
  c309 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 50
  c310 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 51
  c311 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 49 ∨ ¬ v 52
  c312 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 49 ∨ ¬ v 53
  c313 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 54
  c314 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 55
  c315 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 49 ∨ ¬ v 56
  c316 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 50 ∨ ¬ v 51
  c317 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 50 ∨ ¬ v 52
  c318 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 50 ∨ ¬ v 53
  c319 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 50 ∨ ¬ v 54
  c320 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 50 ∨ ¬ v 55
  c321 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 50 ∨ ¬ v 56
  c322 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 51 ∨ ¬ v 52
  c323 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 51 ∨ ¬ v 53
  c324 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 51 ∨ ¬ v 54
  c325 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 51 ∨ ¬ v 55
  c326 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 51 ∨ ¬ v 56
  c327 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 52 ∨ ¬ v 53

structure Input4 (v : Nat → Prop) : Prop where
  c328 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 52 ∨ ¬ v 54
  c329 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 55
  c330 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 52 ∨ ¬ v 56
  c331 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 53 ∨ ¬ v 54
  c332 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 55
  c333 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 53 ∨ ¬ v 56
  c334 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 55
  c335 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 54 ∨ ¬ v 56
  c336 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 55 ∨ ¬ v 56
  c337 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 57 ∨ ¬ v 58
  c338 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 57 ∨ ¬ v 59
  c339 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 57 ∨ ¬ v 60
  c340 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 57 ∨ ¬ v 61
  c341 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 62
  c342 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 57 ∨ ¬ v 63
  c343 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 57 ∨ ¬ v 64
  c344 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 59
  c345 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 58 ∨ ¬ v 60
  c346 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 58 ∨ ¬ v 61
  c347 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 58 ∨ ¬ v 62
  c348 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 58 ∨ ¬ v 63
  c349 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 58 ∨ ¬ v 64
  c350 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 59 ∨ ¬ v 60
  c351 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 59 ∨ ¬ v 61
  c352 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 62
  c353 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 59 ∨ ¬ v 63
  c354 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 59 ∨ ¬ v 64
  c355 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 60 ∨ ¬ v 61
  c356 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 60 ∨ ¬ v 62
  c357 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 60 ∨ ¬ v 63
  c358 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 60 ∨ ¬ v 64
  c359 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 61 ∨ ¬ v 62
  c360 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 61 ∨ ¬ v 63
  c361 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 61 ∨ ¬ v 64
  c362 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 62 ∨ ¬ v 63
  c363 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 62 ∨ ¬ v 64
  c364 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 63 ∨ ¬ v 64
  c365 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 26
  c366 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 27
  c367 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 28
  c368 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 29
  c369 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 30
  c370 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 31
  c371 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 32
  c372 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 27
  c373 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 28
  c374 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 29
  c375 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 30
  c376 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 31
  c377 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 32
  c378 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 28
  c379 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 29
  c380 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 30
  c381 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 31
  c382 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 32
  c383 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 28 ∨ ¬ v 29
  c384 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 30
  c385 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 31
  c387 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 30
  c389 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 32
  c390 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 31
  c392 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 32
  c393 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 34
  c394 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 35
  c395 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 36
  c396 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 33 ∨ ¬ v 37
  c397 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 38
  c398 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 39
  c399 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 40
  c400 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 34 ∨ ¬ v 35
  c401 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 36
  c402 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 37
  c403 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 34 ∨ ¬ v 38
  c404 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 34 ∨ ¬ v 39
  c405 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 40
  c406 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 36
  c407 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 37
  c408 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 35 ∨ ¬ v 38
  c409 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 35 ∨ ¬ v 39
  c410 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 40

structure Input5 (v : Nat → Prop) : Prop where
  c411 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 37
  c412 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 38
  c413 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 39
  c414 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 40
  c415 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 37 ∨ ¬ v 38
  c416 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 39
  c417 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 40
  c418 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 39
  c419 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40
  c420 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 40
  c421 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42
  c422 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 41 ∨ ¬ v 43
  c423 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 44
  c424 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 45
  c425 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 41 ∨ ¬ v 46
  c426 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 41 ∨ ¬ v 47
  c427 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 48
  c428 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 42 ∨ ¬ v 43
  c429 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 42 ∨ ¬ v 44
  c430 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 42 ∨ ¬ v 45
  c431 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 42 ∨ ¬ v 46
  c432 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 42 ∨ ¬ v 47
  c433 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 42 ∨ ¬ v 48
  c434 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 44
  c435 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 45
  c436 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 46
  c437 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 47
  c438 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 48
  c439 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45
  c440 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 44 ∨ ¬ v 46
  c441 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 44 ∨ ¬ v 47
  c442 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 48
  c443 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 45 ∨ ¬ v 46
  c444 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 45 ∨ ¬ v 47
  c445 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 45 ∨ ¬ v 48
  c446 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 46 ∨ ¬ v 47
  c447 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 46 ∨ ¬ v 48
  c448 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 47 ∨ ¬ v 48
  c449 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 49 ∨ ¬ v 50
  c450 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 49 ∨ ¬ v 51
  c451 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 49 ∨ ¬ v 52
  c452 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 49 ∨ ¬ v 53
  c453 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 49 ∨ ¬ v 54
  c454 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 49 ∨ ¬ v 55
  c455 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 49 ∨ ¬ v 56
  c456 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 50 ∨ ¬ v 51
  c457 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 50 ∨ ¬ v 52
  c458 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 50 ∨ ¬ v 53
  c459 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 50 ∨ ¬ v 54
  c460 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 50 ∨ ¬ v 55
  c461 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 50 ∨ ¬ v 56
  c462 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 51 ∨ ¬ v 52
  c463 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 51 ∨ ¬ v 53
  c464 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 51 ∨ ¬ v 54
  c465 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 51 ∨ ¬ v 55
  c466 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 51 ∨ ¬ v 56
  c467 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 52 ∨ ¬ v 53
  c468 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 52 ∨ ¬ v 54
  c471 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 53 ∨ ¬ v 54
  c472 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 53 ∨ ¬ v 55
  c473 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 53 ∨ ¬ v 56
  c474 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 54 ∨ ¬ v 55
  c477 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 58
  c478 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 57 ∨ ¬ v 59
  c479 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 57 ∨ ¬ v 60
  c480 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 57 ∨ ¬ v 61
  c481 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 57 ∨ ¬ v 62
  c482 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 57 ∨ ¬ v 63
  c483 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 57 ∨ ¬ v 64
  c484 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 58 ∨ ¬ v 59
  c485 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60
  c486 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 58 ∨ ¬ v 61
  c487 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 58 ∨ ¬ v 62
  c488 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 63
  c489 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 58 ∨ ¬ v 64
  c490 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 59 ∨ ¬ v 60
  c491 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 59 ∨ ¬ v 61
  c492 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 59 ∨ ¬ v 62
  c493 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 59 ∨ ¬ v 63
  c494 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 59 ∨ ¬ v 64

structure Input6 (v : Nat → Prop) : Prop where
  c495 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 60 ∨ ¬ v 61
  c496 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 60 ∨ ¬ v 62
  c497 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 60 ∨ ¬ v 63
  c498 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 60 ∨ ¬ v 64
  c499 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 61 ∨ ¬ v 62
  c500 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 61 ∨ ¬ v 63
  c501 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 61 ∨ ¬ v 64
  c502 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 62 ∨ ¬ v 63
  c503 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 62 ∨ ¬ v 64
  c504 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 63 ∨ ¬ v 64
  c505 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 34
  c506 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 35
  c507 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 36
  c508 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 37
  c509 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 38
  c510 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 39
  c511 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 40
  c512 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 35
  c513 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 36
  c514 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 37
  c515 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 38
  c516 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 39
  c517 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 40
  c518 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 36
  c519 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 37
  c520 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 38
  c521 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 39
  c522 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 40
  c523 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 37
  c524 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 38
  c525 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 39
  c526 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 40
  c527 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 38
  c528 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 39
  c529 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 40
  c530 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 39
  c531 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 40
  c532 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 40
  c533 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 42
  c534 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 43
  c535 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 41 ∨ ¬ v 44
  c536 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 45
  c537 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 41 ∨ ¬ v 46
  c538 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 41 ∨ ¬ v 47
  c539 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 41 ∨ ¬ v 48
  c540 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 43
  c541 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 42 ∨ ¬ v 44
  c542 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 45
  c543 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 42 ∨ ¬ v 46
  c544 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 42 ∨ ¬ v 47
  c545 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 42 ∨ ¬ v 48
  c546 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 43 ∨ ¬ v 44
  c547 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 45
  c548 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 46
  c549 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 47
  c550 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 48
  c551 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 44 ∨ ¬ v 45
  c552 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 46
  c553 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 47
  c555 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 45 ∨ ¬ v 46
  c556 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 47
  c557 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 48
  c558 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 46 ∨ ¬ v 47
  c559 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 48
  c561 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 50
  c562 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 49 ∨ ¬ v 51
  c563 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 49 ∨ ¬ v 52
  c564 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 49 ∨ ¬ v 53
  c565 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 49 ∨ ¬ v 54
  c566 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 49 ∨ ¬ v 55
  c567 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 56
  c568 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 51
  c569 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 50 ∨ ¬ v 52
  c570 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 50 ∨ ¬ v 53
  c571 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 50 ∨ ¬ v 54
  c572 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 50 ∨ ¬ v 55
  c573 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 50 ∨ ¬ v 56
  c574 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 51 ∨ ¬ v 52
  c575 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 51 ∨ ¬ v 53
  c576 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 51 ∨ ¬ v 54

structure Input7 (v : Nat → Prop) : Prop where
  c581 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 52 ∨ ¬ v 55
  c583 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 53 ∨ ¬ v 54
  c586 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55
  c589 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 58
  c590 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 59
  c591 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 57 ∨ ¬ v 60
  c592 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 57 ∨ ¬ v 61
  c593 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 57 ∨ ¬ v 62
  c594 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 63
  c595 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 57 ∨ ¬ v 64
  c596 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 59
  c597 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 58 ∨ ¬ v 60
  c598 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 58 ∨ ¬ v 61
  c599 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 58 ∨ ¬ v 62
  c600 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 58 ∨ ¬ v 63
  c601 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 64
  c602 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 59 ∨ ¬ v 60
  c603 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 59 ∨ ¬ v 61
  c604 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 59 ∨ ¬ v 62
  c605 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 59 ∨ ¬ v 63
  c606 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 59 ∨ ¬ v 64
  c607 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 60 ∨ ¬ v 61
  c608 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 60 ∨ ¬ v 62
  c609 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 60 ∨ ¬ v 63
  c610 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 60 ∨ ¬ v 64
  c611 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 61 ∨ ¬ v 62
  c614 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 62 ∨ ¬ v 63
  c616 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 63 ∨ ¬ v 64
  c617 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 42
  c618 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 43
  c619 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 44
  c620 : ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 45
  c621 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 46
  c622 : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 47
  c623 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 48
  c624 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 43
  c625 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 44
  c626 : ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 45
  c627 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 46
  c628 : ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 47
  c629 : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 48
  c630 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 44
  c631 : ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 45
  c632 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 46
  c633 : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 47
  c634 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 48
  c635 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 45
  c636 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 46
  c637 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 44 ∨ ¬ v 47
  c638 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 48
  c639 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 46
  c640 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 47
  c641 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 48
  c642 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 47
  c643 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 48
  c644 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 48
  c645 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 50
  c646 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 51
  c647 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 49 ∨ ¬ v 52
  c648 : ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 49 ∨ ¬ v 53
  c649 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 49 ∨ ¬ v 54
  c650 : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 49 ∨ ¬ v 55
  c651 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 49 ∨ ¬ v 56
  c652 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 50 ∨ ¬ v 51
  c653 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 50 ∨ ¬ v 52
  c654 : ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 50 ∨ ¬ v 53
  c655 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 50 ∨ ¬ v 54
  c656 : ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 50 ∨ ¬ v 55
  c657 : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 50 ∨ ¬ v 56
  c658 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 51 ∨ ¬ v 52
  c659 : ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 51 ∨ ¬ v 53
  c660 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 51 ∨ ¬ v 54
  c661 : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 51 ∨ ¬ v 55
  c663 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 52 ∨ ¬ v 53
  c664 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 52 ∨ ¬ v 54
  c665 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 52 ∨ ¬ v 55
  c666 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 52 ∨ ¬ v 56
  c667 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 53 ∨ ¬ v 54
  c668 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 53 ∨ ¬ v 55
  c669 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 53 ∨ ¬ v 56

structure Input8 (v : Nat → Prop) : Prop where
  c670 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 54 ∨ ¬ v 55
  c673 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 57 ∨ ¬ v 58
  c674 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 57 ∨ ¬ v 59
  c675 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 57 ∨ ¬ v 60
  c676 : ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 57 ∨ ¬ v 61
  c677 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 57 ∨ ¬ v 62
  c678 : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 57 ∨ ¬ v 63
  c679 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 57 ∨ ¬ v 64
  c680 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 58 ∨ ¬ v 59
  c681 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 58 ∨ ¬ v 60
  c682 : ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 58 ∨ ¬ v 61
  c683 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 58 ∨ ¬ v 62
  c684 : ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 58 ∨ ¬ v 63
  c685 : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 58 ∨ ¬ v 64
  c686 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 59 ∨ ¬ v 60
  c687 : ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 59 ∨ ¬ v 61
  c688 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 59 ∨ ¬ v 62
  c689 : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 59 ∨ ¬ v 63
  c690 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 59 ∨ ¬ v 64
  c691 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 60 ∨ ¬ v 61
  c692 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 60 ∨ ¬ v 62
  c693 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 60 ∨ ¬ v 63
  c694 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 60 ∨ ¬ v 64
  c695 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 61 ∨ ¬ v 62
  c696 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 61 ∨ ¬ v 63
  c698 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 63
  c700 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 63 ∨ ¬ v 64
  c701 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 50
  c702 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 51
  c703 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 52
  c704 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 49 ∨ ¬ v 53
  c705 : ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 54
  c706 : ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 55
  c707 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 56
  c708 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 50 ∨ ¬ v 51
  c709 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 50 ∨ ¬ v 52
  c710 : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 50 ∨ ¬ v 53
  c711 : ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 50 ∨ ¬ v 54
  c712 : ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 55
  c713 : ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 50 ∨ ¬ v 56
  c714 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 52
  c715 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 51 ∨ ¬ v 53
  c716 : ¬ v 43 ∨ ¬ v 46 ∨ ¬ v 51 ∨ ¬ v 54
  c717 : ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 51 ∨ ¬ v 55
  c718 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 51 ∨ ¬ v 56
  c719 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 53
  c720 : ¬ v 44 ∨ ¬ v 46 ∨ ¬ v 52 ∨ ¬ v 54
  c721 : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 52 ∨ ¬ v 55
  c723 : ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 53 ∨ ¬ v 54
  c724 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 55
  c725 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 53 ∨ ¬ v 56
  c726 : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 55
  c727 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 56
  c728 : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 55 ∨ ¬ v 56
  c729 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 57 ∨ ¬ v 58
  c730 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 57 ∨ ¬ v 59
  c731 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 57 ∨ ¬ v 60
  c732 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 57 ∨ ¬ v 61
  c733 : ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 57 ∨ ¬ v 62
  c734 : ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 57 ∨ ¬ v 63
  c735 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 57 ∨ ¬ v 64
  c736 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 58 ∨ ¬ v 59
  c737 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 58 ∨ ¬ v 60
  c738 : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 58 ∨ ¬ v 61
  c739 : ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 58 ∨ ¬ v 62
  c740 : ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 58 ∨ ¬ v 63
  c741 : ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 58 ∨ ¬ v 64
  c742 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 59 ∨ ¬ v 60
  c743 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 59 ∨ ¬ v 61
  c744 : ¬ v 43 ∨ ¬ v 46 ∨ ¬ v 59 ∨ ¬ v 62
  c745 : ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 59 ∨ ¬ v 63
  c746 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 59 ∨ ¬ v 64
  c747 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 60 ∨ ¬ v 61
  c748 : ¬ v 44 ∨ ¬ v 46 ∨ ¬ v 60 ∨ ¬ v 62
  c749 : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 60 ∨ ¬ v 63
  c750 : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 60 ∨ ¬ v 64
  c751 : ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 61 ∨ ¬ v 62
  c752 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 61 ∨ ¬ v 63
  c753 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 61 ∨ ¬ v 64
  c754 : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 62 ∨ ¬ v 63

structure Input9 (v : Nat → Prop) : Prop where
  c755 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 62 ∨ ¬ v 64
  c757 : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 57 ∨ ¬ v 58
  c758 : ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 57 ∨ ¬ v 59
  c759 : ¬ v 49 ∨ ¬ v 52 ∨ ¬ v 57 ∨ ¬ v 60
  c760 : ¬ v 49 ∨ ¬ v 53 ∨ ¬ v 57 ∨ ¬ v 61
  c761 : ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 57 ∨ ¬ v 62
  c762 : ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 63
  c763 : ¬ v 49 ∨ ¬ v 56 ∨ ¬ v 57 ∨ ¬ v 64
  c764 : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 58 ∨ ¬ v 59
  c765 : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 58 ∨ ¬ v 60
  c766 : ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 58 ∨ ¬ v 61
  c767 : ¬ v 50 ∨ ¬ v 54 ∨ ¬ v 58 ∨ ¬ v 62
  c768 : ¬ v 50 ∨ ¬ v 55 ∨ ¬ v 58 ∨ ¬ v 63
  c769 : ¬ v 50 ∨ ¬ v 56 ∨ ¬ v 58 ∨ ¬ v 64
  c770 : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 59 ∨ ¬ v 60
  c771 : ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 59 ∨ ¬ v 61
  c772 : ¬ v 51 ∨ ¬ v 54 ∨ ¬ v 59 ∨ ¬ v 62
  c773 : ¬ v 51 ∨ ¬ v 55 ∨ ¬ v 59 ∨ ¬ v 63
  c774 : ¬ v 51 ∨ ¬ v 56 ∨ ¬ v 59 ∨ ¬ v 64
  c776 : ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 60 ∨ ¬ v 62
  c778 : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 60 ∨ ¬ v 64
  c779 : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 62
  c780 : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 61 ∨ ¬ v 63
  c781 : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 61 ∨ ¬ v 64
  c782 : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63
  c783 : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 62 ∨ ¬ v 64
  c784 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 64
  c797 : v 2 ∨ v 69 ∨ ¬ v 66 ∨ v 71 ∨ v 15
  c804 : v 2 ∨ v 69 ∨ v 11 ∨ v 71 ∨ v 72
  c805 : v 2 ∨ v 69 ∨ v 11 ∨ v 71 ∨ ¬ v 68
  c806 : v 2 ∨ v 69 ∨ v 11 ∨ v 71 ∨ v 15
  c807 : v 2 ∨ v 69 ∨ v 11 ∨ ¬ v 67 ∨ v 72
  c810 : v 2 ∨ v 69 ∨ v 11 ∨ v 13 ∨ v 72
  c811 : v 2 ∨ v 69 ∨ v 11 ∨ v 13 ∨ ¬ v 68
  c813 : v 2 ∨ ¬ v 65 ∨ v 70 ∨ v 71 ∨ v 72
  c815 : v 2 ∨ ¬ v 65 ∨ v 70 ∨ v 71 ∨ v 15
  c816 : v 2 ∨ ¬ v 65 ∨ v 70 ∨ ¬ v 67 ∨ v 72
  c820 : v 2 ∨ ¬ v 65 ∨ v 70 ∨ v 13 ∨ ¬ v 68
  c831 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ v 71 ∨ v 72
  c832 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ v 71 ∨ ¬ v 68
  c833 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ v 71 ∨ v 15
  c834 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ ¬ v 67 ∨ v 72
  c835 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ ¬ v 67 ∨ ¬ v 68
  c836 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ ¬ v 67 ∨ v 15
  c837 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ v 72
  c838 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ ¬ v 68
  c839 : v 2 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ v 15
  c849 : v 2 ∨ v 9 ∨ ¬ v 66 ∨ v 71 ∨ v 72
  c858 : v 2 ∨ v 9 ∨ v 11 ∨ v 71 ∨ v 72
  c860 : v 2 ∨ v 9 ∨ v 11 ∨ v 71 ∨ v 15
  c861 : v 2 ∨ v 9 ∨ v 11 ∨ ¬ v 67 ∨ v 72
  c863 : v 2 ∨ v 9 ∨ v 11 ∨ ¬ v 67 ∨ v 15
  c866 : v 2 ∨ v 9 ∨ v 11 ∨ v 13 ∨ v 15
  c873 : v 5 ∨ v 73 ∨ v 74 ∨ v 13 ∨ v 76
  c874 : v 5 ∨ v 73 ∨ v 74 ∨ v 13 ∨ ¬ v 68
  c875 : v 5 ∨ v 73 ∨ v 74 ∨ v 13 ∨ v 15
  c885 : v 5 ∨ v 73 ∨ v 11 ∨ v 75 ∨ v 76
  c888 : v 5 ∨ v 73 ∨ v 11 ∨ ¬ v 67 ∨ v 76
  c891 : v 5 ∨ v 73 ∨ v 11 ∨ v 13 ∨ v 76
  c893 : v 5 ∨ v 73 ∨ v 11 ∨ v 13 ∨ v 15
  c894 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ v 75 ∨ v 76
  c895 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ v 75 ∨ ¬ v 68
  c896 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ v 75 ∨ v 15
  c898 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ ¬ v 67 ∨ ¬ v 68
  c900 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ v 13 ∨ v 76
  c901 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ v 13 ∨ ¬ v 68
  c902 : v 5 ∨ ¬ v 65 ∨ v 74 ∨ v 13 ∨ v 15
  c903 : v 5 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 75 ∨ v 76
  c905 : v 5 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 75 ∨ v 15
  c909 : v 5 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 13 ∨ v 76
  c910 : v 5 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 13 ∨ ¬ v 68
  c911 : v 5 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 13 ∨ v 15
  c912 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ v 75 ∨ v 76
  c913 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ v 75 ∨ ¬ v 68
  c914 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ v 75 ∨ v 15
  c915 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ ¬ v 67 ∨ v 76
  c917 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ ¬ v 67 ∨ v 15
  c918 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ v 76
  c919 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ ¬ v 68
  c920 : v 5 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ v 15

structure Input10 (v : Nat → Prop) : Prop where
  c928 : v 5 ∨ v 9 ∨ v 74 ∨ v 13 ∨ ¬ v 68
  c936 : v 5 ∨ v 9 ∨ ¬ v 66 ∨ v 13 ∨ v 76
  c939 : v 5 ∨ v 9 ∨ v 11 ∨ v 75 ∨ v 76
  c941 : v 5 ∨ v 9 ∨ v 11 ∨ v 75 ∨ v 15
  c946 : v 5 ∨ v 9 ∨ v 11 ∨ v 13 ∨ ¬ v 68
  c949 : v 7 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 68
  c950 : v 7 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 15
  c951 : v 7 ∨ v 77 ∨ v 78 ∨ ¬ v 67 ∨ v 80
  c954 : v 7 ∨ v 77 ∨ v 78 ∨ v 13 ∨ v 80
  c955 : v 7 ∨ v 77 ∨ v 78 ∨ v 13 ∨ ¬ v 68
  c957 : v 7 ∨ v 77 ∨ ¬ v 66 ∨ v 79 ∨ v 80
  c966 : v 7 ∨ v 77 ∨ v 11 ∨ v 79 ∨ v 80
  c967 : v 7 ∨ v 77 ∨ v 11 ∨ v 79 ∨ ¬ v 68
  c968 : v 7 ∨ v 77 ∨ v 11 ∨ v 79 ∨ v 15
  c969 : v 7 ∨ v 77 ∨ v 11 ∨ ¬ v 67 ∨ v 80
  c975 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ v 79 ∨ v 80
  c976 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ v 79 ∨ ¬ v 68
  c977 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ v 79 ∨ v 15
  c978 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ ¬ v 67 ∨ v 80
  c980 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ ¬ v 67 ∨ v 15
  c981 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ v 13 ∨ v 80
  c982 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ v 13 ∨ ¬ v 68
  c983 : v 7 ∨ ¬ v 65 ∨ v 78 ∨ v 13 ∨ v 15
  c986 : v 7 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 79 ∨ v 15
  c992 : v 7 ∨ ¬ v 65 ∨ ¬ v 66 ∨ v 13 ∨ v 15
  c993 : v 7 ∨ ¬ v 65 ∨ v 11 ∨ v 79 ∨ v 80
  c994 : v 7 ∨ ¬ v 65 ∨ v 11 ∨ v 79 ∨ ¬ v 68
  c995 : v 7 ∨ ¬ v 65 ∨ v 11 ∨ v 79 ∨ v 15
  c996 : v 7 ∨ ¬ v 65 ∨ v 11 ∨ ¬ v 67 ∨ v 80
  c999 : v 7 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ v 80
  c1001 : v 7 ∨ ¬ v 65 ∨ v 11 ∨ v 13 ∨ v 15
  c1002 : v 7 ∨ v 9 ∨ v 78 ∨ v 79 ∨ v 80
  c1004 : v 7 ∨ v 9 ∨ v 78 ∨ v 79 ∨ v 15
  c1008 : v 7 ∨ v 9 ∨ v 78 ∨ v 13 ∨ v 80
  c1010 : v 7 ∨ v 9 ∨ v 78 ∨ v 13 ∨ v 15
  c1017 : v 7 ∨ v 9 ∨ ¬ v 66 ∨ v 13 ∨ v 80
  c1022 : v 7 ∨ v 9 ∨ v 11 ∨ v 79 ∨ v 15
  c1029 : v 69 ∨ v 70 ∨ v 71 ∨ v 72
  c1084 : v 3 ∨ v 10 ∨ v 66 ∨ v 67 ∨ v 68
  c1085 : v 3 ∨ v 10 ∨ v 66 ∨ v 67 ∨ ¬ v 72
  c1086 : v 3 ∨ v 10 ∨ v 66 ∨ v 67 ∨ v 16
  c1087 : v 3 ∨ v 10 ∨ v 66 ∨ ¬ v 71 ∨ v 68
  c1088 : v 3 ∨ v 10 ∨ v 66 ∨ ¬ v 71 ∨ ¬ v 72
  c1090 : v 3 ∨ v 10 ∨ v 66 ∨ v 14 ∨ v 68
  c1091 : v 3 ∨ v 10 ∨ v 66 ∨ v 14 ∨ ¬ v 72
  c1092 : v 3 ∨ v 10 ∨ v 66 ∨ v 14 ∨ v 16
  c1093 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ v 67 ∨ v 68
  c1094 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ v 67 ∨ ¬ v 72
  c1095 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ v 67 ∨ v 16
  c1096 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 68
  c1097 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ ¬ v 72
  c1098 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 16
  c1099 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ v 68
  c1100 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ ¬ v 72
  c1101 : v 3 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ v 16
  c1102 : v 3 ∨ v 10 ∨ v 12 ∨ v 67 ∨ v 68
  c1103 : v 3 ∨ v 10 ∨ v 12 ∨ v 67 ∨ ¬ v 72
  c1104 : v 3 ∨ v 10 ∨ v 12 ∨ v 67 ∨ v 16
  c1105 : v 3 ∨ v 10 ∨ v 12 ∨ ¬ v 71 ∨ v 68
  c1108 : v 3 ∨ v 10 ∨ v 12 ∨ v 14 ∨ v 68
  c1112 : v 6 ∨ v 73 ∨ v 74 ∨ v 75 ∨ ¬ v 72
  c1114 : v 6 ∨ v 73 ∨ v 74 ∨ ¬ v 71 ∨ v 76
  c1117 : v 6 ∨ v 73 ∨ v 74 ∨ v 14 ∨ v 76
  c1118 : v 6 ∨ v 73 ∨ v 74 ∨ v 14 ∨ ¬ v 72
  c1119 : v 6 ∨ v 73 ∨ v 74 ∨ v 14 ∨ v 16
  c1120 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ v 75 ∨ v 76
  c1121 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ v 75 ∨ ¬ v 72
  c1123 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 76
  c1124 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ ¬ v 71 ∨ ¬ v 72
  c1126 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ v 14 ∨ v 76
  c1127 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ v 14 ∨ ¬ v 72
  c1128 : v 6 ∨ v 73 ∨ ¬ v 70 ∨ v 14 ∨ v 16
  c1129 : v 6 ∨ v 73 ∨ v 12 ∨ v 75 ∨ v 76
  c1130 : v 6 ∨ v 73 ∨ v 12 ∨ v 75 ∨ ¬ v 72
  c1131 : v 6 ∨ v 73 ∨ v 12 ∨ v 75 ∨ v 16
  c1132 : v 6 ∨ v 73 ∨ v 12 ∨ ¬ v 71 ∨ v 76
  c1134 : v 6 ∨ v 73 ∨ v 12 ∨ ¬ v 71 ∨ v 16
  c1135 : v 6 ∨ v 73 ∨ v 12 ∨ v 14 ∨ v 76
  c1136 : v 6 ∨ v 73 ∨ v 12 ∨ v 14 ∨ ¬ v 72
  c1137 : v 6 ∨ v 73 ∨ v 12 ∨ v 14 ∨ v 16

structure Input11 (v : Nat → Prop) : Prop where
  c1138 : v 6 ∨ ¬ v 69 ∨ v 74 ∨ v 75 ∨ v 76
  c1139 : v 6 ∨ ¬ v 69 ∨ v 74 ∨ v 75 ∨ ¬ v 72
  c1141 : v 6 ∨ ¬ v 69 ∨ v 74 ∨ ¬ v 71 ∨ v 76
  c1144 : v 6 ∨ ¬ v 69 ∨ v 74 ∨ v 14 ∨ v 76
  c1145 : v 6 ∨ ¬ v 69 ∨ v 74 ∨ v 14 ∨ ¬ v 72
  c1147 : v 6 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 75 ∨ v 76
  c1148 : v 6 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 75 ∨ ¬ v 72
  c1150 : v 6 ∨ ¬ v 69 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 76
  c1153 : v 6 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 14 ∨ v 76
  c1154 : v 6 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 14 ∨ ¬ v 72
  c1156 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ v 75 ∨ v 76
  c1157 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ v 75 ∨ ¬ v 72
  c1158 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ v 75 ∨ v 16
  c1159 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 71 ∨ v 76
  c1160 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 71 ∨ ¬ v 72
  c1161 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 71 ∨ v 16
  c1162 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ v 14 ∨ v 76
  c1163 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ v 14 ∨ ¬ v 72
  c1164 : v 6 ∨ ¬ v 69 ∨ v 12 ∨ v 14 ∨ v 16
  c1165 : v 6 ∨ v 10 ∨ v 74 ∨ v 75 ∨ v 76
  c1166 : v 6 ∨ v 10 ∨ v 74 ∨ v 75 ∨ ¬ v 72
  c1167 : v 6 ∨ v 10 ∨ v 74 ∨ v 75 ∨ v 16
  c1168 : v 6 ∨ v 10 ∨ v 74 ∨ ¬ v 71 ∨ v 76
  c1171 : v 6 ∨ v 10 ∨ v 74 ∨ v 14 ∨ v 76
  c1173 : v 6 ∨ v 10 ∨ v 74 ∨ v 14 ∨ v 16
  c1174 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ v 75 ∨ v 76
  c1175 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ v 75 ∨ ¬ v 72
  c1176 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ v 75 ∨ v 16
  c1177 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 76
  c1178 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ ¬ v 72
  c1179 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 16
  c1180 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ v 76
  c1181 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ ¬ v 72
  c1182 : v 6 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ v 16
  c1183 : v 6 ∨ v 10 ∨ v 12 ∨ v 75 ∨ v 76
  c1185 : v 6 ∨ v 10 ∨ v 12 ∨ v 75 ∨ v 16
  c1189 : v 6 ∨ v 10 ∨ v 12 ∨ v 14 ∨ v 76
  c1192 : v 8 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c1193 : v 8 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 72
  c1194 : v 8 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 16
  c1195 : v 8 ∨ v 77 ∨ v 78 ∨ ¬ v 71 ∨ v 80
  c1197 : v 8 ∨ v 77 ∨ v 78 ∨ ¬ v 71 ∨ v 16
  c1198 : v 8 ∨ v 77 ∨ v 78 ∨ v 14 ∨ v 80
  c1199 : v 8 ∨ v 77 ∨ v 78 ∨ v 14 ∨ ¬ v 72
  c1200 : v 8 ∨ v 77 ∨ v 78 ∨ v 14 ∨ v 16
  c1201 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ v 79 ∨ v 80
  c1202 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 72
  c1203 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ v 79 ∨ v 16
  c1204 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 80
  c1207 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ v 14 ∨ v 80
  c1208 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ v 14 ∨ ¬ v 72
  c1209 : v 8 ∨ v 77 ∨ ¬ v 70 ∨ v 14 ∨ v 16
  c1210 : v 8 ∨ v 77 ∨ v 12 ∨ v 79 ∨ v 80
  c1211 : v 8 ∨ v 77 ∨ v 12 ∨ v 79 ∨ ¬ v 72
  c1212 : v 8 ∨ v 77 ∨ v 12 ∨ v 79 ∨ v 16
  c1213 : v 8 ∨ v 77 ∨ v 12 ∨ ¬ v 71 ∨ v 80
  c1215 : v 8 ∨ v 77 ∨ v 12 ∨ ¬ v 71 ∨ v 16
  c1216 : v 8 ∨ v 77 ∨ v 12 ∨ v 14 ∨ v 80
  c1217 : v 8 ∨ v 77 ∨ v 12 ∨ v 14 ∨ ¬ v 72
  c1218 : v 8 ∨ v 77 ∨ v 12 ∨ v 14 ∨ v 16
  c1219 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ v 79 ∨ v 80
  c1220 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ v 79 ∨ ¬ v 72
  c1221 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ v 79 ∨ v 16
  c1222 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ ¬ v 71 ∨ v 80
  c1225 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ v 14 ∨ v 80
  c1226 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ v 14 ∨ ¬ v 72
  c1227 : v 8 ∨ ¬ v 69 ∨ v 78 ∨ v 14 ∨ v 16
  c1228 : v 8 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 79 ∨ v 80
  c1230 : v 8 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 79 ∨ v 16
  c1231 : v 8 ∨ ¬ v 69 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 80
  c1234 : v 8 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 14 ∨ v 80
  c1236 : v 8 ∨ ¬ v 69 ∨ ¬ v 70 ∨ v 14 ∨ v 16
  c1237 : v 8 ∨ ¬ v 69 ∨ v 12 ∨ v 79 ∨ v 80
  c1238 : v 8 ∨ ¬ v 69 ∨ v 12 ∨ v 79 ∨ ¬ v 72
  c1239 : v 8 ∨ ¬ v 69 ∨ v 12 ∨ v 79 ∨ v 16
  c1240 : v 8 ∨ ¬ v 69 ∨ v 12 ∨ ¬ v 71 ∨ v 80
  c1243 : v 8 ∨ ¬ v 69 ∨ v 12 ∨ v 14 ∨ v 80
  c1245 : v 8 ∨ ¬ v 69 ∨ v 12 ∨ v 14 ∨ v 16
  c1246 : v 8 ∨ v 10 ∨ v 78 ∨ v 79 ∨ v 80
  c1247 : v 8 ∨ v 10 ∨ v 78 ∨ v 79 ∨ ¬ v 72

structure Input12 (v : Nat → Prop) : Prop where
  c1248 : v 8 ∨ v 10 ∨ v 78 ∨ v 79 ∨ v 16
  c1249 : v 8 ∨ v 10 ∨ v 78 ∨ ¬ v 71 ∨ v 80
  c1251 : v 8 ∨ v 10 ∨ v 78 ∨ ¬ v 71 ∨ v 16
  c1252 : v 8 ∨ v 10 ∨ v 78 ∨ v 14 ∨ v 80
  c1254 : v 8 ∨ v 10 ∨ v 78 ∨ v 14 ∨ v 16
  c1255 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ v 79 ∨ v 80
  c1256 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ v 79 ∨ ¬ v 72
  c1257 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ v 79 ∨ v 16
  c1258 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ v 80
  c1259 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ ¬ v 71 ∨ ¬ v 72
  c1261 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ v 80
  c1263 : v 8 ∨ v 10 ∨ ¬ v 70 ∨ v 14 ∨ v 16
  c1264 : v 8 ∨ v 10 ∨ v 12 ∨ v 79 ∨ v 80
  c1265 : v 8 ∨ v 10 ∨ v 12 ∨ v 79 ∨ ¬ v 72
  c1266 : v 8 ∨ v 10 ∨ v 12 ∨ v 79 ∨ v 16
  c1267 : v 8 ∨ v 10 ∨ v 12 ∨ ¬ v 71 ∨ v 80
  c1270 : v 8 ∨ v 10 ∨ v 12 ∨ v 14 ∨ v 80
  c1272 : v 8 ∨ v 10 ∨ v 12 ∨ v 14 ∨ v 16
  c1273 : v 73 ∨ v 74 ∨ v 75 ∨ v 76
  c1328 : v 17 ∨ v 21 ∨ v 66 ∨ v 67 ∨ v 68
  c1329 : v 17 ∨ v 21 ∨ v 66 ∨ v 67 ∨ ¬ v 76
  c1330 : v 17 ∨ v 21 ∨ v 66 ∨ v 67 ∨ v 24
  c1331 : v 17 ∨ v 21 ∨ v 66 ∨ ¬ v 75 ∨ v 68
  c1332 : v 17 ∨ v 21 ∨ v 66 ∨ ¬ v 75 ∨ ¬ v 76
  c1333 : v 17 ∨ v 21 ∨ v 66 ∨ ¬ v 75 ∨ v 24
  c1334 : v 17 ∨ v 21 ∨ v 66 ∨ v 23 ∨ v 68
  c1336 : v 17 ∨ v 21 ∨ v 66 ∨ v 23 ∨ v 24
  c1337 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ v 67 ∨ v 68
  c1338 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ v 67 ∨ ¬ v 76
  c1339 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ v 67 ∨ v 24
  c1340 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 68
  c1341 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 76
  c1342 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 24
  c1343 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ v 23 ∨ v 68
  c1345 : v 17 ∨ v 21 ∨ ¬ v 74 ∨ v 23 ∨ v 24
  c1346 : v 17 ∨ v 21 ∨ v 22 ∨ v 67 ∨ v 68
  c1347 : v 17 ∨ v 21 ∨ v 22 ∨ v 67 ∨ ¬ v 76
  c1348 : v 17 ∨ v 21 ∨ v 22 ∨ v 67 ∨ v 24
  c1349 : v 17 ∨ v 21 ∨ v 22 ∨ ¬ v 75 ∨ v 68
  c1352 : v 17 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 68
  c1354 : v 17 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24
  c1355 : v 18 ∨ v 69 ∨ v 70 ∨ v 71 ∨ v 72
  c1364 : v 18 ∨ v 69 ∨ ¬ v 74 ∨ v 71 ∨ v 72
  c1365 : v 18 ∨ v 69 ∨ ¬ v 74 ∨ v 71 ∨ ¬ v 76
  c1367 : v 18 ∨ v 69 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 72
  c1368 : v 18 ∨ v 69 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 76
  c1371 : v 18 ∨ v 69 ∨ ¬ v 74 ∨ v 23 ∨ ¬ v 76
  c1373 : v 18 ∨ v 69 ∨ v 22 ∨ v 71 ∨ v 72
  c1374 : v 18 ∨ v 69 ∨ v 22 ∨ v 71 ∨ ¬ v 76
  c1375 : v 18 ∨ v 69 ∨ v 22 ∨ v 71 ∨ v 24
  c1376 : v 18 ∨ v 69 ∨ v 22 ∨ ¬ v 75 ∨ v 72
  c1377 : v 18 ∨ v 69 ∨ v 22 ∨ ¬ v 75 ∨ ¬ v 76
  c1378 : v 18 ∨ v 69 ∨ v 22 ∨ ¬ v 75 ∨ v 24
  c1379 : v 18 ∨ v 69 ∨ v 22 ∨ v 23 ∨ v 72
  c1380 : v 18 ∨ v 69 ∨ v 22 ∨ v 23 ∨ ¬ v 76
  c1391 : v 18 ∨ ¬ v 73 ∨ ¬ v 74 ∨ v 71 ∨ v 72
  c1400 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ v 71 ∨ v 72
  c1401 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ v 71 ∨ ¬ v 76
  c1402 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ v 71 ∨ v 24
  c1403 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ ¬ v 75 ∨ v 72
  c1404 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ ¬ v 75 ∨ ¬ v 76
  c1405 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ ¬ v 75 ∨ v 24
  c1406 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ v 23 ∨ v 72
  c1407 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ v 23 ∨ ¬ v 76
  c1408 : v 18 ∨ ¬ v 73 ∨ v 22 ∨ v 23 ∨ v 24
  c1409 : v 18 ∨ v 21 ∨ v 70 ∨ v 71 ∨ v 72
  c1410 : v 18 ∨ v 21 ∨ v 70 ∨ v 71 ∨ ¬ v 76
  c1411 : v 18 ∨ v 21 ∨ v 70 ∨ v 71 ∨ v 24
  c1412 : v 18 ∨ v 21 ∨ v 70 ∨ ¬ v 75 ∨ v 72
  c1415 : v 18 ∨ v 21 ∨ v 70 ∨ v 23 ∨ v 72
  c1417 : v 18 ∨ v 21 ∨ v 70 ∨ v 23 ∨ v 24
  c1418 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ v 71 ∨ v 72
  c1419 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ v 71 ∨ ¬ v 76
  c1420 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ v 71 ∨ v 24
  c1421 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 72
  c1423 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 24
  c1424 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ v 23 ∨ v 72
  c1425 : v 18 ∨ v 21 ∨ ¬ v 74 ∨ v 23 ∨ ¬ v 76
  c1427 : v 18 ∨ v 21 ∨ v 22 ∨ v 71 ∨ v 72
  c1428 : v 18 ∨ v 21 ∨ v 22 ∨ v 71 ∨ ¬ v 76

structure Input13 (v : Nat → Prop) : Prop where
  c1429 : v 18 ∨ v 21 ∨ v 22 ∨ v 71 ∨ v 24
  c1430 : v 18 ∨ v 21 ∨ v 22 ∨ ¬ v 75 ∨ v 72
  c1432 : v 18 ∨ v 21 ∨ v 22 ∨ ¬ v 75 ∨ v 24
  c1433 : v 18 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 72
  c1435 : v 18 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24
  c1436 : v 20 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c1437 : v 20 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 76
  c1438 : v 20 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 24
  c1439 : v 20 ∨ v 77 ∨ v 78 ∨ ¬ v 75 ∨ v 80
  c1440 : v 20 ∨ v 77 ∨ v 78 ∨ ¬ v 75 ∨ ¬ v 76
  c1441 : v 20 ∨ v 77 ∨ v 78 ∨ ¬ v 75 ∨ v 24
  c1442 : v 20 ∨ v 77 ∨ v 78 ∨ v 23 ∨ v 80
  c1443 : v 20 ∨ v 77 ∨ v 78 ∨ v 23 ∨ ¬ v 76
  c1444 : v 20 ∨ v 77 ∨ v 78 ∨ v 23 ∨ v 24
  c1445 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ v 79 ∨ v 80
  c1446 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ v 79 ∨ ¬ v 76
  c1447 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ v 79 ∨ v 24
  c1448 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 80
  c1449 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ ¬ v 75 ∨ ¬ v 76
  c1450 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 24
  c1451 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ v 23 ∨ v 80
  c1452 : v 20 ∨ v 77 ∨ ¬ v 74 ∨ v 23 ∨ ¬ v 76
  c1454 : v 20 ∨ v 77 ∨ v 22 ∨ v 79 ∨ v 80
  c1455 : v 20 ∨ v 77 ∨ v 22 ∨ v 79 ∨ ¬ v 76
  c1456 : v 20 ∨ v 77 ∨ v 22 ∨ v 79 ∨ v 24
  c1457 : v 20 ∨ v 77 ∨ v 22 ∨ ¬ v 75 ∨ v 80
  c1458 : v 20 ∨ v 77 ∨ v 22 ∨ ¬ v 75 ∨ ¬ v 76
  c1460 : v 20 ∨ v 77 ∨ v 22 ∨ v 23 ∨ v 80
  c1461 : v 20 ∨ v 77 ∨ v 22 ∨ v 23 ∨ ¬ v 76
  c1462 : v 20 ∨ v 77 ∨ v 22 ∨ v 23 ∨ v 24
  c1463 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ v 79 ∨ v 80
  c1464 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ v 79 ∨ ¬ v 76
  c1465 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ v 79 ∨ v 24
  c1466 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ ¬ v 75 ∨ v 80
  c1467 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ ¬ v 75 ∨ ¬ v 76
  c1469 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ v 23 ∨ v 80
  c1470 : v 20 ∨ ¬ v 73 ∨ v 78 ∨ v 23 ∨ ¬ v 76
  c1472 : v 20 ∨ ¬ v 73 ∨ ¬ v 74 ∨ v 79 ∨ v 80
  c1478 : v 20 ∨ ¬ v 73 ∨ ¬ v 74 ∨ v 23 ∨ v 80
  c1480 : v 20 ∨ ¬ v 73 ∨ ¬ v 74 ∨ v 23 ∨ v 24
  c1481 : v 20 ∨ ¬ v 73 ∨ v 22 ∨ v 79 ∨ v 80
  c1482 : v 20 ∨ ¬ v 73 ∨ v 22 ∨ v 79 ∨ ¬ v 76
  c1483 : v 20 ∨ ¬ v 73 ∨ v 22 ∨ v 79 ∨ v 24
  c1487 : v 20 ∨ ¬ v 73 ∨ v 22 ∨ v 23 ∨ v 80
  c1488 : v 20 ∨ ¬ v 73 ∨ v 22 ∨ v 23 ∨ ¬ v 76
  c1489 : v 20 ∨ ¬ v 73 ∨ v 22 ∨ v 23 ∨ v 24
  c1490 : v 20 ∨ v 21 ∨ v 78 ∨ v 79 ∨ v 80
  c1491 : v 20 ∨ v 21 ∨ v 78 ∨ v 79 ∨ ¬ v 76
  c1492 : v 20 ∨ v 21 ∨ v 78 ∨ v 79 ∨ v 24
  c1493 : v 20 ∨ v 21 ∨ v 78 ∨ ¬ v 75 ∨ v 80
  c1494 : v 20 ∨ v 21 ∨ v 78 ∨ ¬ v 75 ∨ ¬ v 76
  c1495 : v 20 ∨ v 21 ∨ v 78 ∨ ¬ v 75 ∨ v 24
  c1496 : v 20 ∨ v 21 ∨ v 78 ∨ v 23 ∨ v 80
  c1497 : v 20 ∨ v 21 ∨ v 78 ∨ v 23 ∨ ¬ v 76
  c1498 : v 20 ∨ v 21 ∨ v 78 ∨ v 23 ∨ v 24
  c1499 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ v 79 ∨ v 80
  c1500 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ v 79 ∨ ¬ v 76
  c1501 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ v 79 ∨ v 24
  c1502 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 80
  c1504 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ ¬ v 75 ∨ v 24
  c1505 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ v 23 ∨ v 80
  c1507 : v 20 ∨ v 21 ∨ ¬ v 74 ∨ v 23 ∨ v 24
  c1508 : v 20 ∨ v 21 ∨ v 22 ∨ v 79 ∨ v 80
  c1509 : v 20 ∨ v 21 ∨ v 22 ∨ v 79 ∨ ¬ v 76
  c1510 : v 20 ∨ v 21 ∨ v 22 ∨ v 79 ∨ v 24
  c1511 : v 20 ∨ v 21 ∨ v 22 ∨ ¬ v 75 ∨ v 80
  c1513 : v 20 ∨ v 21 ∨ v 22 ∨ ¬ v 75 ∨ v 24
  c1514 : v 20 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 80
  c1515 : v 20 ∨ v 21 ∨ v 22 ∨ v 23 ∨ ¬ v 76
  c1516 : v 20 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24
  c1517 : v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c1572 : v 25 ∨ v 29 ∨ v 66 ∨ v 67 ∨ v 68
  c1573 : v 25 ∨ v 29 ∨ v 66 ∨ v 67 ∨ ¬ v 80
  c1574 : v 25 ∨ v 29 ∨ v 66 ∨ v 67 ∨ v 32
  c1575 : v 25 ∨ v 29 ∨ v 66 ∨ ¬ v 79 ∨ v 68
  c1576 : v 25 ∨ v 29 ∨ v 66 ∨ ¬ v 79 ∨ ¬ v 80
  c1577 : v 25 ∨ v 29 ∨ v 66 ∨ ¬ v 79 ∨ v 32
  c1578 : v 25 ∨ v 29 ∨ v 66 ∨ v 31 ∨ v 68
  c1579 : v 25 ∨ v 29 ∨ v 66 ∨ v 31 ∨ ¬ v 80
  c1580 : v 25 ∨ v 29 ∨ v 66 ∨ v 31 ∨ v 32

structure Input14 (v : Nat → Prop) : Prop where
  c1581 : v 25 ∨ v 29 ∨ ¬ v 78 ∨ v 67 ∨ v 68
  c1582 : v 25 ∨ v 29 ∨ ¬ v 78 ∨ v 67 ∨ ¬ v 80
  c1583 : v 25 ∨ v 29 ∨ ¬ v 78 ∨ v 67 ∨ v 32
  c1584 : v 25 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 68
  c1587 : v 25 ∨ v 29 ∨ ¬ v 78 ∨ v 31 ∨ v 68
  c1589 : v 25 ∨ v 29 ∨ ¬ v 78 ∨ v 31 ∨ v 32
  c1590 : v 25 ∨ v 29 ∨ v 30 ∨ v 67 ∨ v 68
  c1591 : v 25 ∨ v 29 ∨ v 30 ∨ v 67 ∨ ¬ v 80
  c1592 : v 25 ∨ v 29 ∨ v 30 ∨ v 67 ∨ v 32
  c1593 : v 25 ∨ v 29 ∨ v 30 ∨ ¬ v 79 ∨ v 68
  c1594 : v 25 ∨ v 29 ∨ v 30 ∨ ¬ v 79 ∨ ¬ v 80
  c1595 : v 25 ∨ v 29 ∨ v 30 ∨ ¬ v 79 ∨ v 32
  c1598 : v 25 ∨ v 29 ∨ v 30 ∨ v 31 ∨ v 32
  c1599 : v 26 ∨ v 69 ∨ v 70 ∨ v 71 ∨ v 72
  c1602 : v 26 ∨ v 69 ∨ v 70 ∨ ¬ v 79 ∨ v 72
  c1603 : v 26 ∨ v 69 ∨ v 70 ∨ ¬ v 79 ∨ ¬ v 80
  c1609 : v 26 ∨ v 69 ∨ ¬ v 78 ∨ v 71 ∨ ¬ v 80
  c1611 : v 26 ∨ v 69 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 72
  c1617 : v 26 ∨ v 69 ∨ v 30 ∨ v 71 ∨ v 72
  c1618 : v 26 ∨ v 69 ∨ v 30 ∨ v 71 ∨ ¬ v 80
  c1619 : v 26 ∨ v 69 ∨ v 30 ∨ v 71 ∨ v 32
  c1620 : v 26 ∨ v 69 ∨ v 30 ∨ ¬ v 79 ∨ v 72
  c1621 : v 26 ∨ v 69 ∨ v 30 ∨ ¬ v 79 ∨ ¬ v 80
  c1622 : v 26 ∨ v 69 ∨ v 30 ∨ ¬ v 79 ∨ v 32
  c1623 : v 26 ∨ v 69 ∨ v 30 ∨ v 31 ∨ v 72
  c1624 : v 26 ∨ v 69 ∨ v 30 ∨ v 31 ∨ ¬ v 80
  c1625 : v 26 ∨ v 69 ∨ v 30 ∨ v 31 ∨ v 32
  c1627 : v 26 ∨ ¬ v 77 ∨ v 70 ∨ v 71 ∨ ¬ v 80
  c1629 : v 26 ∨ ¬ v 77 ∨ v 70 ∨ ¬ v 79 ∨ v 72
  c1644 : v 26 ∨ ¬ v 77 ∨ v 30 ∨ v 71 ∨ v 72
  c1645 : v 26 ∨ ¬ v 77 ∨ v 30 ∨ v 71 ∨ ¬ v 80
  c1646 : v 26 ∨ ¬ v 77 ∨ v 30 ∨ v 71 ∨ v 32
  c1647 : v 26 ∨ ¬ v 77 ∨ v 30 ∨ ¬ v 79 ∨ v 72
  c1648 : v 26 ∨ ¬ v 77 ∨ v 30 ∨ ¬ v 79 ∨ ¬ v 80
  c1650 : v 26 ∨ ¬ v 77 ∨ v 30 ∨ v 31 ∨ v 72
  c1653 : v 26 ∨ v 29 ∨ v 70 ∨ v 71 ∨ v 72
  c1654 : v 26 ∨ v 29 ∨ v 70 ∨ v 71 ∨ ¬ v 80
  c1655 : v 26 ∨ v 29 ∨ v 70 ∨ v 71 ∨ v 32
  c1656 : v 26 ∨ v 29 ∨ v 70 ∨ ¬ v 79 ∨ v 72
  c1657 : v 26 ∨ v 29 ∨ v 70 ∨ ¬ v 79 ∨ ¬ v 80
  c1658 : v 26 ∨ v 29 ∨ v 70 ∨ ¬ v 79 ∨ v 32
  c1659 : v 26 ∨ v 29 ∨ v 70 ∨ v 31 ∨ v 72
  c1661 : v 26 ∨ v 29 ∨ v 70 ∨ v 31 ∨ v 32
  c1662 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ v 71 ∨ v 72
  c1663 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ v 71 ∨ ¬ v 80
  c1664 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ v 71 ∨ v 32
  c1665 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 72
  c1667 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 32
  c1668 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ v 31 ∨ v 72
  c1669 : v 26 ∨ v 29 ∨ ¬ v 78 ∨ v 31 ∨ ¬ v 80
  c1671 : v 26 ∨ v 29 ∨ v 30 ∨ v 71 ∨ v 72
  c1672 : v 26 ∨ v 29 ∨ v 30 ∨ v 71 ∨ ¬ v 80
  c1673 : v 26 ∨ v 29 ∨ v 30 ∨ v 71 ∨ v 32
  c1674 : v 26 ∨ v 29 ∨ v 30 ∨ ¬ v 79 ∨ v 72
  c1676 : v 26 ∨ v 29 ∨ v 30 ∨ ¬ v 79 ∨ v 32
  c1677 : v 26 ∨ v 29 ∨ v 30 ∨ v 31 ∨ v 72
  c1678 : v 26 ∨ v 29 ∨ v 30 ∨ v 31 ∨ ¬ v 80
  c1679 : v 26 ∨ v 29 ∨ v 30 ∨ v 31 ∨ v 32
  c1680 : v 27 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 76
  c1681 : v 27 ∨ v 73 ∨ v 74 ∨ v 75 ∨ ¬ v 80
  c1682 : v 27 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 32
  c1683 : v 27 ∨ v 73 ∨ v 74 ∨ ¬ v 79 ∨ v 76
  c1684 : v 27 ∨ v 73 ∨ v 74 ∨ ¬ v 79 ∨ ¬ v 80
  c1685 : v 27 ∨ v 73 ∨ v 74 ∨ ¬ v 79 ∨ v 32
  c1686 : v 27 ∨ v 73 ∨ v 74 ∨ v 31 ∨ v 76
  c1687 : v 27 ∨ v 73 ∨ v 74 ∨ v 31 ∨ ¬ v 80
  c1688 : v 27 ∨ v 73 ∨ v 74 ∨ v 31 ∨ v 32
  c1689 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ v 75 ∨ v 76
  c1690 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 80
  c1691 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ v 75 ∨ v 32
  c1692 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 76
  c1693 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80
  c1695 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ v 31 ∨ v 76
  c1696 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ v 31 ∨ ¬ v 80
  c1697 : v 27 ∨ v 73 ∨ ¬ v 78 ∨ v 31 ∨ v 32
  c1698 : v 27 ∨ v 73 ∨ v 30 ∨ v 75 ∨ v 76
  c1699 : v 27 ∨ v 73 ∨ v 30 ∨ v 75 ∨ ¬ v 80
  c1700 : v 27 ∨ v 73 ∨ v 30 ∨ v 75 ∨ v 32
  c1701 : v 27 ∨ v 73 ∨ v 30 ∨ ¬ v 79 ∨ v 76
  c1702 : v 27 ∨ v 73 ∨ v 30 ∨ ¬ v 79 ∨ ¬ v 80

structure Input15 (v : Nat → Prop) : Prop where
  c1703 : v 27 ∨ v 73 ∨ v 30 ∨ ¬ v 79 ∨ v 32
  c1704 : v 27 ∨ v 73 ∨ v 30 ∨ v 31 ∨ v 76
  c1705 : v 27 ∨ v 73 ∨ v 30 ∨ v 31 ∨ ¬ v 80
  c1706 : v 27 ∨ v 73 ∨ v 30 ∨ v 31 ∨ v 32
  c1707 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ v 75 ∨ v 76
  c1708 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ v 75 ∨ ¬ v 80
  c1710 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ ¬ v 79 ∨ v 76
  c1711 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ ¬ v 79 ∨ ¬ v 80
  c1713 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ v 31 ∨ v 76
  c1714 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ v 31 ∨ ¬ v 80
  c1715 : v 27 ∨ ¬ v 77 ∨ v 74 ∨ v 31 ∨ v 32
  c1717 : v 27 ∨ ¬ v 77 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 80
  c1719 : v 27 ∨ ¬ v 77 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 76
  c1722 : v 27 ∨ ¬ v 77 ∨ ¬ v 78 ∨ v 31 ∨ v 76
  c1723 : v 27 ∨ ¬ v 77 ∨ ¬ v 78 ∨ v 31 ∨ ¬ v 80
  c1725 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ v 75 ∨ v 76
  c1726 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ v 75 ∨ ¬ v 80
  c1727 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ v 75 ∨ v 32
  c1728 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ ¬ v 79 ∨ v 76
  c1729 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ ¬ v 79 ∨ ¬ v 80
  c1730 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ ¬ v 79 ∨ v 32
  c1731 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ v 31 ∨ v 76
  c1732 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ v 31 ∨ ¬ v 80
  c1733 : v 27 ∨ ¬ v 77 ∨ v 30 ∨ v 31 ∨ v 32
  c1734 : v 27 ∨ v 29 ∨ v 74 ∨ v 75 ∨ v 76
  c1735 : v 27 ∨ v 29 ∨ v 74 ∨ v 75 ∨ ¬ v 80
  c1736 : v 27 ∨ v 29 ∨ v 74 ∨ v 75 ∨ v 32
  c1737 : v 27 ∨ v 29 ∨ v 74 ∨ ¬ v 79 ∨ v 76
  c1738 : v 27 ∨ v 29 ∨ v 74 ∨ ¬ v 79 ∨ ¬ v 80
  c1739 : v 27 ∨ v 29 ∨ v 74 ∨ ¬ v 79 ∨ v 32
  c1740 : v 27 ∨ v 29 ∨ v 74 ∨ v 31 ∨ v 76
  c1741 : v 27 ∨ v 29 ∨ v 74 ∨ v 31 ∨ ¬ v 80
  c1742 : v 27 ∨ v 29 ∨ v 74 ∨ v 31 ∨ v 32
  c1743 : v 27 ∨ v 29 ∨ ¬ v 78 ∨ v 75 ∨ v 76
  c1744 : v 27 ∨ v 29 ∨ ¬ v 78 ∨ v 75 ∨ ¬ v 80
  c1745 : v 27 ∨ v 29 ∨ ¬ v 78 ∨ v 75 ∨ v 32
  c1746 : v 27 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 79 ∨ v 76
  c1749 : v 27 ∨ v 29 ∨ ¬ v 78 ∨ v 31 ∨ v 76
  c1750 : v 27 ∨ v 29 ∨ ¬ v 78 ∨ v 31 ∨ ¬ v 80
  c1752 : v 27 ∨ v 29 ∨ v 30 ∨ v 75 ∨ v 76
  c1753 : v 27 ∨ v 29 ∨ v 30 ∨ v 75 ∨ ¬ v 80
  c1754 : v 27 ∨ v 29 ∨ v 30 ∨ v 75 ∨ v 32
  c1755 : v 27 ∨ v 29 ∨ v 30 ∨ ¬ v 79 ∨ v 76
  c1758 : v 27 ∨ v 29 ∨ v 30 ∨ v 31 ∨ v 76
  c1759 : v 27 ∨ v 29 ∨ v 30 ∨ v 31 ∨ ¬ v 80
  c1760 : v 27 ∨ v 29 ∨ v 30 ∨ v 31 ∨ v 32
  c1761 : v 81 ∨ v 82 ∨ v 83 ∨ v 84
  c1816 : v 33 ∨ v 37 ∨ v 66 ∨ v 67 ∨ v 68
  c1817 : v 33 ∨ v 37 ∨ v 66 ∨ v 67 ∨ ¬ v 84
  c1818 : v 33 ∨ v 37 ∨ v 66 ∨ v 67 ∨ v 40
  c1819 : v 33 ∨ v 37 ∨ v 66 ∨ ¬ v 83 ∨ v 68
  c1820 : v 33 ∨ v 37 ∨ v 66 ∨ ¬ v 83 ∨ ¬ v 84
  c1821 : v 33 ∨ v 37 ∨ v 66 ∨ ¬ v 83 ∨ v 40
  c1822 : v 33 ∨ v 37 ∨ v 66 ∨ v 39 ∨ v 68
  c1823 : v 33 ∨ v 37 ∨ v 66 ∨ v 39 ∨ ¬ v 84
  c1824 : v 33 ∨ v 37 ∨ v 66 ∨ v 39 ∨ v 40
  c1825 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ v 67 ∨ v 68
  c1826 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ v 67 ∨ ¬ v 84
  c1827 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ v 67 ∨ v 40
  c1828 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ ¬ v 83 ∨ v 68
  c1830 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ ¬ v 83 ∨ v 40
  c1831 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ v 39 ∨ v 68
  c1832 : v 33 ∨ v 37 ∨ ¬ v 82 ∨ v 39 ∨ ¬ v 84
  c1834 : v 33 ∨ v 37 ∨ v 38 ∨ v 67 ∨ v 68
  c1835 : v 33 ∨ v 37 ∨ v 38 ∨ v 67 ∨ ¬ v 84
  c1836 : v 33 ∨ v 37 ∨ v 38 ∨ v 67 ∨ v 40
  c1837 : v 33 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 68
  c1839 : v 33 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 40
  c1842 : v 33 ∨ v 37 ∨ v 38 ∨ v 39 ∨ v 40
  c1844 : v 34 ∨ v 69 ∨ v 70 ∨ v 71 ∨ ¬ v 84
  c1852 : v 34 ∨ v 69 ∨ ¬ v 82 ∨ v 71 ∨ v 72
  c1861 : v 34 ∨ v 69 ∨ v 38 ∨ v 71 ∨ v 72
  c1862 : v 34 ∨ v 69 ∨ v 38 ∨ v 71 ∨ ¬ v 84
  c1863 : v 34 ∨ v 69 ∨ v 38 ∨ v 71 ∨ v 40
  c1864 : v 34 ∨ v 69 ∨ v 38 ∨ ¬ v 83 ∨ v 72
  c1866 : v 34 ∨ v 69 ∨ v 38 ∨ ¬ v 83 ∨ v 40
  c1867 : v 34 ∨ v 69 ∨ v 38 ∨ v 39 ∨ v 72
  c1868 : v 34 ∨ v 69 ∨ v 38 ∨ v 39 ∨ ¬ v 84
  c1869 : v 34 ∨ v 69 ∨ v 38 ∨ v 39 ∨ v 40
  c1888 : v 34 ∨ ¬ v 81 ∨ v 38 ∨ v 71 ∨ v 72

structure Input16 (v : Nat → Prop) : Prop where
  c1889 : v 34 ∨ ¬ v 81 ∨ v 38 ∨ v 71 ∨ ¬ v 84
  c1890 : v 34 ∨ ¬ v 81 ∨ v 38 ∨ v 71 ∨ v 40
  c1891 : v 34 ∨ ¬ v 81 ∨ v 38 ∨ ¬ v 83 ∨ v 72
  c1894 : v 34 ∨ ¬ v 81 ∨ v 38 ∨ v 39 ∨ v 72
  c1897 : v 34 ∨ v 37 ∨ v 70 ∨ v 71 ∨ v 72
  c1898 : v 34 ∨ v 37 ∨ v 70 ∨ v 71 ∨ ¬ v 84
  c1899 : v 34 ∨ v 37 ∨ v 70 ∨ v 71 ∨ v 40
  c1900 : v 34 ∨ v 37 ∨ v 70 ∨ ¬ v 83 ∨ v 72
  c1901 : v 34 ∨ v 37 ∨ v 70 ∨ ¬ v 83 ∨ ¬ v 84
  c1902 : v 34 ∨ v 37 ∨ v 70 ∨ ¬ v 83 ∨ v 40
  c1903 : v 34 ∨ v 37 ∨ v 70 ∨ v 39 ∨ v 72
  c1904 : v 34 ∨ v 37 ∨ v 70 ∨ v 39 ∨ ¬ v 84
  c1905 : v 34 ∨ v 37 ∨ v 70 ∨ v 39 ∨ v 40
  c1906 : v 34 ∨ v 37 ∨ ¬ v 82 ∨ v 71 ∨ v 72
  c1908 : v 34 ∨ v 37 ∨ ¬ v 82 ∨ v 71 ∨ v 40
  c1915 : v 34 ∨ v 37 ∨ v 38 ∨ v 71 ∨ v 72
  c1916 : v 34 ∨ v 37 ∨ v 38 ∨ v 71 ∨ ¬ v 84
  c1917 : v 34 ∨ v 37 ∨ v 38 ∨ v 71 ∨ v 40
  c1918 : v 34 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 72
  c1920 : v 34 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 40
  c1921 : v 34 ∨ v 37 ∨ v 38 ∨ v 39 ∨ v 72
  c1922 : v 34 ∨ v 37 ∨ v 38 ∨ v 39 ∨ ¬ v 84
  c1923 : v 34 ∨ v 37 ∨ v 38 ∨ v 39 ∨ v 40
  c1924 : v 35 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 76
  c1925 : v 35 ∨ v 73 ∨ v 74 ∨ v 75 ∨ ¬ v 84
  c1926 : v 35 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 40
  c1927 : v 35 ∨ v 73 ∨ v 74 ∨ ¬ v 83 ∨ v 76
  c1929 : v 35 ∨ v 73 ∨ v 74 ∨ ¬ v 83 ∨ v 40
  c1930 : v 35 ∨ v 73 ∨ v 74 ∨ v 39 ∨ v 76
  c1931 : v 35 ∨ v 73 ∨ v 74 ∨ v 39 ∨ ¬ v 84
  c1932 : v 35 ∨ v 73 ∨ v 74 ∨ v 39 ∨ v 40
  c1933 : v 35 ∨ v 73 ∨ ¬ v 82 ∨ v 75 ∨ v 76
  c1935 : v 35 ∨ v 73 ∨ ¬ v 82 ∨ v 75 ∨ v 40
  c1938 : v 35 ∨ v 73 ∨ ¬ v 82 ∨ ¬ v 83 ∨ v 40
  c1939 : v 35 ∨ v 73 ∨ ¬ v 82 ∨ v 39 ∨ v 76
  c1941 : v 35 ∨ v 73 ∨ ¬ v 82 ∨ v 39 ∨ v 40
  c1942 : v 35 ∨ v 73 ∨ v 38 ∨ v 75 ∨ v 76
  c1943 : v 35 ∨ v 73 ∨ v 38 ∨ v 75 ∨ ¬ v 84
  c1944 : v 35 ∨ v 73 ∨ v 38 ∨ v 75 ∨ v 40
  c1945 : v 35 ∨ v 73 ∨ v 38 ∨ ¬ v 83 ∨ v 76
  c1946 : v 35 ∨ v 73 ∨ v 38 ∨ ¬ v 83 ∨ ¬ v 84
  c1947 : v 35 ∨ v 73 ∨ v 38 ∨ ¬ v 83 ∨ v 40
  c1948 : v 35 ∨ v 73 ∨ v 38 ∨ v 39 ∨ v 76
  c1949 : v 35 ∨ v 73 ∨ v 38 ∨ v 39 ∨ ¬ v 84
  c1950 : v 35 ∨ v 73 ∨ v 38 ∨ v 39 ∨ v 40
  c1951 : v 35 ∨ ¬ v 81 ∨ v 74 ∨ v 75 ∨ v 76
  c1952 : v 35 ∨ ¬ v 81 ∨ v 74 ∨ v 75 ∨ ¬ v 84
  c1954 : v 35 ∨ ¬ v 81 ∨ v 74 ∨ ¬ v 83 ∨ v 76
  c1957 : v 35 ∨ ¬ v 81 ∨ v 74 ∨ v 39 ∨ v 76
  c1958 : v 35 ∨ ¬ v 81 ∨ v 74 ∨ v 39 ∨ ¬ v 84
  c1959 : v 35 ∨ ¬ v 81 ∨ v 74 ∨ v 39 ∨ v 40
  c1969 : v 35 ∨ ¬ v 81 ∨ v 38 ∨ v 75 ∨ v 76
  c1971 : v 35 ∨ ¬ v 81 ∨ v 38 ∨ v 75 ∨ v 40
  c1975 : v 35 ∨ ¬ v 81 ∨ v 38 ∨ v 39 ∨ v 76
  c1977 : v 35 ∨ ¬ v 81 ∨ v 38 ∨ v 39 ∨ v 40
  c1978 : v 35 ∨ v 37 ∨ v 74 ∨ v 75 ∨ v 76
  c1979 : v 35 ∨ v 37 ∨ v 74 ∨ v 75 ∨ ¬ v 84
  c1980 : v 35 ∨ v 37 ∨ v 74 ∨ v 75 ∨ v 40
  c1981 : v 35 ∨ v 37 ∨ v 74 ∨ ¬ v 83 ∨ v 76
  c1982 : v 35 ∨ v 37 ∨ v 74 ∨ ¬ v 83 ∨ ¬ v 84
  c1983 : v 35 ∨ v 37 ∨ v 74 ∨ ¬ v 83 ∨ v 40
  c1984 : v 35 ∨ v 37 ∨ v 74 ∨ v 39 ∨ v 76
  c1985 : v 35 ∨ v 37 ∨ v 74 ∨ v 39 ∨ ¬ v 84
  c1986 : v 35 ∨ v 37 ∨ v 74 ∨ v 39 ∨ v 40
  c1987 : v 35 ∨ v 37 ∨ ¬ v 82 ∨ v 75 ∨ v 76
  c1996 : v 35 ∨ v 37 ∨ v 38 ∨ v 75 ∨ v 76
  c1998 : v 35 ∨ v 37 ∨ v 38 ∨ v 75 ∨ v 40
  c1999 : v 35 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 76
  c2002 : v 35 ∨ v 37 ∨ v 38 ∨ v 39 ∨ v 76
  c2003 : v 35 ∨ v 37 ∨ v 38 ∨ v 39 ∨ ¬ v 84
  c2005 : v 36 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c2006 : v 36 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 84
  c2007 : v 36 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 40
  c2008 : v 36 ∨ v 77 ∨ v 78 ∨ ¬ v 83 ∨ v 80
  c2010 : v 36 ∨ v 77 ∨ v 78 ∨ ¬ v 83 ∨ v 40
  c2011 : v 36 ∨ v 77 ∨ v 78 ∨ v 39 ∨ v 80
  c2012 : v 36 ∨ v 77 ∨ v 78 ∨ v 39 ∨ ¬ v 84
  c2013 : v 36 ∨ v 77 ∨ v 78 ∨ v 39 ∨ v 40
  c2014 : v 36 ∨ v 77 ∨ ¬ v 82 ∨ v 79 ∨ v 80
  c2015 : v 36 ∨ v 77 ∨ ¬ v 82 ∨ v 79 ∨ ¬ v 84

structure Input17 (v : Nat → Prop) : Prop where
  c2016 : v 36 ∨ v 77 ∨ ¬ v 82 ∨ v 79 ∨ v 40
  c2020 : v 36 ∨ v 77 ∨ ¬ v 82 ∨ v 39 ∨ v 80
  c2023 : v 36 ∨ v 77 ∨ v 38 ∨ v 79 ∨ v 80
  c2024 : v 36 ∨ v 77 ∨ v 38 ∨ v 79 ∨ ¬ v 84
  c2025 : v 36 ∨ v 77 ∨ v 38 ∨ v 79 ∨ v 40
  c2026 : v 36 ∨ v 77 ∨ v 38 ∨ ¬ v 83 ∨ v 80
  c2028 : v 36 ∨ v 77 ∨ v 38 ∨ ¬ v 83 ∨ v 40
  c2029 : v 36 ∨ v 77 ∨ v 38 ∨ v 39 ∨ v 80
  c2030 : v 36 ∨ v 77 ∨ v 38 ∨ v 39 ∨ ¬ v 84
  c2031 : v 36 ∨ v 77 ∨ v 38 ∨ v 39 ∨ v 40
  c2033 : v 36 ∨ ¬ v 81 ∨ v 78 ∨ v 79 ∨ ¬ v 84
  c2034 : v 36 ∨ ¬ v 81 ∨ v 78 ∨ v 79 ∨ v 40
  c2038 : v 36 ∨ ¬ v 81 ∨ v 78 ∨ v 39 ∨ v 80
  c2052 : v 36 ∨ ¬ v 81 ∨ v 38 ∨ v 79 ∨ v 40
  c2058 : v 36 ∨ ¬ v 81 ∨ v 38 ∨ v 39 ∨ v 40
  c2059 : v 36 ∨ v 37 ∨ v 78 ∨ v 79 ∨ v 80
  c2060 : v 36 ∨ v 37 ∨ v 78 ∨ v 79 ∨ ¬ v 84
  c2061 : v 36 ∨ v 37 ∨ v 78 ∨ v 79 ∨ v 40
  c2062 : v 36 ∨ v 37 ∨ v 78 ∨ ¬ v 83 ∨ v 80
  c2064 : v 36 ∨ v 37 ∨ v 78 ∨ ¬ v 83 ∨ v 40
  c2065 : v 36 ∨ v 37 ∨ v 78 ∨ v 39 ∨ v 80
  c2066 : v 36 ∨ v 37 ∨ v 78 ∨ v 39 ∨ ¬ v 84
  c2067 : v 36 ∨ v 37 ∨ v 78 ∨ v 39 ∨ v 40
  c2068 : v 36 ∨ v 37 ∨ ¬ v 82 ∨ v 79 ∨ v 80
  c2069 : v 36 ∨ v 37 ∨ ¬ v 82 ∨ v 79 ∨ ¬ v 84
  c2070 : v 36 ∨ v 37 ∨ ¬ v 82 ∨ v 79 ∨ v 40
  c2076 : v 36 ∨ v 37 ∨ ¬ v 82 ∨ v 39 ∨ v 40
  c2077 : v 36 ∨ v 37 ∨ v 38 ∨ v 79 ∨ v 80
  c2078 : v 36 ∨ v 37 ∨ v 38 ∨ v 79 ∨ ¬ v 84
  c2079 : v 36 ∨ v 37 ∨ v 38 ∨ v 79 ∨ v 40
  c2080 : v 36 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 80
  c2082 : v 36 ∨ v 37 ∨ v 38 ∨ ¬ v 83 ∨ v 40
  c2083 : v 36 ∨ v 37 ∨ v 38 ∨ v 39 ∨ v 80
  c2084 : v 36 ∨ v 37 ∨ v 38 ∨ v 39 ∨ ¬ v 84
  c2085 : v 36 ∨ v 37 ∨ v 38 ∨ v 39 ∨ v 40
  c2086 : v 85 ∨ v 86 ∨ v 87 ∨ v 88
  c2141 : v 41 ∨ v 45 ∨ v 66 ∨ v 67 ∨ v 68
  c2142 : v 41 ∨ v 45 ∨ v 66 ∨ v 67 ∨ ¬ v 88
  c2143 : v 41 ∨ v 45 ∨ v 66 ∨ v 67 ∨ v 48
  c2144 : v 41 ∨ v 45 ∨ v 66 ∨ ¬ v 87 ∨ v 68
  c2145 : v 41 ∨ v 45 ∨ v 66 ∨ ¬ v 87 ∨ ¬ v 88
  c2146 : v 41 ∨ v 45 ∨ v 66 ∨ ¬ v 87 ∨ v 48
  c2147 : v 41 ∨ v 45 ∨ v 66 ∨ v 47 ∨ v 68
  c2148 : v 41 ∨ v 45 ∨ v 66 ∨ v 47 ∨ ¬ v 88
  c2149 : v 41 ∨ v 45 ∨ v 66 ∨ v 47 ∨ v 48
  c2150 : v 41 ∨ v 45 ∨ ¬ v 86 ∨ v 67 ∨ v 68
  c2151 : v 41 ∨ v 45 ∨ ¬ v 86 ∨ v 67 ∨ ¬ v 88
  c2152 : v 41 ∨ v 45 ∨ ¬ v 86 ∨ v 67 ∨ v 48
  c2153 : v 41 ∨ v 45 ∨ ¬ v 86 ∨ ¬ v 87 ∨ v 68
  c2156 : v 41 ∨ v 45 ∨ ¬ v 86 ∨ v 47 ∨ v 68
  c2158 : v 41 ∨ v 45 ∨ ¬ v 86 ∨ v 47 ∨ v 48
  c2159 : v 41 ∨ v 45 ∨ v 46 ∨ v 67 ∨ v 68
  c2160 : v 41 ∨ v 45 ∨ v 46 ∨ v 67 ∨ ¬ v 88
  c2161 : v 41 ∨ v 45 ∨ v 46 ∨ v 67 ∨ v 48
  c2162 : v 41 ∨ v 45 ∨ v 46 ∨ ¬ v 87 ∨ v 68
  c2165 : v 41 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 68
  c2166 : v 41 ∨ v 45 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2167 : v 41 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 48
  c2186 : v 42 ∨ v 69 ∨ v 46 ∨ v 71 ∨ v 72
  c2187 : v 42 ∨ v 69 ∨ v 46 ∨ v 71 ∨ ¬ v 88
  c2188 : v 42 ∨ v 69 ∨ v 46 ∨ v 71 ∨ v 48
  c2189 : v 42 ∨ v 69 ∨ v 46 ∨ ¬ v 87 ∨ v 72
  c2190 : v 42 ∨ v 69 ∨ v 46 ∨ ¬ v 87 ∨ ¬ v 88
  c2191 : v 42 ∨ v 69 ∨ v 46 ∨ ¬ v 87 ∨ v 48
  c2192 : v 42 ∨ v 69 ∨ v 46 ∨ v 47 ∨ v 72
  c2193 : v 42 ∨ v 69 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2194 : v 42 ∨ v 69 ∨ v 46 ∨ v 47 ∨ v 48
  c2213 : v 42 ∨ ¬ v 85 ∨ v 46 ∨ v 71 ∨ v 72
  c2214 : v 42 ∨ ¬ v 85 ∨ v 46 ∨ v 71 ∨ ¬ v 88
  c2215 : v 42 ∨ ¬ v 85 ∨ v 46 ∨ v 71 ∨ v 48
  c2219 : v 42 ∨ ¬ v 85 ∨ v 46 ∨ v 47 ∨ v 72
  c2222 : v 42 ∨ v 45 ∨ v 70 ∨ v 71 ∨ v 72
  c2223 : v 42 ∨ v 45 ∨ v 70 ∨ v 71 ∨ ¬ v 88
  c2224 : v 42 ∨ v 45 ∨ v 70 ∨ v 71 ∨ v 48
  c2225 : v 42 ∨ v 45 ∨ v 70 ∨ ¬ v 87 ∨ v 72
  c2226 : v 42 ∨ v 45 ∨ v 70 ∨ ¬ v 87 ∨ ¬ v 88
  c2228 : v 42 ∨ v 45 ∨ v 70 ∨ v 47 ∨ v 72
  c2229 : v 42 ∨ v 45 ∨ v 70 ∨ v 47 ∨ ¬ v 88
  c2233 : v 42 ∨ v 45 ∨ ¬ v 86 ∨ v 71 ∨ v 48
  c2240 : v 42 ∨ v 45 ∨ v 46 ∨ v 71 ∨ v 72

structure Input18 (v : Nat → Prop) : Prop where
  c2241 : v 42 ∨ v 45 ∨ v 46 ∨ v 71 ∨ ¬ v 88
  c2242 : v 42 ∨ v 45 ∨ v 46 ∨ v 71 ∨ v 48
  c2243 : v 42 ∨ v 45 ∨ v 46 ∨ ¬ v 87 ∨ v 72
  c2245 : v 42 ∨ v 45 ∨ v 46 ∨ ¬ v 87 ∨ v 48
  c2246 : v 42 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 72
  c2247 : v 42 ∨ v 45 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2248 : v 42 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 48
  c2249 : v 43 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 76
  c2250 : v 43 ∨ v 73 ∨ v 74 ∨ v 75 ∨ ¬ v 88
  c2251 : v 43 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 48
  c2252 : v 43 ∨ v 73 ∨ v 74 ∨ ¬ v 87 ∨ v 76
  c2255 : v 43 ∨ v 73 ∨ v 74 ∨ v 47 ∨ v 76
  c2256 : v 43 ∨ v 73 ∨ v 74 ∨ v 47 ∨ ¬ v 88
  c2257 : v 43 ∨ v 73 ∨ v 74 ∨ v 47 ∨ v 48
  c2258 : v 43 ∨ v 73 ∨ ¬ v 86 ∨ v 75 ∨ v 76
  c2260 : v 43 ∨ v 73 ∨ ¬ v 86 ∨ v 75 ∨ v 48
  c2264 : v 43 ∨ v 73 ∨ ¬ v 86 ∨ v 47 ∨ v 76
  c2265 : v 43 ∨ v 73 ∨ ¬ v 86 ∨ v 47 ∨ ¬ v 88
  c2267 : v 43 ∨ v 73 ∨ v 46 ∨ v 75 ∨ v 76
  c2268 : v 43 ∨ v 73 ∨ v 46 ∨ v 75 ∨ ¬ v 88
  c2269 : v 43 ∨ v 73 ∨ v 46 ∨ v 75 ∨ v 48
  c2270 : v 43 ∨ v 73 ∨ v 46 ∨ ¬ v 87 ∨ v 76
  c2272 : v 43 ∨ v 73 ∨ v 46 ∨ ¬ v 87 ∨ v 48
  c2273 : v 43 ∨ v 73 ∨ v 46 ∨ v 47 ∨ v 76
  c2274 : v 43 ∨ v 73 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2275 : v 43 ∨ v 73 ∨ v 46 ∨ v 47 ∨ v 48
  c2276 : v 43 ∨ ¬ v 85 ∨ v 74 ∨ v 75 ∨ v 76
  c2279 : v 43 ∨ ¬ v 85 ∨ v 74 ∨ ¬ v 87 ∨ v 76
  c2282 : v 43 ∨ ¬ v 85 ∨ v 74 ∨ v 47 ∨ v 76
  c2283 : v 43 ∨ ¬ v 85 ∨ v 74 ∨ v 47 ∨ ¬ v 88
  c2284 : v 43 ∨ ¬ v 85 ∨ v 74 ∨ v 47 ∨ v 48
  c2294 : v 43 ∨ ¬ v 85 ∨ v 46 ∨ v 75 ∨ v 76
  c2300 : v 43 ∨ ¬ v 85 ∨ v 46 ∨ v 47 ∨ v 76
  c2303 : v 43 ∨ v 45 ∨ v 74 ∨ v 75 ∨ v 76
  c2304 : v 43 ∨ v 45 ∨ v 74 ∨ v 75 ∨ ¬ v 88
  c2305 : v 43 ∨ v 45 ∨ v 74 ∨ v 75 ∨ v 48
  c2306 : v 43 ∨ v 45 ∨ v 74 ∨ ¬ v 87 ∨ v 76
  c2308 : v 43 ∨ v 45 ∨ v 74 ∨ ¬ v 87 ∨ v 48
  c2309 : v 43 ∨ v 45 ∨ v 74 ∨ v 47 ∨ v 76
  c2310 : v 43 ∨ v 45 ∨ v 74 ∨ v 47 ∨ ¬ v 88
  c2311 : v 43 ∨ v 45 ∨ v 74 ∨ v 47 ∨ v 48
  c2312 : v 43 ∨ v 45 ∨ ¬ v 86 ∨ v 75 ∨ v 76
  c2314 : v 43 ∨ v 45 ∨ ¬ v 86 ∨ v 75 ∨ v 48
  c2318 : v 43 ∨ v 45 ∨ ¬ v 86 ∨ v 47 ∨ v 76
  c2321 : v 43 ∨ v 45 ∨ v 46 ∨ v 75 ∨ v 76
  c2323 : v 43 ∨ v 45 ∨ v 46 ∨ v 75 ∨ v 48
  c2327 : v 43 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 76
  c2328 : v 43 ∨ v 45 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2329 : v 43 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 48
  c2330 : v 44 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c2331 : v 44 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 88
  c2332 : v 44 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 48
  c2333 : v 44 ∨ v 77 ∨ v 78 ∨ ¬ v 87 ∨ v 80
  c2335 : v 44 ∨ v 77 ∨ v 78 ∨ ¬ v 87 ∨ v 48
  c2336 : v 44 ∨ v 77 ∨ v 78 ∨ v 47 ∨ v 80
  c2337 : v 44 ∨ v 77 ∨ v 78 ∨ v 47 ∨ ¬ v 88
  c2338 : v 44 ∨ v 77 ∨ v 78 ∨ v 47 ∨ v 48
  c2339 : v 44 ∨ v 77 ∨ ¬ v 86 ∨ v 79 ∨ v 80
  c2345 : v 44 ∨ v 77 ∨ ¬ v 86 ∨ v 47 ∨ v 80
  c2348 : v 44 ∨ v 77 ∨ v 46 ∨ v 79 ∨ v 80
  c2349 : v 44 ∨ v 77 ∨ v 46 ∨ v 79 ∨ ¬ v 88
  c2350 : v 44 ∨ v 77 ∨ v 46 ∨ v 79 ∨ v 48
  c2351 : v 44 ∨ v 77 ∨ v 46 ∨ ¬ v 87 ∨ v 80
  c2354 : v 44 ∨ v 77 ∨ v 46 ∨ v 47 ∨ v 80
  c2355 : v 44 ∨ v 77 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2356 : v 44 ∨ v 77 ∨ v 46 ∨ v 47 ∨ v 48
  c2357 : v 44 ∨ ¬ v 85 ∨ v 78 ∨ v 79 ∨ v 80
  c2358 : v 44 ∨ ¬ v 85 ∨ v 78 ∨ v 79 ∨ ¬ v 88
  c2359 : v 44 ∨ ¬ v 85 ∨ v 78 ∨ v 79 ∨ v 48
  c2363 : v 44 ∨ ¬ v 85 ∨ v 78 ∨ v 47 ∨ v 80
  c2365 : v 44 ∨ ¬ v 85 ∨ v 78 ∨ v 47 ∨ v 48
  c2377 : v 44 ∨ ¬ v 85 ∨ v 46 ∨ v 79 ∨ v 48
  c2381 : v 44 ∨ ¬ v 85 ∨ v 46 ∨ v 47 ∨ v 80
  c2384 : v 44 ∨ v 45 ∨ v 78 ∨ v 79 ∨ v 80
  c2385 : v 44 ∨ v 45 ∨ v 78 ∨ v 79 ∨ ¬ v 88
  c2386 : v 44 ∨ v 45 ∨ v 78 ∨ v 79 ∨ v 48
  c2387 : v 44 ∨ v 45 ∨ v 78 ∨ ¬ v 87 ∨ v 80
  c2390 : v 44 ∨ v 45 ∨ v 78 ∨ v 47 ∨ v 80
  c2391 : v 44 ∨ v 45 ∨ v 78 ∨ v 47 ∨ ¬ v 88
  c2392 : v 44 ∨ v 45 ∨ v 78 ∨ v 47 ∨ v 48

structure Input19 (v : Nat → Prop) : Prop where
  c2393 : v 44 ∨ v 45 ∨ ¬ v 86 ∨ v 79 ∨ v 80
  c2402 : v 44 ∨ v 45 ∨ v 46 ∨ v 79 ∨ v 80
  c2403 : v 44 ∨ v 45 ∨ v 46 ∨ v 79 ∨ ¬ v 88
  c2404 : v 44 ∨ v 45 ∨ v 46 ∨ v 79 ∨ v 48
  c2407 : v 44 ∨ v 45 ∨ v 46 ∨ ¬ v 87 ∨ v 48
  c2408 : v 44 ∨ v 45 ∨ v 46 ∨ v 47 ∨ v 80
  c2409 : v 44 ∨ v 45 ∨ v 46 ∨ v 47 ∨ ¬ v 88
  c2411 : v 89 ∨ v 90 ∨ v 91 ∨ v 92
  c2466 : v 49 ∨ v 53 ∨ v 66 ∨ v 67 ∨ v 68
  c2467 : v 49 ∨ v 53 ∨ v 66 ∨ v 67 ∨ ¬ v 92
  c2468 : v 49 ∨ v 53 ∨ v 66 ∨ v 67 ∨ v 56
  c2469 : v 49 ∨ v 53 ∨ v 66 ∨ ¬ v 91 ∨ v 68
  c2471 : v 49 ∨ v 53 ∨ v 66 ∨ ¬ v 91 ∨ v 56
  c2472 : v 49 ∨ v 53 ∨ v 66 ∨ v 55 ∨ v 68
  c2473 : v 49 ∨ v 53 ∨ v 66 ∨ v 55 ∨ ¬ v 92
  c2474 : v 49 ∨ v 53 ∨ v 66 ∨ v 55 ∨ v 56
  c2475 : v 49 ∨ v 53 ∨ ¬ v 90 ∨ v 67 ∨ v 68
  c2476 : v 49 ∨ v 53 ∨ ¬ v 90 ∨ v 67 ∨ ¬ v 92
  c2477 : v 49 ∨ v 53 ∨ ¬ v 90 ∨ v 67 ∨ v 56
  c2481 : v 49 ∨ v 53 ∨ ¬ v 90 ∨ v 55 ∨ v 68
  c2484 : v 49 ∨ v 53 ∨ v 54 ∨ v 67 ∨ v 68
  c2486 : v 49 ∨ v 53 ∨ v 54 ∨ v 67 ∨ v 56
  c2487 : v 49 ∨ v 53 ∨ v 54 ∨ ¬ v 91 ∨ v 68
  c2489 : v 49 ∨ v 53 ∨ v 54 ∨ ¬ v 91 ∨ v 56
  c2490 : v 49 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 68
  c2491 : v 49 ∨ v 53 ∨ v 54 ∨ v 55 ∨ ¬ v 92
  c2492 : v 49 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 56
  c2493 : v 50 ∨ v 69 ∨ v 70 ∨ v 71 ∨ v 72
  c2511 : v 50 ∨ v 69 ∨ v 54 ∨ v 71 ∨ v 72
  c2512 : v 50 ∨ v 69 ∨ v 54 ∨ v 71 ∨ ¬ v 92
  c2513 : v 50 ∨ v 69 ∨ v 54 ∨ v 71 ∨ v 56
  c2514 : v 50 ∨ v 69 ∨ v 54 ∨ ¬ v 91 ∨ v 72
  c2516 : v 50 ∨ v 69 ∨ v 54 ∨ ¬ v 91 ∨ v 56
  c2517 : v 50 ∨ v 69 ∨ v 54 ∨ v 55 ∨ v 72
  c2519 : v 50 ∨ v 69 ∨ v 54 ∨ v 55 ∨ v 56
  c2520 : v 50 ∨ ¬ v 89 ∨ v 70 ∨ v 71 ∨ v 72
  c2538 : v 50 ∨ ¬ v 89 ∨ v 54 ∨ v 71 ∨ v 72
  c2540 : v 50 ∨ ¬ v 89 ∨ v 54 ∨ v 71 ∨ v 56
  c2544 : v 50 ∨ ¬ v 89 ∨ v 54 ∨ v 55 ∨ v 72
  c2547 : v 50 ∨ v 53 ∨ v 70 ∨ v 71 ∨ v 72
  c2553 : v 50 ∨ v 53 ∨ v 70 ∨ v 55 ∨ v 72
  c2555 : v 50 ∨ v 53 ∨ v 70 ∨ v 55 ∨ v 56
  c2562 : v 50 ∨ v 53 ∨ ¬ v 90 ∨ v 55 ∨ v 72
  c2564 : v 50 ∨ v 53 ∨ ¬ v 90 ∨ v 55 ∨ v 56
  c2565 : v 50 ∨ v 53 ∨ v 54 ∨ v 71 ∨ v 72
  c2567 : v 50 ∨ v 53 ∨ v 54 ∨ v 71 ∨ v 56
  c2568 : v 50 ∨ v 53 ∨ v 54 ∨ ¬ v 91 ∨ v 72
  c2570 : v 50 ∨ v 53 ∨ v 54 ∨ ¬ v 91 ∨ v 56
  c2571 : v 50 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 72
  c2573 : v 50 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 56
  c2574 : v 51 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 76
  c2577 : v 51 ∨ v 73 ∨ v 74 ∨ ¬ v 91 ∨ v 76
  c2580 : v 51 ∨ v 73 ∨ v 74 ∨ v 55 ∨ v 76
  c2581 : v 51 ∨ v 73 ∨ v 74 ∨ v 55 ∨ ¬ v 92
  c2582 : v 51 ∨ v 73 ∨ v 74 ∨ v 55 ∨ v 56
  c2583 : v 51 ∨ v 73 ∨ ¬ v 90 ∨ v 75 ∨ v 76
  c2585 : v 51 ∨ v 73 ∨ ¬ v 90 ∨ v 75 ∨ v 56
  c2589 : v 51 ∨ v 73 ∨ ¬ v 90 ∨ v 55 ∨ v 76
  c2590 : v 51 ∨ v 73 ∨ ¬ v 90 ∨ v 55 ∨ ¬ v 92
  c2591 : v 51 ∨ v 73 ∨ ¬ v 90 ∨ v 55 ∨ v 56
  c2592 : v 51 ∨ v 73 ∨ v 54 ∨ v 75 ∨ v 76
  c2593 : v 51 ∨ v 73 ∨ v 54 ∨ v 75 ∨ ¬ v 92
  c2594 : v 51 ∨ v 73 ∨ v 54 ∨ v 75 ∨ v 56
  c2595 : v 51 ∨ v 73 ∨ v 54 ∨ ¬ v 91 ∨ v 76
  c2597 : v 51 ∨ v 73 ∨ v 54 ∨ ¬ v 91 ∨ v 56
  c2598 : v 51 ∨ v 73 ∨ v 54 ∨ v 55 ∨ v 76
  c2599 : v 51 ∨ v 73 ∨ v 54 ∨ v 55 ∨ ¬ v 92
  c2600 : v 51 ∨ v 73 ∨ v 54 ∨ v 55 ∨ v 56
  c2619 : v 51 ∨ ¬ v 89 ∨ v 54 ∨ v 75 ∨ v 76
  c2621 : v 51 ∨ ¬ v 89 ∨ v 54 ∨ v 75 ∨ v 56
  c2625 : v 51 ∨ ¬ v 89 ∨ v 54 ∨ v 55 ∨ v 76
  c2627 : v 51 ∨ ¬ v 89 ∨ v 54 ∨ v 55 ∨ v 56
  c2628 : v 51 ∨ v 53 ∨ v 74 ∨ v 75 ∨ v 76
  c2629 : v 51 ∨ v 53 ∨ v 74 ∨ v 75 ∨ ¬ v 92
  c2630 : v 51 ∨ v 53 ∨ v 74 ∨ v 75 ∨ v 56
  c2631 : v 51 ∨ v 53 ∨ v 74 ∨ ¬ v 91 ∨ v 76
  c2632 : v 51 ∨ v 53 ∨ v 74 ∨ ¬ v 91 ∨ ¬ v 92
  c2633 : v 51 ∨ v 53 ∨ v 74 ∨ ¬ v 91 ∨ v 56
  c2634 : v 51 ∨ v 53 ∨ v 74 ∨ v 55 ∨ v 76
  c2635 : v 51 ∨ v 53 ∨ v 74 ∨ v 55 ∨ ¬ v 92

structure Input20 (v : Nat → Prop) : Prop where
  c2636 : v 51 ∨ v 53 ∨ v 74 ∨ v 55 ∨ v 56
  c2643 : v 51 ∨ v 53 ∨ ¬ v 90 ∨ v 55 ∨ v 76
  c2645 : v 51 ∨ v 53 ∨ ¬ v 90 ∨ v 55 ∨ v 56
  c2646 : v 51 ∨ v 53 ∨ v 54 ∨ v 75 ∨ v 76
  c2648 : v 51 ∨ v 53 ∨ v 54 ∨ v 75 ∨ v 56
  c2651 : v 51 ∨ v 53 ∨ v 54 ∨ ¬ v 91 ∨ v 56
  c2652 : v 51 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 76
  c2653 : v 51 ∨ v 53 ∨ v 54 ∨ v 55 ∨ ¬ v 92
  c2654 : v 51 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 56
  c2655 : v 52 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c2656 : v 52 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 92
  c2657 : v 52 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 56
  c2658 : v 52 ∨ v 77 ∨ v 78 ∨ ¬ v 91 ∨ v 80
  c2661 : v 52 ∨ v 77 ∨ v 78 ∨ v 55 ∨ v 80
  c2662 : v 52 ∨ v 77 ∨ v 78 ∨ v 55 ∨ ¬ v 92
  c2673 : v 52 ∨ v 77 ∨ v 54 ∨ v 79 ∨ v 80
  c2674 : v 52 ∨ v 77 ∨ v 54 ∨ v 79 ∨ ¬ v 92
  c2675 : v 52 ∨ v 77 ∨ v 54 ∨ v 79 ∨ v 56
  c2679 : v 52 ∨ v 77 ∨ v 54 ∨ v 55 ∨ v 80
  c2682 : v 52 ∨ ¬ v 89 ∨ v 78 ∨ v 79 ∨ v 80
  c2684 : v 52 ∨ ¬ v 89 ∨ v 78 ∨ v 79 ∨ v 56
  c2688 : v 52 ∨ ¬ v 89 ∨ v 78 ∨ v 55 ∨ v 80
  c2700 : v 52 ∨ ¬ v 89 ∨ v 54 ∨ v 79 ∨ v 80
  c2709 : v 52 ∨ v 53 ∨ v 78 ∨ v 79 ∨ v 80
  c2710 : v 52 ∨ v 53 ∨ v 78 ∨ v 79 ∨ ¬ v 92
  c2711 : v 52 ∨ v 53 ∨ v 78 ∨ v 79 ∨ v 56
  c2712 : v 52 ∨ v 53 ∨ v 78 ∨ ¬ v 91 ∨ v 80
  c2714 : v 52 ∨ v 53 ∨ v 78 ∨ ¬ v 91 ∨ v 56
  c2715 : v 52 ∨ v 53 ∨ v 78 ∨ v 55 ∨ v 80
  c2726 : v 52 ∨ v 53 ∨ ¬ v 90 ∨ v 55 ∨ v 56
  c2732 : v 52 ∨ v 53 ∨ v 54 ∨ ¬ v 91 ∨ v 56
  c2734 : v 52 ∨ v 53 ∨ v 54 ∨ v 55 ∨ ¬ v 92
  c2735 : v 52 ∨ v 53 ∨ v 54 ∨ v 55 ∨ v 56
  c2736 : v 93 ∨ v 94 ∨ v 95 ∨ v 96
  c2791 : v 57 ∨ v 61 ∨ v 66 ∨ v 67 ∨ v 68
  c2792 : v 57 ∨ v 61 ∨ v 66 ∨ v 67 ∨ ¬ v 96
  c2793 : v 57 ∨ v 61 ∨ v 66 ∨ v 67 ∨ v 64
  c2794 : v 57 ∨ v 61 ∨ v 66 ∨ ¬ v 95 ∨ v 68
  c2795 : v 57 ∨ v 61 ∨ v 66 ∨ ¬ v 95 ∨ ¬ v 96
  c2796 : v 57 ∨ v 61 ∨ v 66 ∨ ¬ v 95 ∨ v 64
  c2797 : v 57 ∨ v 61 ∨ v 66 ∨ v 63 ∨ v 68
  c2798 : v 57 ∨ v 61 ∨ v 66 ∨ v 63 ∨ ¬ v 96
  c2799 : v 57 ∨ v 61 ∨ v 66 ∨ v 63 ∨ v 64
  c2800 : v 57 ∨ v 61 ∨ ¬ v 94 ∨ v 67 ∨ v 68
  c2801 : v 57 ∨ v 61 ∨ ¬ v 94 ∨ v 67 ∨ ¬ v 96
  c2802 : v 57 ∨ v 61 ∨ ¬ v 94 ∨ v 67 ∨ v 64
  c2803 : v 57 ∨ v 61 ∨ ¬ v 94 ∨ ¬ v 95 ∨ v 68
  c2806 : v 57 ∨ v 61 ∨ ¬ v 94 ∨ v 63 ∨ v 68
  c2808 : v 57 ∨ v 61 ∨ ¬ v 94 ∨ v 63 ∨ v 64
  c2809 : v 57 ∨ v 61 ∨ v 62 ∨ v 67 ∨ v 68
  c2810 : v 57 ∨ v 61 ∨ v 62 ∨ v 67 ∨ ¬ v 96
  c2811 : v 57 ∨ v 61 ∨ v 62 ∨ v 67 ∨ v 64
  c2812 : v 57 ∨ v 61 ∨ v 62 ∨ ¬ v 95 ∨ v 68
  c2815 : v 57 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 68
  c2816 : v 57 ∨ v 61 ∨ v 62 ∨ v 63 ∨ ¬ v 96
  c2817 : v 57 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 64
  c2818 : v 58 ∨ v 69 ∨ v 70 ∨ v 71 ∨ v 72
  c2824 : v 58 ∨ v 69 ∨ v 70 ∨ v 63 ∨ v 72
  c2830 : v 58 ∨ v 69 ∨ ¬ v 94 ∨ ¬ v 95 ∨ v 72
  c2836 : v 58 ∨ v 69 ∨ v 62 ∨ v 71 ∨ v 72
  c2837 : v 58 ∨ v 69 ∨ v 62 ∨ v 71 ∨ ¬ v 96
  c2838 : v 58 ∨ v 69 ∨ v 62 ∨ v 71 ∨ v 64
  c2839 : v 58 ∨ v 69 ∨ v 62 ∨ ¬ v 95 ∨ v 72
  c2841 : v 58 ∨ v 69 ∨ v 62 ∨ ¬ v 95 ∨ v 64
  c2842 : v 58 ∨ v 69 ∨ v 62 ∨ v 63 ∨ v 72
  c2843 : v 58 ∨ v 69 ∨ v 62 ∨ v 63 ∨ ¬ v 96
  c2844 : v 58 ∨ v 69 ∨ v 62 ∨ v 63 ∨ v 64
  c2863 : v 58 ∨ ¬ v 93 ∨ v 62 ∨ v 71 ∨ v 72
  c2865 : v 58 ∨ ¬ v 93 ∨ v 62 ∨ v 71 ∨ v 64
  c2869 : v 58 ∨ ¬ v 93 ∨ v 62 ∨ v 63 ∨ v 72
  c2872 : v 58 ∨ v 61 ∨ v 70 ∨ v 71 ∨ v 72
  c2874 : v 58 ∨ v 61 ∨ v 70 ∨ v 71 ∨ v 64
  c2875 : v 58 ∨ v 61 ∨ v 70 ∨ ¬ v 95 ∨ v 72
  c2878 : v 58 ∨ v 61 ∨ v 70 ∨ v 63 ∨ v 72
  c2879 : v 58 ∨ v 61 ∨ v 70 ∨ v 63 ∨ ¬ v 96
  c2880 : v 58 ∨ v 61 ∨ v 70 ∨ v 63 ∨ v 64
  c2881 : v 58 ∨ v 61 ∨ ¬ v 94 ∨ v 71 ∨ v 72
  c2882 : v 58 ∨ v 61 ∨ ¬ v 94 ∨ v 71 ∨ ¬ v 96
  c2883 : v 58 ∨ v 61 ∨ ¬ v 94 ∨ v 71 ∨ v 64
  c2887 : v 58 ∨ v 61 ∨ ¬ v 94 ∨ v 63 ∨ v 72

structure Input21 (v : Nat → Prop) : Prop where
  c2889 : v 58 ∨ v 61 ∨ ¬ v 94 ∨ v 63 ∨ v 64
  c2890 : v 58 ∨ v 61 ∨ v 62 ∨ v 71 ∨ v 72
  c2891 : v 58 ∨ v 61 ∨ v 62 ∨ v 71 ∨ ¬ v 96
  c2892 : v 58 ∨ v 61 ∨ v 62 ∨ v 71 ∨ v 64
  c2893 : v 58 ∨ v 61 ∨ v 62 ∨ ¬ v 95 ∨ v 72
  c2894 : v 58 ∨ v 61 ∨ v 62 ∨ ¬ v 95 ∨ ¬ v 96
  c2895 : v 58 ∨ v 61 ∨ v 62 ∨ ¬ v 95 ∨ v 64
  c2896 : v 58 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 72
  c2897 : v 58 ∨ v 61 ∨ v 62 ∨ v 63 ∨ ¬ v 96
  c2898 : v 58 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 64
  c2899 : v 59 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 76
  c2901 : v 59 ∨ v 73 ∨ v 74 ∨ v 75 ∨ v 64
  c2902 : v 59 ∨ v 73 ∨ v 74 ∨ ¬ v 95 ∨ v 76
  c2905 : v 59 ∨ v 73 ∨ v 74 ∨ v 63 ∨ v 76
  c2906 : v 59 ∨ v 73 ∨ v 74 ∨ v 63 ∨ ¬ v 96
  c2907 : v 59 ∨ v 73 ∨ v 74 ∨ v 63 ∨ v 64
  c2908 : v 59 ∨ v 73 ∨ ¬ v 94 ∨ v 75 ∨ v 76
  c2910 : v 59 ∨ v 73 ∨ ¬ v 94 ∨ v 75 ∨ v 64
  c2914 : v 59 ∨ v 73 ∨ ¬ v 94 ∨ v 63 ∨ v 76
  c2916 : v 59 ∨ v 73 ∨ ¬ v 94 ∨ v 63 ∨ v 64
  c2917 : v 59 ∨ v 73 ∨ v 62 ∨ v 75 ∨ v 76
  c2918 : v 59 ∨ v 73 ∨ v 62 ∨ v 75 ∨ ¬ v 96
  c2919 : v 59 ∨ v 73 ∨ v 62 ∨ v 75 ∨ v 64
  c2920 : v 59 ∨ v 73 ∨ v 62 ∨ ¬ v 95 ∨ v 76
  c2922 : v 59 ∨ v 73 ∨ v 62 ∨ ¬ v 95 ∨ v 64
  c2923 : v 59 ∨ v 73 ∨ v 62 ∨ v 63 ∨ v 76
  c2924 : v 59 ∨ v 73 ∨ v 62 ∨ v 63 ∨ ¬ v 96
  c2925 : v 59 ∨ v 73 ∨ v 62 ∨ v 63 ∨ v 64
  c2932 : v 59 ∨ ¬ v 93 ∨ v 74 ∨ v 63 ∨ v 76
  c2934 : v 59 ∨ ¬ v 93 ∨ v 74 ∨ v 63 ∨ v 64
  c2944 : v 59 ∨ ¬ v 93 ∨ v 62 ∨ v 75 ∨ v 76
  c2953 : v 59 ∨ v 61 ∨ v 74 ∨ v 75 ∨ v 76
  c2954 : v 59 ∨ v 61 ∨ v 74 ∨ v 75 ∨ ¬ v 96
  c2955 : v 59 ∨ v 61 ∨ v 74 ∨ v 75 ∨ v 64
  c2956 : v 59 ∨ v 61 ∨ v 74 ∨ ¬ v 95 ∨ v 76
  c2958 : v 59 ∨ v 61 ∨ v 74 ∨ ¬ v 95 ∨ v 64
  c2959 : v 59 ∨ v 61 ∨ v 74 ∨ v 63 ∨ v 76
  c2960 : v 59 ∨ v 61 ∨ v 74 ∨ v 63 ∨ ¬ v 96
  c2961 : v 59 ∨ v 61 ∨ v 74 ∨ v 63 ∨ v 64
  c2962 : v 59 ∨ v 61 ∨ ¬ v 94 ∨ v 75 ∨ v 76
  c2968 : v 59 ∨ v 61 ∨ ¬ v 94 ∨ v 63 ∨ v 76
  c2971 : v 59 ∨ v 61 ∨ v 62 ∨ v 75 ∨ v 76
  c2972 : v 59 ∨ v 61 ∨ v 62 ∨ v 75 ∨ ¬ v 96
  c2973 : v 59 ∨ v 61 ∨ v 62 ∨ v 75 ∨ v 64
  c2974 : v 59 ∨ v 61 ∨ v 62 ∨ ¬ v 95 ∨ v 76
  c2976 : v 59 ∨ v 61 ∨ v 62 ∨ ¬ v 95 ∨ v 64
  c2977 : v 59 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 76
  c2978 : v 59 ∨ v 61 ∨ v 62 ∨ v 63 ∨ ¬ v 96
  c2979 : v 59 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 64
  c2980 : v 60 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c2981 : v 60 ∨ v 77 ∨ v 78 ∨ v 79 ∨ ¬ v 96
  c2982 : v 60 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 64
  c2983 : v 60 ∨ v 77 ∨ v 78 ∨ ¬ v 95 ∨ v 80
  c2985 : v 60 ∨ v 77 ∨ v 78 ∨ ¬ v 95 ∨ v 64
  c2986 : v 60 ∨ v 77 ∨ v 78 ∨ v 63 ∨ v 80
  c2987 : v 60 ∨ v 77 ∨ v 78 ∨ v 63 ∨ ¬ v 96
  c2988 : v 60 ∨ v 77 ∨ v 78 ∨ v 63 ∨ v 64
  c2989 : v 60 ∨ v 77 ∨ ¬ v 94 ∨ v 79 ∨ v 80
  c2991 : v 60 ∨ v 77 ∨ ¬ v 94 ∨ v 79 ∨ v 64
  c2995 : v 60 ∨ v 77 ∨ ¬ v 94 ∨ v 63 ∨ v 80
  c2997 : v 60 ∨ v 77 ∨ ¬ v 94 ∨ v 63 ∨ v 64
  c2998 : v 60 ∨ v 77 ∨ v 62 ∨ v 79 ∨ v 80
  c2999 : v 60 ∨ v 77 ∨ v 62 ∨ v 79 ∨ ¬ v 96
  c3000 : v 60 ∨ v 77 ∨ v 62 ∨ v 79 ∨ v 64
  c3001 : v 60 ∨ v 77 ∨ v 62 ∨ ¬ v 95 ∨ v 80
  c3003 : v 60 ∨ v 77 ∨ v 62 ∨ ¬ v 95 ∨ v 64
  c3004 : v 60 ∨ v 77 ∨ v 62 ∨ v 63 ∨ v 80
  c3005 : v 60 ∨ v 77 ∨ v 62 ∨ v 63 ∨ ¬ v 96
  c3034 : v 60 ∨ v 61 ∨ v 78 ∨ v 79 ∨ v 80
  c3035 : v 60 ∨ v 61 ∨ v 78 ∨ v 79 ∨ ¬ v 96
  c3036 : v 60 ∨ v 61 ∨ v 78 ∨ v 79 ∨ v 64
  c3037 : v 60 ∨ v 61 ∨ v 78 ∨ ¬ v 95 ∨ v 80
  c3040 : v 60 ∨ v 61 ∨ v 78 ∨ v 63 ∨ v 80
  c3042 : v 60 ∨ v 61 ∨ v 78 ∨ v 63 ∨ v 64
  c3043 : v 60 ∨ v 61 ∨ ¬ v 94 ∨ v 79 ∨ v 80
  c3045 : v 60 ∨ v 61 ∨ ¬ v 94 ∨ v 79 ∨ v 64
  c3049 : v 60 ∨ v 61 ∨ ¬ v 94 ∨ v 63 ∨ v 80
  c3052 : v 60 ∨ v 61 ∨ v 62 ∨ v 79 ∨ v 80
  c3053 : v 60 ∨ v 61 ∨ v 62 ∨ v 79 ∨ ¬ v 96
  c3058 : v 60 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 80

structure Input22 (v : Nat → Prop) : Prop where
  c3060 : v 60 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 64
  c3061 : ¬ v 97 ∨ v 65
  c3062 : ¬ v 97 ∨ ¬ v 69 ∨ v 3
  c3063 : ¬ v 97 ∨ ¬ v 73 ∨ v 17
  c3064 : ¬ v 97 ∨ ¬ v 77 ∨ v 25
  c3065 : ¬ v 97 ∨ ¬ v 81 ∨ v 33
  c3066 : ¬ v 97 ∨ ¬ v 85 ∨ v 41
  c3067 : ¬ v 97 ∨ ¬ v 89 ∨ v 49
  c3068 : ¬ v 97 ∨ ¬ v 93 ∨ v 57
  c3093 : v 97 ∨ v 98 ∨ v 99 ∨ v 100
  c3094 : ¬ v 101 ∨ v 69
  c3095 : ¬ v 101 ∨ ¬ v 65 ∨ v 2
  c3096 : ¬ v 101 ∨ ¬ v 73 ∨ v 18
  c3097 : ¬ v 101 ∨ ¬ v 77 ∨ v 26
  c3098 : ¬ v 101 ∨ ¬ v 81 ∨ v 34
  c3099 : ¬ v 101 ∨ ¬ v 85 ∨ v 42
  c3100 : ¬ v 101 ∨ ¬ v 89 ∨ v 50
  c3101 : ¬ v 101 ∨ ¬ v 93 ∨ v 58
  c3102 : ¬ v 102 ∨ v 70
  c3103 : ¬ v 102 ∨ ¬ v 66 ∨ v 2
  c3104 : ¬ v 102 ∨ ¬ v 74 ∨ v 18
  c3105 : ¬ v 102 ∨ ¬ v 78 ∨ v 26
  c3106 : ¬ v 102 ∨ ¬ v 82 ∨ v 34
  c3107 : ¬ v 102 ∨ ¬ v 86 ∨ v 42
  c3108 : ¬ v 102 ∨ ¬ v 90 ∨ v 50
  c3109 : ¬ v 102 ∨ ¬ v 94 ∨ v 58
  c3126 : v 101 ∨ v 102 ∨ v 103 ∨ v 104
  c3127 : ¬ v 105 ∨ v 73
  c3128 : ¬ v 105 ∨ ¬ v 65 ∨ v 5
  c3129 : ¬ v 105 ∨ ¬ v 69 ∨ v 6
  c3130 : ¬ v 105 ∨ ¬ v 77 ∨ v 27
  c3131 : ¬ v 105 ∨ ¬ v 81 ∨ v 35
  c3132 : ¬ v 105 ∨ ¬ v 85 ∨ v 43
  c3133 : ¬ v 105 ∨ ¬ v 89 ∨ v 51
  c3134 : ¬ v 105 ∨ ¬ v 93 ∨ v 59
  c3135 : ¬ v 106 ∨ v 74
  c3136 : ¬ v 106 ∨ ¬ v 66 ∨ v 5
  c3137 : ¬ v 106 ∨ ¬ v 70 ∨ v 6
  c3138 : ¬ v 106 ∨ ¬ v 78 ∨ v 27
  c3139 : ¬ v 106 ∨ ¬ v 82 ∨ v 35
  c3140 : ¬ v 106 ∨ ¬ v 86 ∨ v 43
  c3141 : ¬ v 106 ∨ ¬ v 90 ∨ v 51
  c3142 : ¬ v 106 ∨ ¬ v 94 ∨ v 59
  c3143 : ¬ v 107 ∨ v 75
  c3144 : ¬ v 107 ∨ ¬ v 67 ∨ v 5
  c3145 : ¬ v 107 ∨ ¬ v 71 ∨ v 6
  c3146 : ¬ v 107 ∨ ¬ v 79 ∨ v 27
  c3147 : ¬ v 107 ∨ ¬ v 83 ∨ v 35
  c3148 : ¬ v 107 ∨ ¬ v 87 ∨ v 43
  c3149 : ¬ v 107 ∨ ¬ v 91 ∨ v 51
  c3150 : ¬ v 107 ∨ ¬ v 95 ∨ v 59
  c3159 : v 105 ∨ v 106 ∨ v 107 ∨ v 108
  c3160 : ¬ v 109 ∨ v 77
  c3161 : ¬ v 109 ∨ ¬ v 65 ∨ v 7
  c3162 : ¬ v 109 ∨ ¬ v 69 ∨ v 8
  c3163 : ¬ v 109 ∨ ¬ v 73 ∨ v 20
  c3164 : ¬ v 109 ∨ ¬ v 81 ∨ v 36
  c3165 : ¬ v 109 ∨ ¬ v 85 ∨ v 44
  c3166 : ¬ v 109 ∨ ¬ v 89 ∨ v 52
  c3168 : ¬ v 110 ∨ v 78
  c3169 : ¬ v 110 ∨ ¬ v 66 ∨ v 7
  c3170 : ¬ v 110 ∨ ¬ v 70 ∨ v 8
  c3171 : ¬ v 110 ∨ ¬ v 74 ∨ v 20
  c3172 : ¬ v 110 ∨ ¬ v 82 ∨ v 36
  c3173 : ¬ v 110 ∨ ¬ v 86 ∨ v 44
  c3174 : ¬ v 110 ∨ ¬ v 90 ∨ v 52
  c3175 : ¬ v 110 ∨ ¬ v 94 ∨ v 60
  c3176 : ¬ v 111 ∨ v 79
  c3177 : ¬ v 111 ∨ ¬ v 67 ∨ v 7
  c3178 : ¬ v 111 ∨ ¬ v 71 ∨ v 8
  c3179 : ¬ v 111 ∨ ¬ v 75 ∨ v 20
  c3180 : ¬ v 111 ∨ ¬ v 83 ∨ v 36
  c3181 : ¬ v 111 ∨ ¬ v 87 ∨ v 44
  c3182 : ¬ v 111 ∨ ¬ v 91 ∨ v 52
  c3183 : ¬ v 111 ∨ ¬ v 95 ∨ v 60
  c3184 : ¬ v 112 ∨ v 80
  c3185 : ¬ v 112 ∨ ¬ v 68 ∨ v 7
  c3186 : ¬ v 112 ∨ ¬ v 72 ∨ v 8
  c3187 : ¬ v 112 ∨ ¬ v 76 ∨ v 20
  c3188 : ¬ v 112 ∨ ¬ v 84 ∨ v 36

structure Input23 (v : Nat → Prop) : Prop where
  c3189 : ¬ v 112 ∨ ¬ v 88 ∨ v 44
  c3190 : ¬ v 112 ∨ ¬ v 92 ∨ v 52
  c3191 : ¬ v 112 ∨ ¬ v 96 ∨ v 60
  c3192 : v 109 ∨ v 110 ∨ v 111 ∨ v 112
  c3193 : ¬ v 113 ∨ v 81
  c3194 : ¬ v 113 ∨ ¬ v 65 ∨ v 1
  c3201 : ¬ v 114 ∨ v 82
  c3202 : ¬ v 114 ∨ ¬ v 66 ∨ v 1
  c3203 : ¬ v 114 ∨ ¬ v 70 ∨ v 3
  c3204 : ¬ v 114 ∨ ¬ v 74 ∨ v 17
  c3205 : ¬ v 114 ∨ ¬ v 78 ∨ v 25
  c3206 : ¬ v 114 ∨ ¬ v 86 ∨ v 41
  c3207 : ¬ v 114 ∨ ¬ v 90 ∨ v 49
  c3208 : ¬ v 114 ∨ ¬ v 94 ∨ v 57
  c3209 : ¬ v 115 ∨ v 83
  c3210 : ¬ v 115 ∨ ¬ v 67 ∨ v 1
  c3211 : ¬ v 115 ∨ ¬ v 71 ∨ v 3
  c3212 : ¬ v 115 ∨ ¬ v 75 ∨ v 17
  c3213 : ¬ v 115 ∨ ¬ v 79 ∨ v 25
  c3214 : ¬ v 115 ∨ ¬ v 87 ∨ v 41
  c3215 : ¬ v 115 ∨ ¬ v 91 ∨ v 49
  c3216 : ¬ v 115 ∨ ¬ v 95 ∨ v 57
  c3217 : ¬ v 116 ∨ v 84
  c3218 : ¬ v 116 ∨ ¬ v 68 ∨ v 1
  c3219 : ¬ v 116 ∨ ¬ v 72 ∨ v 3
  c3220 : ¬ v 116 ∨ ¬ v 76 ∨ v 17
  c3221 : ¬ v 116 ∨ ¬ v 80 ∨ v 25
  c3222 : ¬ v 116 ∨ ¬ v 88 ∨ v 41
  c3223 : ¬ v 116 ∨ ¬ v 92 ∨ v 49
  c3224 : ¬ v 116 ∨ ¬ v 96 ∨ v 57
  c3225 : ¬ v 117 ∨ v 113 ∨ v 114 ∨ v 115 ∨ v 116
  c3226 : ¬ v 118 ∨ v 81
  c3227 : ¬ v 118 ∨ ¬ v 65 ∨ v 2
  c3228 : ¬ v 118 ∨ ¬ v 69 ∨ v 4
  c3229 : ¬ v 118 ∨ ¬ v 73 ∨ v 18
  c3230 : ¬ v 118 ∨ ¬ v 77 ∨ v 26
  c3231 : ¬ v 118 ∨ ¬ v 85 ∨ v 42
  c3233 : ¬ v 118 ∨ ¬ v 93 ∨ v 58
  c3234 : ¬ v 119 ∨ v 82
  c3236 : ¬ v 119 ∨ ¬ v 70 ∨ v 4
  c3237 : ¬ v 119 ∨ ¬ v 74 ∨ v 18
  c3238 : ¬ v 119 ∨ ¬ v 78 ∨ v 26
  c3239 : ¬ v 119 ∨ ¬ v 86 ∨ v 42
  c3241 : ¬ v 119 ∨ ¬ v 94 ∨ v 58
  c3242 : ¬ v 120 ∨ v 83
  c3243 : ¬ v 120 ∨ ¬ v 67 ∨ v 2
  c3244 : ¬ v 120 ∨ ¬ v 71 ∨ v 4
  c3245 : ¬ v 120 ∨ ¬ v 75 ∨ v 18
  c3246 : ¬ v 120 ∨ ¬ v 79 ∨ v 26
  c3247 : ¬ v 120 ∨ ¬ v 87 ∨ v 42
  c3248 : ¬ v 120 ∨ ¬ v 91 ∨ v 50
  c3249 : ¬ v 120 ∨ ¬ v 95 ∨ v 58
  c3250 : ¬ v 121 ∨ v 84
  c3252 : ¬ v 121 ∨ ¬ v 72 ∨ v 4
  c3253 : ¬ v 121 ∨ ¬ v 76 ∨ v 18
  c3254 : ¬ v 121 ∨ ¬ v 80 ∨ v 26
  c3255 : ¬ v 121 ∨ ¬ v 88 ∨ v 42
  c3256 : ¬ v 121 ∨ ¬ v 92 ∨ v 50
  c3257 : ¬ v 121 ∨ ¬ v 96 ∨ v 58
  c3258 : ¬ v 122 ∨ v 118 ∨ v 119 ∨ v 120 ∨ v 121
  c3259 : ¬ v 123 ∨ v 81
  c3260 : ¬ v 123 ∨ ¬ v 65 ∨ v 5
  c3261 : ¬ v 123 ∨ ¬ v 69 ∨ v 6
  c3262 : ¬ v 123 ∨ ¬ v 73 ∨ v 19
  c3263 : ¬ v 123 ∨ ¬ v 77 ∨ v 27
  c3264 : ¬ v 123 ∨ ¬ v 85 ∨ v 43
  c3265 : ¬ v 123 ∨ ¬ v 89 ∨ v 51
  c3266 : ¬ v 123 ∨ ¬ v 93 ∨ v 59
  c3267 : ¬ v 124 ∨ v 82
  c3268 : ¬ v 124 ∨ ¬ v 66 ∨ v 5
  c3269 : ¬ v 124 ∨ ¬ v 70 ∨ v 6
  c3270 : ¬ v 124 ∨ ¬ v 74 ∨ v 19
  c3271 : ¬ v 124 ∨ ¬ v 78 ∨ v 27
  c3272 : ¬ v 124 ∨ ¬ v 86 ∨ v 43
  c3273 : ¬ v 124 ∨ ¬ v 90 ∨ v 51
  c3274 : ¬ v 124 ∨ ¬ v 94 ∨ v 59
  c3275 : ¬ v 125 ∨ v 83
  c3276 : ¬ v 125 ∨ ¬ v 67 ∨ v 5
  c3277 : ¬ v 125 ∨ ¬ v 71 ∨ v 6
  c3278 : ¬ v 125 ∨ ¬ v 75 ∨ v 19

structure Input24 (v : Nat → Prop) : Prop where
  c3279 : ¬ v 125 ∨ ¬ v 79 ∨ v 27
  c3280 : ¬ v 125 ∨ ¬ v 87 ∨ v 43
  c3281 : ¬ v 125 ∨ ¬ v 91 ∨ v 51
  c3282 : ¬ v 125 ∨ ¬ v 95 ∨ v 59
  c3283 : ¬ v 126 ∨ v 84
  c3284 : ¬ v 126 ∨ ¬ v 68 ∨ v 5
  c3285 : ¬ v 126 ∨ ¬ v 72 ∨ v 6
  c3286 : ¬ v 126 ∨ ¬ v 76 ∨ v 19
  c3287 : ¬ v 126 ∨ ¬ v 80 ∨ v 27
  c3288 : ¬ v 126 ∨ ¬ v 88 ∨ v 43
  c3289 : ¬ v 126 ∨ ¬ v 92 ∨ v 51
  c3290 : ¬ v 126 ∨ ¬ v 96 ∨ v 59
  c3291 : ¬ v 127 ∨ v 123 ∨ v 124 ∨ v 125 ∨ v 126
  c3292 : ¬ v 128 ∨ v 81
  c3294 : ¬ v 128 ∨ ¬ v 69 ∨ v 8
  c3295 : ¬ v 128 ∨ ¬ v 73 ∨ v 20
  c3296 : ¬ v 128 ∨ ¬ v 77 ∨ v 28
  c3300 : ¬ v 129 ∨ v 82
  c3302 : ¬ v 129 ∨ ¬ v 70 ∨ v 8
  c3303 : ¬ v 129 ∨ ¬ v 74 ∨ v 20
  c3304 : ¬ v 129 ∨ ¬ v 78 ∨ v 28
  c3307 : ¬ v 129 ∨ ¬ v 94 ∨ v 60
  c3308 : ¬ v 130 ∨ v 83
  c3310 : ¬ v 130 ∨ ¬ v 71 ∨ v 8
  c3311 : ¬ v 130 ∨ ¬ v 75 ∨ v 20
  c3312 : ¬ v 130 ∨ ¬ v 79 ∨ v 28
  c3313 : ¬ v 130 ∨ ¬ v 87 ∨ v 44
  c3315 : ¬ v 130 ∨ ¬ v 95 ∨ v 60
  c3316 : ¬ v 131 ∨ v 84
  c3318 : ¬ v 131 ∨ ¬ v 72 ∨ v 8
  c3319 : ¬ v 131 ∨ ¬ v 76 ∨ v 20
  c3320 : ¬ v 131 ∨ ¬ v 80 ∨ v 28
  c3321 : ¬ v 131 ∨ ¬ v 88 ∨ v 44
  c3323 : ¬ v 131 ∨ ¬ v 96 ∨ v 60
  c3324 : ¬ v 132 ∨ v 128 ∨ v 129 ∨ v 130 ∨ v 131
  c3325 : ¬ v 133 ∨ v 82
  c3327 : ¬ v 133 ∨ ¬ v 70 ∨ v 10
  c3328 : ¬ v 133 ∨ ¬ v 74 ∨ v 21
  c3329 : ¬ v 133 ∨ ¬ v 78 ∨ v 29
  c3330 : ¬ v 133 ∨ ¬ v 86 ∨ v 45
  c3331 : ¬ v 133 ∨ ¬ v 90 ∨ v 53
  c3333 : ¬ v 134 ∨ v 83
  c3334 : ¬ v 134 ∨ ¬ v 67 ∨ v 9
  c3335 : ¬ v 134 ∨ ¬ v 71 ∨ v 10
  c3336 : ¬ v 134 ∨ ¬ v 75 ∨ v 21
  c3337 : ¬ v 134 ∨ ¬ v 79 ∨ v 29
  c3338 : ¬ v 134 ∨ ¬ v 87 ∨ v 45
  c3339 : ¬ v 134 ∨ ¬ v 91 ∨ v 53
  c3340 : ¬ v 134 ∨ ¬ v 95 ∨ v 61
  c3341 : ¬ v 135 ∨ v 84
  c3343 : ¬ v 135 ∨ ¬ v 72 ∨ v 10
  c3344 : ¬ v 135 ∨ ¬ v 76 ∨ v 21
  c3345 : ¬ v 135 ∨ ¬ v 80 ∨ v 29
  c3346 : ¬ v 135 ∨ ¬ v 88 ∨ v 45
  c3347 : ¬ v 135 ∨ ¬ v 92 ∨ v 53
  c3348 : ¬ v 135 ∨ ¬ v 96 ∨ v 61
  c3349 : ¬ v 136 ∨ v 133 ∨ v 134 ∨ v 135
  c3350 : ¬ v 137 ∨ v 81
  c3351 : ¬ v 137 ∨ ¬ v 65 ∨ v 11
  c3352 : ¬ v 137 ∨ ¬ v 69 ∨ v 12
  c3353 : ¬ v 137 ∨ ¬ v 73 ∨ v 22
  c3354 : ¬ v 137 ∨ ¬ v 77 ∨ v 30
  c3355 : ¬ v 137 ∨ ¬ v 85 ∨ v 46
  c3358 : ¬ v 138 ∨ v 83
  c3359 : ¬ v 138 ∨ ¬ v 67 ∨ v 11
  c3360 : ¬ v 138 ∨ ¬ v 71 ∨ v 12
  c3361 : ¬ v 138 ∨ ¬ v 75 ∨ v 22
  c3362 : ¬ v 138 ∨ ¬ v 79 ∨ v 30
  c3363 : ¬ v 138 ∨ ¬ v 87 ∨ v 46
  c3364 : ¬ v 138 ∨ ¬ v 91 ∨ v 54
  c3365 : ¬ v 138 ∨ ¬ v 95 ∨ v 62
  c3366 : ¬ v 139 ∨ v 84
  c3367 : ¬ v 139 ∨ ¬ v 68 ∨ v 11
  c3368 : ¬ v 139 ∨ ¬ v 72 ∨ v 12
  c3369 : ¬ v 139 ∨ ¬ v 76 ∨ v 22
  c3370 : ¬ v 139 ∨ ¬ v 80 ∨ v 30
  c3371 : ¬ v 139 ∨ ¬ v 88 ∨ v 46
  c3374 : ¬ v 140 ∨ v 137 ∨ v 138 ∨ v 139
  c3375 : ¬ v 141 ∨ v 81
  c3376 : ¬ v 141 ∨ ¬ v 65 ∨ v 13

structure Input25 (v : Nat → Prop) : Prop where
  c3377 : ¬ v 141 ∨ ¬ v 69 ∨ v 14
  c3378 : ¬ v 141 ∨ ¬ v 73 ∨ v 23
  c3379 : ¬ v 141 ∨ ¬ v 77 ∨ v 31
  c3383 : ¬ v 142 ∨ v 82
  c3384 : ¬ v 142 ∨ ¬ v 66 ∨ v 13
  c3385 : ¬ v 142 ∨ ¬ v 70 ∨ v 14
  c3386 : ¬ v 142 ∨ ¬ v 74 ∨ v 23
  c3387 : ¬ v 142 ∨ ¬ v 78 ∨ v 31
  c3388 : ¬ v 142 ∨ ¬ v 86 ∨ v 47
  c3390 : ¬ v 142 ∨ ¬ v 94 ∨ v 63
  c3391 : ¬ v 143 ∨ v 84
  c3393 : ¬ v 143 ∨ ¬ v 72 ∨ v 14
  c3394 : ¬ v 143 ∨ ¬ v 76 ∨ v 23
  c3395 : ¬ v 143 ∨ ¬ v 80 ∨ v 31
  c3396 : ¬ v 143 ∨ ¬ v 88 ∨ v 47
  c3398 : ¬ v 143 ∨ ¬ v 96 ∨ v 63
  c3399 : ¬ v 144 ∨ v 141 ∨ v 142 ∨ v 143
  c3400 : ¬ v 145 ∨ v 81
  c3401 : ¬ v 145 ∨ ¬ v 65 ∨ v 15
  c3402 : ¬ v 145 ∨ ¬ v 69 ∨ v 16
  c3403 : ¬ v 145 ∨ ¬ v 73 ∨ v 24
  c3404 : ¬ v 145 ∨ ¬ v 77 ∨ v 32
  c3408 : ¬ v 146 ∨ v 82
  c3410 : ¬ v 146 ∨ ¬ v 70 ∨ v 16
  c3411 : ¬ v 146 ∨ ¬ v 74 ∨ v 24
  c3412 : ¬ v 146 ∨ ¬ v 78 ∨ v 32
  c3416 : ¬ v 147 ∨ v 83
  c3418 : ¬ v 147 ∨ ¬ v 71 ∨ v 16
  c3419 : ¬ v 147 ∨ ¬ v 75 ∨ v 24
  c3420 : ¬ v 147 ∨ ¬ v 79 ∨ v 32
  c3421 : ¬ v 147 ∨ ¬ v 87 ∨ v 48
  c3424 : ¬ v 148 ∨ v 145 ∨ v 146 ∨ v 147
  c3425 : ¬ v 149 ∨ v 85
  c3426 : ¬ v 149 ∨ ¬ v 65 ∨ v 1
  c3433 : ¬ v 150 ∨ v 86
  c3434 : ¬ v 150 ∨ ¬ v 66 ∨ v 1
  c3436 : ¬ v 150 ∨ ¬ v 74 ∨ v 17
  c3437 : ¬ v 150 ∨ ¬ v 78 ∨ v 25
  c3438 : ¬ v 150 ∨ ¬ v 82 ∨ v 33
  c3439 : ¬ v 150 ∨ ¬ v 90 ∨ v 49
  c3440 : ¬ v 150 ∨ ¬ v 94 ∨ v 57
  c3441 : ¬ v 151 ∨ v 87
  c3442 : ¬ v 151 ∨ ¬ v 67 ∨ v 1
  c3444 : ¬ v 151 ∨ ¬ v 75 ∨ v 17
  c3445 : ¬ v 151 ∨ ¬ v 79 ∨ v 25
  c3446 : ¬ v 151 ∨ ¬ v 83 ∨ v 33
  c3447 : ¬ v 151 ∨ ¬ v 91 ∨ v 49
  c3448 : ¬ v 151 ∨ ¬ v 95 ∨ v 57
  c3449 : ¬ v 152 ∨ v 88
  c3450 : ¬ v 152 ∨ ¬ v 68 ∨ v 1
  c3452 : ¬ v 152 ∨ ¬ v 76 ∨ v 17
  c3453 : ¬ v 152 ∨ ¬ v 80 ∨ v 25
  c3454 : ¬ v 152 ∨ ¬ v 84 ∨ v 33
  c3455 : ¬ v 152 ∨ ¬ v 92 ∨ v 49
  c3456 : ¬ v 152 ∨ ¬ v 96 ∨ v 57
  c3457 : ¬ v 153 ∨ v 149 ∨ v 150 ∨ v 151 ∨ v 152
  c3458 : ¬ v 154 ∨ v 85
  c3459 : ¬ v 154 ∨ ¬ v 65 ∨ v 2
  c3460 : ¬ v 154 ∨ ¬ v 69 ∨ v 4
  c3461 : ¬ v 154 ∨ ¬ v 73 ∨ v 18
  c3462 : ¬ v 154 ∨ ¬ v 77 ∨ v 26
  c3463 : ¬ v 154 ∨ ¬ v 81 ∨ v 34
  c3464 : ¬ v 154 ∨ ¬ v 89 ∨ v 50
  c3465 : ¬ v 154 ∨ ¬ v 93 ∨ v 58
  c3466 : ¬ v 155 ∨ v 86
  c3468 : ¬ v 155 ∨ ¬ v 70 ∨ v 4
  c3469 : ¬ v 155 ∨ ¬ v 74 ∨ v 18
  c3470 : ¬ v 155 ∨ ¬ v 78 ∨ v 26
  c3471 : ¬ v 155 ∨ ¬ v 82 ∨ v 34
  c3473 : ¬ v 155 ∨ ¬ v 94 ∨ v 58
  c3474 : ¬ v 156 ∨ v 87
  c3475 : ¬ v 156 ∨ ¬ v 67 ∨ v 2
  c3476 : ¬ v 156 ∨ ¬ v 71 ∨ v 4
  c3477 : ¬ v 156 ∨ ¬ v 75 ∨ v 18
  c3478 : ¬ v 156 ∨ ¬ v 79 ∨ v 26
  c3479 : ¬ v 156 ∨ ¬ v 83 ∨ v 34
  c3480 : ¬ v 156 ∨ ¬ v 91 ∨ v 50
  c3481 : ¬ v 156 ∨ ¬ v 95 ∨ v 58
  c3482 : ¬ v 157 ∨ v 88
  c3483 : ¬ v 157 ∨ ¬ v 68 ∨ v 2

structure Input26 (v : Nat → Prop) : Prop where
  c3484 : ¬ v 157 ∨ ¬ v 72 ∨ v 4
  c3485 : ¬ v 157 ∨ ¬ v 76 ∨ v 18
  c3486 : ¬ v 157 ∨ ¬ v 80 ∨ v 26
  c3487 : ¬ v 157 ∨ ¬ v 84 ∨ v 34
  c3488 : ¬ v 157 ∨ ¬ v 92 ∨ v 50
  c3489 : ¬ v 157 ∨ ¬ v 96 ∨ v 58
  c3490 : ¬ v 158 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157
  c3491 : ¬ v 159 ∨ v 85
  c3492 : ¬ v 159 ∨ ¬ v 65 ∨ v 5
  c3493 : ¬ v 159 ∨ ¬ v 69 ∨ v 6
  c3494 : ¬ v 159 ∨ ¬ v 73 ∨ v 19
  c3495 : ¬ v 159 ∨ ¬ v 77 ∨ v 27
  c3496 : ¬ v 159 ∨ ¬ v 81 ∨ v 35
  c3497 : ¬ v 159 ∨ ¬ v 89 ∨ v 51
  c3498 : ¬ v 159 ∨ ¬ v 93 ∨ v 59
  c3499 : ¬ v 160 ∨ v 86
  c3500 : ¬ v 160 ∨ ¬ v 66 ∨ v 5
  c3501 : ¬ v 160 ∨ ¬ v 70 ∨ v 6
  c3502 : ¬ v 160 ∨ ¬ v 74 ∨ v 19
  c3503 : ¬ v 160 ∨ ¬ v 78 ∨ v 27
  c3504 : ¬ v 160 ∨ ¬ v 82 ∨ v 35
  c3505 : ¬ v 160 ∨ ¬ v 90 ∨ v 51
  c3506 : ¬ v 160 ∨ ¬ v 94 ∨ v 59
  c3507 : ¬ v 161 ∨ v 87
  c3508 : ¬ v 161 ∨ ¬ v 67 ∨ v 5
  c3509 : ¬ v 161 ∨ ¬ v 71 ∨ v 6
  c3510 : ¬ v 161 ∨ ¬ v 75 ∨ v 19
  c3511 : ¬ v 161 ∨ ¬ v 79 ∨ v 27
  c3512 : ¬ v 161 ∨ ¬ v 83 ∨ v 35
  c3513 : ¬ v 161 ∨ ¬ v 91 ∨ v 51
  c3514 : ¬ v 161 ∨ ¬ v 95 ∨ v 59
  c3515 : ¬ v 162 ∨ v 88
  c3516 : ¬ v 162 ∨ ¬ v 68 ∨ v 5
  c3517 : ¬ v 162 ∨ ¬ v 72 ∨ v 6
  c3518 : ¬ v 162 ∨ ¬ v 76 ∨ v 19
  c3519 : ¬ v 162 ∨ ¬ v 80 ∨ v 27
  c3520 : ¬ v 162 ∨ ¬ v 84 ∨ v 35
  c3521 : ¬ v 162 ∨ ¬ v 92 ∨ v 51
  c3522 : ¬ v 162 ∨ ¬ v 96 ∨ v 59
  c3523 : ¬ v 163 ∨ v 159 ∨ v 160 ∨ v 161 ∨ v 162
  c3524 : ¬ v 164 ∨ v 85
  c3525 : ¬ v 164 ∨ ¬ v 65 ∨ v 7
  c3526 : ¬ v 164 ∨ ¬ v 69 ∨ v 8
  c3527 : ¬ v 164 ∨ ¬ v 73 ∨ v 20
  c3528 : ¬ v 164 ∨ ¬ v 77 ∨ v 28
  c3532 : ¬ v 165 ∨ v 86
  c3533 : ¬ v 165 ∨ ¬ v 66 ∨ v 7
  c3534 : ¬ v 165 ∨ ¬ v 70 ∨ v 8
  c3535 : ¬ v 165 ∨ ¬ v 74 ∨ v 20
  c3536 : ¬ v 165 ∨ ¬ v 78 ∨ v 28
  c3537 : ¬ v 165 ∨ ¬ v 82 ∨ v 36
  c3539 : ¬ v 165 ∨ ¬ v 94 ∨ v 60
  c3540 : ¬ v 166 ∨ v 87
  c3541 : ¬ v 166 ∨ ¬ v 67 ∨ v 7
  c3542 : ¬ v 166 ∨ ¬ v 71 ∨ v 8
  c3543 : ¬ v 166 ∨ ¬ v 75 ∨ v 20
  c3544 : ¬ v 166 ∨ ¬ v 79 ∨ v 28
  c3545 : ¬ v 166 ∨ ¬ v 83 ∨ v 36
  c3546 : ¬ v 166 ∨ ¬ v 91 ∨ v 52
  c3547 : ¬ v 166 ∨ ¬ v 95 ∨ v 60
  c3548 : ¬ v 167 ∨ v 88
  c3549 : ¬ v 167 ∨ ¬ v 68 ∨ v 7
  c3550 : ¬ v 167 ∨ ¬ v 72 ∨ v 8
  c3551 : ¬ v 167 ∨ ¬ v 76 ∨ v 20
  c3552 : ¬ v 167 ∨ ¬ v 80 ∨ v 28
  c3553 : ¬ v 167 ∨ ¬ v 84 ∨ v 36
  c3554 : ¬ v 167 ∨ ¬ v 92 ∨ v 52
  c3555 : ¬ v 167 ∨ ¬ v 96 ∨ v 60
  c3556 : ¬ v 168 ∨ v 164 ∨ v 165 ∨ v 166 ∨ v 167
  c3557 : ¬ v 169 ∨ v 86
  c3558 : ¬ v 169 ∨ ¬ v 66 ∨ v 9
  c3559 : ¬ v 169 ∨ ¬ v 70 ∨ v 10
  c3560 : ¬ v 169 ∨ ¬ v 74 ∨ v 21
  c3561 : ¬ v 169 ∨ ¬ v 78 ∨ v 29
  c3562 : ¬ v 169 ∨ ¬ v 82 ∨ v 37
  c3563 : ¬ v 169 ∨ ¬ v 90 ∨ v 53
  c3564 : ¬ v 169 ∨ ¬ v 94 ∨ v 61
  c3565 : ¬ v 170 ∨ v 87
  c3566 : ¬ v 170 ∨ ¬ v 67 ∨ v 9
  c3567 : ¬ v 170 ∨ ¬ v 71 ∨ v 10

structure Input27 (v : Nat → Prop) : Prop where
  c3568 : ¬ v 170 ∨ ¬ v 75 ∨ v 21
  c3569 : ¬ v 170 ∨ ¬ v 79 ∨ v 29
  c3570 : ¬ v 170 ∨ ¬ v 83 ∨ v 37
  c3571 : ¬ v 170 ∨ ¬ v 91 ∨ v 53
  c3572 : ¬ v 170 ∨ ¬ v 95 ∨ v 61
  c3573 : ¬ v 171 ∨ v 88
  c3574 : ¬ v 171 ∨ ¬ v 68 ∨ v 9
  c3575 : ¬ v 171 ∨ ¬ v 72 ∨ v 10
  c3576 : ¬ v 171 ∨ ¬ v 76 ∨ v 21
  c3577 : ¬ v 171 ∨ ¬ v 80 ∨ v 29
  c3578 : ¬ v 171 ∨ ¬ v 84 ∨ v 37
  c3579 : ¬ v 171 ∨ ¬ v 92 ∨ v 53
  c3580 : ¬ v 171 ∨ ¬ v 96 ∨ v 61
  c3581 : ¬ v 172 ∨ v 169 ∨ v 170 ∨ v 171
  c3582 : ¬ v 173 ∨ v 85
  c3583 : ¬ v 173 ∨ ¬ v 65 ∨ v 11
  c3584 : ¬ v 173 ∨ ¬ v 69 ∨ v 12
  c3585 : ¬ v 173 ∨ ¬ v 73 ∨ v 22
  c3586 : ¬ v 173 ∨ ¬ v 77 ∨ v 30
  c3587 : ¬ v 173 ∨ ¬ v 81 ∨ v 38
  c3589 : ¬ v 173 ∨ ¬ v 93 ∨ v 62
  c3590 : ¬ v 174 ∨ v 87
  c3591 : ¬ v 174 ∨ ¬ v 67 ∨ v 11
  c3592 : ¬ v 174 ∨ ¬ v 71 ∨ v 12
  c3593 : ¬ v 174 ∨ ¬ v 75 ∨ v 22
  c3594 : ¬ v 174 ∨ ¬ v 79 ∨ v 30
  c3595 : ¬ v 174 ∨ ¬ v 83 ∨ v 38
  c3596 : ¬ v 174 ∨ ¬ v 91 ∨ v 54
  c3597 : ¬ v 174 ∨ ¬ v 95 ∨ v 62
  c3598 : ¬ v 175 ∨ v 88
  c3599 : ¬ v 175 ∨ ¬ v 68 ∨ v 11
  c3600 : ¬ v 175 ∨ ¬ v 72 ∨ v 12
  c3601 : ¬ v 175 ∨ ¬ v 76 ∨ v 22
  c3602 : ¬ v 175 ∨ ¬ v 80 ∨ v 30
  c3603 : ¬ v 175 ∨ ¬ v 84 ∨ v 38
  c3604 : ¬ v 175 ∨ ¬ v 92 ∨ v 54
  c3605 : ¬ v 175 ∨ ¬ v 96 ∨ v 62
  c3606 : ¬ v 176 ∨ v 173 ∨ v 174 ∨ v 175
  c3607 : ¬ v 177 ∨ v 85
  c3608 : ¬ v 177 ∨ ¬ v 65 ∨ v 13
  c3609 : ¬ v 177 ∨ ¬ v 69 ∨ v 14
  c3610 : ¬ v 177 ∨ ¬ v 73 ∨ v 23
  c3611 : ¬ v 177 ∨ ¬ v 77 ∨ v 31
  c3612 : ¬ v 177 ∨ ¬ v 81 ∨ v 39
  c3615 : ¬ v 178 ∨ v 86
  c3616 : ¬ v 178 ∨ ¬ v 66 ∨ v 13
  c3617 : ¬ v 178 ∨ ¬ v 70 ∨ v 14
  c3618 : ¬ v 178 ∨ ¬ v 74 ∨ v 23
  c3619 : ¬ v 178 ∨ ¬ v 78 ∨ v 31
  c3621 : ¬ v 178 ∨ ¬ v 90 ∨ v 55
  c3622 : ¬ v 178 ∨ ¬ v 94 ∨ v 63
  c3623 : ¬ v 179 ∨ v 88
  c3624 : ¬ v 179 ∨ ¬ v 68 ∨ v 13
  c3625 : ¬ v 179 ∨ ¬ v 72 ∨ v 14
  c3626 : ¬ v 179 ∨ ¬ v 76 ∨ v 23
  c3627 : ¬ v 179 ∨ ¬ v 80 ∨ v 31
  c3628 : ¬ v 179 ∨ ¬ v 84 ∨ v 39
  c3629 : ¬ v 179 ∨ ¬ v 92 ∨ v 55
  c3630 : ¬ v 179 ∨ ¬ v 96 ∨ v 63
  c3631 : ¬ v 180 ∨ v 177 ∨ v 178 ∨ v 179
  c3632 : ¬ v 181 ∨ v 85
  c3633 : ¬ v 181 ∨ ¬ v 65 ∨ v 15
  c3634 : ¬ v 181 ∨ ¬ v 69 ∨ v 16
  c3635 : ¬ v 181 ∨ ¬ v 73 ∨ v 24
  c3636 : ¬ v 181 ∨ ¬ v 77 ∨ v 32
  c3640 : ¬ v 182 ∨ v 86
  c3641 : ¬ v 182 ∨ ¬ v 66 ∨ v 15
  c3642 : ¬ v 182 ∨ ¬ v 70 ∨ v 16
  c3643 : ¬ v 182 ∨ ¬ v 74 ∨ v 24
  c3644 : ¬ v 182 ∨ ¬ v 78 ∨ v 32
  c3646 : ¬ v 182 ∨ ¬ v 90 ∨ v 56
  c3647 : ¬ v 182 ∨ ¬ v 94 ∨ v 64
  c3648 : ¬ v 183 ∨ v 87
  c3649 : ¬ v 183 ∨ ¬ v 67 ∨ v 15
  c3650 : ¬ v 183 ∨ ¬ v 71 ∨ v 16
  c3651 : ¬ v 183 ∨ ¬ v 75 ∨ v 24
  c3652 : ¬ v 183 ∨ ¬ v 79 ∨ v 32
  c3653 : ¬ v 183 ∨ ¬ v 83 ∨ v 40
  c3654 : ¬ v 183 ∨ ¬ v 91 ∨ v 56
  c3655 : ¬ v 183 ∨ ¬ v 95 ∨ v 64

structure Input28 (v : Nat → Prop) : Prop where
  c3656 : ¬ v 184 ∨ v 181 ∨ v 182 ∨ v 183
  c3657 : ¬ v 185 ∨ v 89
  c3658 : ¬ v 185 ∨ ¬ v 65 ∨ v 1
  c3665 : ¬ v 186 ∨ v 90
  c3666 : ¬ v 186 ∨ ¬ v 66 ∨ v 1
  c3667 : ¬ v 186 ∨ ¬ v 70 ∨ v 3
  c3668 : ¬ v 186 ∨ ¬ v 74 ∨ v 17
  c3669 : ¬ v 186 ∨ ¬ v 78 ∨ v 25
  c3670 : ¬ v 186 ∨ ¬ v 82 ∨ v 33
  c3671 : ¬ v 186 ∨ ¬ v 86 ∨ v 41
  c3672 : ¬ v 186 ∨ ¬ v 94 ∨ v 57
  c3673 : ¬ v 187 ∨ v 91
  c3674 : ¬ v 187 ∨ ¬ v 67 ∨ v 1
  c3675 : ¬ v 187 ∨ ¬ v 71 ∨ v 3
  c3676 : ¬ v 187 ∨ ¬ v 75 ∨ v 17
  c3677 : ¬ v 187 ∨ ¬ v 79 ∨ v 25
  c3678 : ¬ v 187 ∨ ¬ v 83 ∨ v 33
  c3679 : ¬ v 187 ∨ ¬ v 87 ∨ v 41
  c3680 : ¬ v 187 ∨ ¬ v 95 ∨ v 57
  c3681 : ¬ v 188 ∨ v 92
  c3682 : ¬ v 188 ∨ ¬ v 68 ∨ v 1
  c3683 : ¬ v 188 ∨ ¬ v 72 ∨ v 3
  c3684 : ¬ v 188 ∨ ¬ v 76 ∨ v 17
  c3685 : ¬ v 188 ∨ ¬ v 80 ∨ v 25
  c3686 : ¬ v 188 ∨ ¬ v 84 ∨ v 33
  c3687 : ¬ v 188 ∨ ¬ v 88 ∨ v 41
  c3688 : ¬ v 188 ∨ ¬ v 96 ∨ v 57
  c3689 : ¬ v 189 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188
  c3690 : ¬ v 190 ∨ v 89
  c3691 : ¬ v 190 ∨ ¬ v 65 ∨ v 2
  c3692 : ¬ v 190 ∨ ¬ v 69 ∨ v 4
  c3693 : ¬ v 190 ∨ ¬ v 73 ∨ v 18
  c3694 : ¬ v 190 ∨ ¬ v 77 ∨ v 26
  c3695 : ¬ v 190 ∨ ¬ v 81 ∨ v 34
  c3696 : ¬ v 190 ∨ ¬ v 85 ∨ v 42
  c3698 : ¬ v 191 ∨ v 90
  c3700 : ¬ v 191 ∨ ¬ v 70 ∨ v 4
  c3701 : ¬ v 191 ∨ ¬ v 74 ∨ v 18
  c3702 : ¬ v 191 ∨ ¬ v 78 ∨ v 26
  c3703 : ¬ v 191 ∨ ¬ v 82 ∨ v 34
  c3704 : ¬ v 191 ∨ ¬ v 86 ∨ v 42
  c3705 : ¬ v 191 ∨ ¬ v 94 ∨ v 58
  c3706 : ¬ v 192 ∨ v 91
  c3707 : ¬ v 192 ∨ ¬ v 67 ∨ v 2
  c3708 : ¬ v 192 ∨ ¬ v 71 ∨ v 4
  c3709 : ¬ v 192 ∨ ¬ v 75 ∨ v 18
  c3710 : ¬ v 192 ∨ ¬ v 79 ∨ v 26
  c3711 : ¬ v 192 ∨ ¬ v 83 ∨ v 34
  c3712 : ¬ v 192 ∨ ¬ v 87 ∨ v 42
  c3714 : ¬ v 193 ∨ v 92
  c3715 : ¬ v 193 ∨ ¬ v 68 ∨ v 2
  c3716 : ¬ v 193 ∨ ¬ v 72 ∨ v 4
  c3717 : ¬ v 193 ∨ ¬ v 76 ∨ v 18
  c3718 : ¬ v 193 ∨ ¬ v 80 ∨ v 26
  c3719 : ¬ v 193 ∨ ¬ v 84 ∨ v 34
  c3720 : ¬ v 193 ∨ ¬ v 88 ∨ v 42
  c3722 : ¬ v 194 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193
  c3723 : ¬ v 195 ∨ v 89
  c3724 : ¬ v 195 ∨ ¬ v 65 ∨ v 5
  c3725 : ¬ v 195 ∨ ¬ v 69 ∨ v 6
  c3726 : ¬ v 195 ∨ ¬ v 73 ∨ v 19
  c3727 : ¬ v 195 ∨ ¬ v 77 ∨ v 27
  c3728 : ¬ v 195 ∨ ¬ v 81 ∨ v 35
  c3729 : ¬ v 195 ∨ ¬ v 85 ∨ v 43
  c3730 : ¬ v 195 ∨ ¬ v 93 ∨ v 59
  c3731 : ¬ v 196 ∨ v 90
  c3732 : ¬ v 196 ∨ ¬ v 66 ∨ v 5
  c3733 : ¬ v 196 ∨ ¬ v 70 ∨ v 6
  c3734 : ¬ v 196 ∨ ¬ v 74 ∨ v 19
  c3735 : ¬ v 196 ∨ ¬ v 78 ∨ v 27
  c3736 : ¬ v 196 ∨ ¬ v 82 ∨ v 35
  c3737 : ¬ v 196 ∨ ¬ v 86 ∨ v 43
  c3738 : ¬ v 196 ∨ ¬ v 94 ∨ v 59
  c3739 : ¬ v 197 ∨ v 91
  c3740 : ¬ v 197 ∨ ¬ v 67 ∨ v 5
  c3741 : ¬ v 197 ∨ ¬ v 71 ∨ v 6
  c3742 : ¬ v 197 ∨ ¬ v 75 ∨ v 19
  c3743 : ¬ v 197 ∨ ¬ v 79 ∨ v 27
  c3744 : ¬ v 197 ∨ ¬ v 83 ∨ v 35
  c3745 : ¬ v 197 ∨ ¬ v 87 ∨ v 43

structure Input29 (v : Nat → Prop) : Prop where
  c3746 : ¬ v 197 ∨ ¬ v 95 ∨ v 59
  c3747 : ¬ v 198 ∨ v 92
  c3748 : ¬ v 198 ∨ ¬ v 68 ∨ v 5
  c3749 : ¬ v 198 ∨ ¬ v 72 ∨ v 6
  c3750 : ¬ v 198 ∨ ¬ v 76 ∨ v 19
  c3751 : ¬ v 198 ∨ ¬ v 80 ∨ v 27
  c3752 : ¬ v 198 ∨ ¬ v 84 ∨ v 35
  c3753 : ¬ v 198 ∨ ¬ v 88 ∨ v 43
  c3754 : ¬ v 198 ∨ ¬ v 96 ∨ v 59
  c3755 : ¬ v 199 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198
  c3756 : ¬ v 200 ∨ v 89
  c3757 : ¬ v 200 ∨ ¬ v 65 ∨ v 7
  c3758 : ¬ v 200 ∨ ¬ v 69 ∨ v 8
  c3759 : ¬ v 200 ∨ ¬ v 73 ∨ v 20
  c3760 : ¬ v 200 ∨ ¬ v 77 ∨ v 28
  c3764 : ¬ v 201 ∨ v 90
  c3765 : ¬ v 201 ∨ ¬ v 66 ∨ v 7
  c3766 : ¬ v 201 ∨ ¬ v 70 ∨ v 8
  c3767 : ¬ v 201 ∨ ¬ v 74 ∨ v 20
  c3768 : ¬ v 201 ∨ ¬ v 78 ∨ v 28
  c3769 : ¬ v 201 ∨ ¬ v 82 ∨ v 36
  c3770 : ¬ v 201 ∨ ¬ v 86 ∨ v 44
  c3771 : ¬ v 201 ∨ ¬ v 94 ∨ v 60
  c3772 : ¬ v 202 ∨ v 91
  c3773 : ¬ v 202 ∨ ¬ v 67 ∨ v 7
  c3774 : ¬ v 202 ∨ ¬ v 71 ∨ v 8
  c3775 : ¬ v 202 ∨ ¬ v 75 ∨ v 20
  c3776 : ¬ v 202 ∨ ¬ v 79 ∨ v 28
  c3777 : ¬ v 202 ∨ ¬ v 83 ∨ v 36
  c3778 : ¬ v 202 ∨ ¬ v 87 ∨ v 44
  c3779 : ¬ v 202 ∨ ¬ v 95 ∨ v 60
  c3780 : ¬ v 203 ∨ v 92
  c3781 : ¬ v 203 ∨ ¬ v 68 ∨ v 7
  c3782 : ¬ v 203 ∨ ¬ v 72 ∨ v 8
  c3783 : ¬ v 203 ∨ ¬ v 76 ∨ v 20
  c3784 : ¬ v 203 ∨ ¬ v 80 ∨ v 28
  c3785 : ¬ v 203 ∨ ¬ v 84 ∨ v 36
  c3786 : ¬ v 203 ∨ ¬ v 88 ∨ v 44
  c3787 : ¬ v 203 ∨ ¬ v 96 ∨ v 60
  c3788 : ¬ v 204 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203
  c3789 : ¬ v 205 ∨ v 90
  c3790 : ¬ v 205 ∨ ¬ v 66 ∨ v 9
  c3791 : ¬ v 205 ∨ ¬ v 70 ∨ v 10
  c3792 : ¬ v 205 ∨ ¬ v 74 ∨ v 21
  c3793 : ¬ v 205 ∨ ¬ v 78 ∨ v 29
  c3794 : ¬ v 205 ∨ ¬ v 82 ∨ v 37
  c3795 : ¬ v 205 ∨ ¬ v 86 ∨ v 45
  c3796 : ¬ v 205 ∨ ¬ v 94 ∨ v 61
  c3797 : ¬ v 206 ∨ v 91
  c3798 : ¬ v 206 ∨ ¬ v 67 ∨ v 9
  c3799 : ¬ v 206 ∨ ¬ v 71 ∨ v 10
  c3800 : ¬ v 206 ∨ ¬ v 75 ∨ v 21
  c3801 : ¬ v 206 ∨ ¬ v 79 ∨ v 29
  c3802 : ¬ v 206 ∨ ¬ v 83 ∨ v 37
  c3803 : ¬ v 206 ∨ ¬ v 87 ∨ v 45
  c3804 : ¬ v 206 ∨ ¬ v 95 ∨ v 61
  c3805 : ¬ v 207 ∨ v 92
  c3806 : ¬ v 207 ∨ ¬ v 68 ∨ v 9
  c3807 : ¬ v 207 ∨ ¬ v 72 ∨ v 10
  c3808 : ¬ v 207 ∨ ¬ v 76 ∨ v 21
  c3809 : ¬ v 207 ∨ ¬ v 80 ∨ v 29
  c3810 : ¬ v 207 ∨ ¬ v 84 ∨ v 37
  c3811 : ¬ v 207 ∨ ¬ v 88 ∨ v 45
  c3812 : ¬ v 207 ∨ ¬ v 96 ∨ v 61
  c3813 : ¬ v 208 ∨ v 205 ∨ v 206 ∨ v 207
  c3814 : ¬ v 209 ∨ v 89
  c3815 : ¬ v 209 ∨ ¬ v 65 ∨ v 11
  c3816 : ¬ v 209 ∨ ¬ v 69 ∨ v 12
  c3817 : ¬ v 209 ∨ ¬ v 73 ∨ v 22
  c3818 : ¬ v 209 ∨ ¬ v 77 ∨ v 30
  c3819 : ¬ v 209 ∨ ¬ v 81 ∨ v 38
  c3820 : ¬ v 209 ∨ ¬ v 85 ∨ v 46
  c3822 : ¬ v 210 ∨ v 91
  c3823 : ¬ v 210 ∨ ¬ v 67 ∨ v 11
  c3824 : ¬ v 210 ∨ ¬ v 71 ∨ v 12
  c3825 : ¬ v 210 ∨ ¬ v 75 ∨ v 22
  c3826 : ¬ v 210 ∨ ¬ v 79 ∨ v 30
  c3827 : ¬ v 210 ∨ ¬ v 83 ∨ v 38
  c3828 : ¬ v 210 ∨ ¬ v 87 ∨ v 46
  c3829 : ¬ v 210 ∨ ¬ v 95 ∨ v 62

structure Input30 (v : Nat → Prop) : Prop where
  c3830 : ¬ v 211 ∨ v 92
  c3831 : ¬ v 211 ∨ ¬ v 68 ∨ v 11
  c3832 : ¬ v 211 ∨ ¬ v 72 ∨ v 12
  c3833 : ¬ v 211 ∨ ¬ v 76 ∨ v 22
  c3834 : ¬ v 211 ∨ ¬ v 80 ∨ v 30
  c3835 : ¬ v 211 ∨ ¬ v 84 ∨ v 38
  c3836 : ¬ v 211 ∨ ¬ v 88 ∨ v 46
  c3837 : ¬ v 211 ∨ ¬ v 96 ∨ v 62
  c3838 : ¬ v 212 ∨ v 209 ∨ v 210 ∨ v 211
  c3839 : ¬ v 213 ∨ v 89
  c3840 : ¬ v 213 ∨ ¬ v 65 ∨ v 13
  c3841 : ¬ v 213 ∨ ¬ v 69 ∨ v 14
  c3842 : ¬ v 213 ∨ ¬ v 73 ∨ v 23
  c3843 : ¬ v 213 ∨ ¬ v 77 ∨ v 31
  c3844 : ¬ v 213 ∨ ¬ v 81 ∨ v 39
  c3845 : ¬ v 213 ∨ ¬ v 85 ∨ v 47
  c3846 : ¬ v 213 ∨ ¬ v 93 ∨ v 63
  c3847 : ¬ v 214 ∨ v 90
  c3848 : ¬ v 214 ∨ ¬ v 66 ∨ v 13
  c3849 : ¬ v 214 ∨ ¬ v 70 ∨ v 14
  c3850 : ¬ v 214 ∨ ¬ v 74 ∨ v 23
  c3851 : ¬ v 214 ∨ ¬ v 78 ∨ v 31
  c3852 : ¬ v 214 ∨ ¬ v 82 ∨ v 39
  c3853 : ¬ v 214 ∨ ¬ v 86 ∨ v 47
  c3854 : ¬ v 214 ∨ ¬ v 94 ∨ v 63
  c3855 : ¬ v 215 ∨ v 92
  c3856 : ¬ v 215 ∨ ¬ v 68 ∨ v 13
  c3857 : ¬ v 215 ∨ ¬ v 72 ∨ v 14
  c3858 : ¬ v 215 ∨ ¬ v 76 ∨ v 23
  c3859 : ¬ v 215 ∨ ¬ v 80 ∨ v 31
  c3860 : ¬ v 215 ∨ ¬ v 84 ∨ v 39
  c3861 : ¬ v 215 ∨ ¬ v 88 ∨ v 47
  c3862 : ¬ v 215 ∨ ¬ v 96 ∨ v 63
  c3863 : ¬ v 216 ∨ v 213 ∨ v 214 ∨ v 215
  c3864 : ¬ v 217 ∨ v 89
  c3865 : ¬ v 217 ∨ ¬ v 65 ∨ v 15
  c3866 : ¬ v 217 ∨ ¬ v 69 ∨ v 16
  c3867 : ¬ v 217 ∨ ¬ v 73 ∨ v 24
  c3868 : ¬ v 217 ∨ ¬ v 77 ∨ v 32
  c3870 : ¬ v 217 ∨ ¬ v 85 ∨ v 48
  c3872 : ¬ v 218 ∨ v 90
  c3873 : ¬ v 218 ∨ ¬ v 66 ∨ v 15
  c3874 : ¬ v 218 ∨ ¬ v 70 ∨ v 16
  c3875 : ¬ v 218 ∨ ¬ v 74 ∨ v 24
  c3876 : ¬ v 218 ∨ ¬ v 78 ∨ v 32
  c3877 : ¬ v 218 ∨ ¬ v 82 ∨ v 40
  c3878 : ¬ v 218 ∨ ¬ v 86 ∨ v 48
  c3879 : ¬ v 218 ∨ ¬ v 94 ∨ v 64
  c3880 : ¬ v 219 ∨ v 91
  c3881 : ¬ v 219 ∨ ¬ v 67 ∨ v 15
  c3882 : ¬ v 219 ∨ ¬ v 71 ∨ v 16
  c3883 : ¬ v 219 ∨ ¬ v 75 ∨ v 24
  c3884 : ¬ v 219 ∨ ¬ v 79 ∨ v 32
  c3885 : ¬ v 219 ∨ ¬ v 83 ∨ v 40
  c3886 : ¬ v 219 ∨ ¬ v 87 ∨ v 48
  c3887 : ¬ v 219 ∨ ¬ v 95 ∨ v 64
  c3888 : ¬ v 220 ∨ v 217 ∨ v 218 ∨ v 219
  c3889 : ¬ v 221 ∨ v 93
  c3890 : ¬ v 221 ∨ ¬ v 65 ∨ v 1
  c3897 : ¬ v 222 ∨ v 94
  c3898 : ¬ v 222 ∨ ¬ v 66 ∨ v 1
  c3899 : ¬ v 222 ∨ ¬ v 70 ∨ v 3
  c3900 : ¬ v 222 ∨ ¬ v 74 ∨ v 17
  c3901 : ¬ v 222 ∨ ¬ v 78 ∨ v 25
  c3902 : ¬ v 222 ∨ ¬ v 82 ∨ v 33
  c3903 : ¬ v 222 ∨ ¬ v 86 ∨ v 41
  c3904 : ¬ v 222 ∨ ¬ v 90 ∨ v 49
  c3905 : ¬ v 223 ∨ v 95
  c3906 : ¬ v 223 ∨ ¬ v 67 ∨ v 1
  c3907 : ¬ v 223 ∨ ¬ v 71 ∨ v 3
  c3908 : ¬ v 223 ∨ ¬ v 75 ∨ v 17
  c3909 : ¬ v 223 ∨ ¬ v 79 ∨ v 25
  c3910 : ¬ v 223 ∨ ¬ v 83 ∨ v 33
  c3911 : ¬ v 223 ∨ ¬ v 87 ∨ v 41
  c3912 : ¬ v 223 ∨ ¬ v 91 ∨ v 49
  c3913 : ¬ v 224 ∨ v 96
  c3914 : ¬ v 224 ∨ ¬ v 68 ∨ v 1
  c3915 : ¬ v 224 ∨ ¬ v 72 ∨ v 3
  c3916 : ¬ v 224 ∨ ¬ v 76 ∨ v 17
  c3917 : ¬ v 224 ∨ ¬ v 80 ∨ v 25

structure Input31 (v : Nat → Prop) : Prop where
  c3918 : ¬ v 224 ∨ ¬ v 84 ∨ v 33
  c3919 : ¬ v 224 ∨ ¬ v 88 ∨ v 41
  c3920 : ¬ v 224 ∨ ¬ v 92 ∨ v 49
  c3921 : ¬ v 225 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224
  c3922 : ¬ v 226 ∨ v 93
  c3923 : ¬ v 226 ∨ ¬ v 65 ∨ v 2
  c3924 : ¬ v 226 ∨ ¬ v 69 ∨ v 4
  c3925 : ¬ v 226 ∨ ¬ v 73 ∨ v 18
  c3926 : ¬ v 226 ∨ ¬ v 77 ∨ v 26
  c3927 : ¬ v 226 ∨ ¬ v 81 ∨ v 34
  c3928 : ¬ v 226 ∨ ¬ v 85 ∨ v 42
  c3930 : ¬ v 227 ∨ v 94
  c3932 : ¬ v 227 ∨ ¬ v 70 ∨ v 4
  c3933 : ¬ v 227 ∨ ¬ v 74 ∨ v 18
  c3934 : ¬ v 227 ∨ ¬ v 78 ∨ v 26
  c3935 : ¬ v 227 ∨ ¬ v 82 ∨ v 34
  c3936 : ¬ v 227 ∨ ¬ v 86 ∨ v 42
  c3938 : ¬ v 228 ∨ v 95
  c3939 : ¬ v 228 ∨ ¬ v 67 ∨ v 2
  c3940 : ¬ v 228 ∨ ¬ v 71 ∨ v 4
  c3941 : ¬ v 228 ∨ ¬ v 75 ∨ v 18
  c3942 : ¬ v 228 ∨ ¬ v 79 ∨ v 26
  c3943 : ¬ v 228 ∨ ¬ v 83 ∨ v 34
  c3944 : ¬ v 228 ∨ ¬ v 87 ∨ v 42
  c3946 : ¬ v 229 ∨ v 96
  c3947 : ¬ v 229 ∨ ¬ v 68 ∨ v 2
  c3948 : ¬ v 229 ∨ ¬ v 72 ∨ v 4
  c3949 : ¬ v 229 ∨ ¬ v 76 ∨ v 18
  c3950 : ¬ v 229 ∨ ¬ v 80 ∨ v 26
  c3951 : ¬ v 229 ∨ ¬ v 84 ∨ v 34
  c3952 : ¬ v 229 ∨ ¬ v 88 ∨ v 42
  c3954 : ¬ v 230 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229
  c3955 : ¬ v 231 ∨ v 93
  c3956 : ¬ v 231 ∨ ¬ v 65 ∨ v 5
  c3957 : ¬ v 231 ∨ ¬ v 69 ∨ v 6
  c3958 : ¬ v 231 ∨ ¬ v 73 ∨ v 19
  c3959 : ¬ v 231 ∨ ¬ v 77 ∨ v 27
  c3960 : ¬ v 231 ∨ ¬ v 81 ∨ v 35
  c3961 : ¬ v 231 ∨ ¬ v 85 ∨ v 43
  c3962 : ¬ v 231 ∨ ¬ v 89 ∨ v 51
  c3963 : ¬ v 232 ∨ v 94
  c3964 : ¬ v 232 ∨ ¬ v 66 ∨ v 5
  c3965 : ¬ v 232 ∨ ¬ v 70 ∨ v 6
  c3966 : ¬ v 232 ∨ ¬ v 74 ∨ v 19
  c3967 : ¬ v 232 ∨ ¬ v 78 ∨ v 27
  c3968 : ¬ v 232 ∨ ¬ v 82 ∨ v 35
  c3969 : ¬ v 232 ∨ ¬ v 86 ∨ v 43
  c3970 : ¬ v 232 ∨ ¬ v 90 ∨ v 51
  c3971 : ¬ v 233 ∨ v 95
  c3972 : ¬ v 233 ∨ ¬ v 67 ∨ v 5
  c3973 : ¬ v 233 ∨ ¬ v 71 ∨ v 6
  c3974 : ¬ v 233 ∨ ¬ v 75 ∨ v 19
  c3975 : ¬ v 233 ∨ ¬ v 79 ∨ v 27
  c3976 : ¬ v 233 ∨ ¬ v 83 ∨ v 35
  c3977 : ¬ v 233 ∨ ¬ v 87 ∨ v 43
  c3978 : ¬ v 233 ∨ ¬ v 91 ∨ v 51
  c3979 : ¬ v 234 ∨ v 96
  c3980 : ¬ v 234 ∨ ¬ v 68 ∨ v 5
  c3981 : ¬ v 234 ∨ ¬ v 72 ∨ v 6
  c3982 : ¬ v 234 ∨ ¬ v 76 ∨ v 19
  c3983 : ¬ v 234 ∨ ¬ v 80 ∨ v 27
  c3984 : ¬ v 234 ∨ ¬ v 84 ∨ v 35
  c3985 : ¬ v 234 ∨ ¬ v 88 ∨ v 43
  c3986 : ¬ v 234 ∨ ¬ v 92 ∨ v 51
  c3987 : ¬ v 235 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234
  c3988 : ¬ v 236 ∨ v 93
  c3989 : ¬ v 236 ∨ ¬ v 65 ∨ v 7
  c3990 : ¬ v 236 ∨ ¬ v 69 ∨ v 8
  c3991 : ¬ v 236 ∨ ¬ v 73 ∨ v 20
  c3992 : ¬ v 236 ∨ ¬ v 77 ∨ v 28
  c3996 : ¬ v 237 ∨ v 94
  c3997 : ¬ v 237 ∨ ¬ v 66 ∨ v 7
  c3998 : ¬ v 237 ∨ ¬ v 70 ∨ v 8
  c3999 : ¬ v 237 ∨ ¬ v 74 ∨ v 20
  c4000 : ¬ v 237 ∨ ¬ v 78 ∨ v 28
  c4001 : ¬ v 237 ∨ ¬ v 82 ∨ v 36
  c4002 : ¬ v 237 ∨ ¬ v 86 ∨ v 44
  c4004 : ¬ v 238 ∨ v 95
  c4005 : ¬ v 238 ∨ ¬ v 67 ∨ v 7
  c4006 : ¬ v 238 ∨ ¬ v 71 ∨ v 8

structure Input32 (v : Nat → Prop) : Prop where
  c4007 : ¬ v 238 ∨ ¬ v 75 ∨ v 20
  c4008 : ¬ v 238 ∨ ¬ v 79 ∨ v 28
  c4009 : ¬ v 238 ∨ ¬ v 83 ∨ v 36
  c4010 : ¬ v 238 ∨ ¬ v 87 ∨ v 44
  c4012 : ¬ v 239 ∨ v 96
  c4013 : ¬ v 239 ∨ ¬ v 68 ∨ v 7
  c4014 : ¬ v 239 ∨ ¬ v 72 ∨ v 8
  c4015 : ¬ v 239 ∨ ¬ v 76 ∨ v 20
  c4016 : ¬ v 239 ∨ ¬ v 80 ∨ v 28
  c4017 : ¬ v 239 ∨ ¬ v 84 ∨ v 36
  c4018 : ¬ v 239 ∨ ¬ v 88 ∨ v 44
  c4020 : ¬ v 240 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239
  c4021 : ¬ v 241 ∨ v 94
  c4022 : ¬ v 241 ∨ ¬ v 66 ∨ v 9
  c4023 : ¬ v 241 ∨ ¬ v 70 ∨ v 10
  c4024 : ¬ v 241 ∨ ¬ v 74 ∨ v 21
  c4025 : ¬ v 241 ∨ ¬ v 78 ∨ v 29
  c4026 : ¬ v 241 ∨ ¬ v 82 ∨ v 37
  c4027 : ¬ v 241 ∨ ¬ v 86 ∨ v 45
  c4028 : ¬ v 241 ∨ ¬ v 90 ∨ v 53
  c4029 : ¬ v 242 ∨ v 95
  c4030 : ¬ v 242 ∨ ¬ v 67 ∨ v 9
  c4031 : ¬ v 242 ∨ ¬ v 71 ∨ v 10
  c4032 : ¬ v 242 ∨ ¬ v 75 ∨ v 21
  c4033 : ¬ v 242 ∨ ¬ v 79 ∨ v 29
  c4034 : ¬ v 242 ∨ ¬ v 83 ∨ v 37
  c4035 : ¬ v 242 ∨ ¬ v 87 ∨ v 45
  c4036 : ¬ v 242 ∨ ¬ v 91 ∨ v 53
  c4037 : ¬ v 243 ∨ v 96
  c4038 : ¬ v 243 ∨ ¬ v 68 ∨ v 9
  c4039 : ¬ v 243 ∨ ¬ v 72 ∨ v 10
  c4040 : ¬ v 243 ∨ ¬ v 76 ∨ v 21
  c4041 : ¬ v 243 ∨ ¬ v 80 ∨ v 29
  c4042 : ¬ v 243 ∨ ¬ v 84 ∨ v 37
  c4043 : ¬ v 243 ∨ ¬ v 88 ∨ v 45
  c4044 : ¬ v 243 ∨ ¬ v 92 ∨ v 53
  c4045 : ¬ v 244 ∨ v 241 ∨ v 242 ∨ v 243
  c4046 : ¬ v 245 ∨ v 93
  c4047 : ¬ v 245 ∨ ¬ v 65 ∨ v 11
  c4048 : ¬ v 245 ∨ ¬ v 69 ∨ v 12
  c4049 : ¬ v 245 ∨ ¬ v 73 ∨ v 22
  c4050 : ¬ v 245 ∨ ¬ v 77 ∨ v 30
  c4051 : ¬ v 245 ∨ ¬ v 81 ∨ v 38
  c4052 : ¬ v 245 ∨ ¬ v 85 ∨ v 46
  c4053 : ¬ v 245 ∨ ¬ v 89 ∨ v 54
  c4054 : ¬ v 246 ∨ v 95
  c4055 : ¬ v 246 ∨ ¬ v 67 ∨ v 11
  c4056 : ¬ v 246 ∨ ¬ v 71 ∨ v 12
  c4057 : ¬ v 246 ∨ ¬ v 75 ∨ v 22
  c4058 : ¬ v 246 ∨ ¬ v 79 ∨ v 30
  c4059 : ¬ v 246 ∨ ¬ v 83 ∨ v 38
  c4060 : ¬ v 246 ∨ ¬ v 87 ∨ v 46
  c4061 : ¬ v 246 ∨ ¬ v 91 ∨ v 54
  c4062 : ¬ v 247 ∨ v 96
  c4063 : ¬ v 247 ∨ ¬ v 68 ∨ v 11
  c4064 : ¬ v 247 ∨ ¬ v 72 ∨ v 12
  c4065 : ¬ v 247 ∨ ¬ v 76 ∨ v 22
  c4066 : ¬ v 247 ∨ ¬ v 80 ∨ v 30
  c4067 : ¬ v 247 ∨ ¬ v 84 ∨ v 38
  c4068 : ¬ v 247 ∨ ¬ v 88 ∨ v 46
  c4069 : ¬ v 247 ∨ ¬ v 92 ∨ v 54
  c4070 : ¬ v 248 ∨ v 245 ∨ v 246 ∨ v 247
  c4071 : ¬ v 249 ∨ v 93
  c4072 : ¬ v 249 ∨ ¬ v 65 ∨ v 13
  c4073 : ¬ v 249 ∨ ¬ v 69 ∨ v 14
  c4074 : ¬ v 249 ∨ ¬ v 73 ∨ v 23
  c4075 : ¬ v 249 ∨ ¬ v 77 ∨ v 31
  c4076 : ¬ v 249 ∨ ¬ v 81 ∨ v 39
  c4077 : ¬ v 249 ∨ ¬ v 85 ∨ v 47
  c4079 : ¬ v 250 ∨ v 94
  c4080 : ¬ v 250 ∨ ¬ v 66 ∨ v 13
  c4081 : ¬ v 250 ∨ ¬ v 70 ∨ v 14
  c4082 : ¬ v 250 ∨ ¬ v 74 ∨ v 23
  c4083 : ¬ v 250 ∨ ¬ v 78 ∨ v 31
  c4084 : ¬ v 250 ∨ ¬ v 82 ∨ v 39
  c4085 : ¬ v 250 ∨ ¬ v 86 ∨ v 47
  c4087 : ¬ v 251 ∨ v 96
  c4088 : ¬ v 251 ∨ ¬ v 68 ∨ v 13
  c4089 : ¬ v 251 ∨ ¬ v 72 ∨ v 14
  c4090 : ¬ v 251 ∨ ¬ v 76 ∨ v 23

structure Input33 (v : Nat → Prop) : Prop where
  c4091 : ¬ v 251 ∨ ¬ v 80 ∨ v 31
  c4092 : ¬ v 251 ∨ ¬ v 84 ∨ v 39
  c4093 : ¬ v 251 ∨ ¬ v 88 ∨ v 47
  c4094 : ¬ v 251 ∨ ¬ v 92 ∨ v 55
  c4095 : ¬ v 252 ∨ v 249 ∨ v 250 ∨ v 251
  c4096 : ¬ v 253 ∨ v 93
  c4097 : ¬ v 253 ∨ ¬ v 65 ∨ v 15
  c4098 : ¬ v 253 ∨ ¬ v 69 ∨ v 16
  c4099 : ¬ v 253 ∨ ¬ v 73 ∨ v 24
  c4100 : ¬ v 253 ∨ ¬ v 77 ∨ v 32
  c4102 : ¬ v 253 ∨ ¬ v 85 ∨ v 48
  c4104 : ¬ v 254 ∨ v 94
  c4105 : ¬ v 254 ∨ ¬ v 66 ∨ v 15
  c4106 : ¬ v 254 ∨ ¬ v 70 ∨ v 16
  c4107 : ¬ v 254 ∨ ¬ v 74 ∨ v 24
  c4108 : ¬ v 254 ∨ ¬ v 78 ∨ v 32
  c4109 : ¬ v 254 ∨ ¬ v 82 ∨ v 40
  c4110 : ¬ v 254 ∨ ¬ v 86 ∨ v 48
  c4111 : ¬ v 254 ∨ ¬ v 90 ∨ v 56
  c4112 : ¬ v 255 ∨ v 95
  c4113 : ¬ v 255 ∨ ¬ v 67 ∨ v 15
  c4114 : ¬ v 255 ∨ ¬ v 71 ∨ v 16
  c4115 : ¬ v 255 ∨ ¬ v 75 ∨ v 24
  c4116 : ¬ v 255 ∨ ¬ v 79 ∨ v 32
  c4117 : ¬ v 255 ∨ ¬ v 83 ∨ v 40
  c4118 : ¬ v 255 ∨ ¬ v 87 ∨ v 48
  c4119 : ¬ v 255 ∨ ¬ v 91 ∨ v 56
  c4120 : ¬ v 256 ∨ v 253 ∨ v 254 ∨ v 255
  c4128 : v 3 ∨ v 122 ∨ v 158 ∨ v 49 ∨ v 230
  c4140 : v 3 ∨ v 122 ∨ v 41 ∨ v 194 ∨ v 230
  c4141 : v 3 ∨ v 122 ∨ v 41 ∨ v 194 ∨ ¬ v 225
  c4142 : v 3 ∨ v 122 ∨ v 41 ∨ v 194 ∨ v 57
  c4143 : v 3 ∨ v 122 ∨ v 41 ∨ ¬ v 189 ∨ v 230
  c4144 : v 3 ∨ v 122 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 225
  c4145 : v 3 ∨ v 122 ∨ v 41 ∨ ¬ v 189 ∨ v 57
  c4146 : v 3 ∨ v 122 ∨ v 41 ∨ v 49 ∨ v 230
  c4147 : v 3 ∨ v 122 ∨ v 41 ∨ v 49 ∨ ¬ v 225
  c4148 : v 3 ∨ v 122 ∨ v 41 ∨ v 49 ∨ v 57
  c4150 : v 3 ∨ ¬ v 117 ∨ v 158 ∨ v 194 ∨ ¬ v 225
  c4152 : v 3 ∨ ¬ v 117 ∨ v 158 ∨ ¬ v 189 ∨ v 230
  c4155 : v 3 ∨ ¬ v 117 ∨ v 158 ∨ v 49 ∨ v 230
  c4157 : v 3 ∨ ¬ v 117 ∨ v 158 ∨ v 49 ∨ v 57
  c4167 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ v 194 ∨ v 230
  c4168 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ v 194 ∨ ¬ v 225
  c4169 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ v 194 ∨ v 57
  c4170 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ v 230
  c4171 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 225
  c4172 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ v 57
  c4173 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ v 230
  c4174 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ ¬ v 225
  c4175 : v 3 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ v 57
  c4177 : v 3 ∨ v 33 ∨ v 158 ∨ v 194 ∨ ¬ v 225
  c4194 : v 3 ∨ v 33 ∨ v 41 ∨ v 194 ∨ v 230
  c4195 : v 3 ∨ v 33 ∨ v 41 ∨ v 194 ∨ ¬ v 225
  c4196 : v 3 ∨ v 33 ∨ v 41 ∨ v 194 ∨ v 57
  c4199 : v 3 ∨ v 33 ∨ v 41 ∨ ¬ v 189 ∨ v 57
  c4200 : v 3 ∨ v 33 ∨ v 41 ∨ v 49 ∨ v 230
  c4202 : v 3 ∨ v 33 ∨ v 41 ∨ v 49 ∨ v 57
  c4203 : v 17 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c4208 : v 17 ∨ v 127 ∨ v 163 ∨ ¬ v 189 ∨ v 57
  c4209 : v 17 ∨ v 127 ∨ v 163 ∨ v 49 ∨ v 235
  c4210 : v 17 ∨ v 127 ∨ v 163 ∨ v 49 ∨ ¬ v 225
  c4211 : v 17 ∨ v 127 ∨ v 163 ∨ v 49 ∨ v 57
  c4212 : v 17 ∨ v 127 ∨ ¬ v 153 ∨ v 199 ∨ v 235
  c4213 : v 17 ∨ v 127 ∨ ¬ v 153 ∨ v 199 ∨ ¬ v 225
  c4215 : v 17 ∨ v 127 ∨ ¬ v 153 ∨ ¬ v 189 ∨ v 235
  c4218 : v 17 ∨ v 127 ∨ ¬ v 153 ∨ v 49 ∨ v 235
  c4221 : v 17 ∨ v 127 ∨ v 41 ∨ v 199 ∨ v 235
  c4222 : v 17 ∨ v 127 ∨ v 41 ∨ v 199 ∨ ¬ v 225
  c4223 : v 17 ∨ v 127 ∨ v 41 ∨ v 199 ∨ v 57
  c4225 : v 17 ∨ v 127 ∨ v 41 ∨ ¬ v 189 ∨ ¬ v 225
  c4226 : v 17 ∨ v 127 ∨ v 41 ∨ ¬ v 189 ∨ v 57
  c4227 : v 17 ∨ v 127 ∨ v 41 ∨ v 49 ∨ v 235
  c4229 : v 17 ∨ v 127 ∨ v 41 ∨ v 49 ∨ v 57
  c4230 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ v 199 ∨ v 235
  c4231 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ v 199 ∨ ¬ v 225
  c4232 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ v 199 ∨ v 57
  c4233 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ ¬ v 189 ∨ v 235
  c4235 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ ¬ v 189 ∨ v 57
  c4236 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ v 49 ∨ v 235

structure Input34 (v : Nat → Prop) : Prop where
  c4237 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ v 49 ∨ ¬ v 225
  c4238 : v 17 ∨ ¬ v 117 ∨ v 163 ∨ v 49 ∨ v 57
  c4241 : v 17 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 199 ∨ v 57
  c4245 : v 17 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 49 ∨ v 235
  c4246 : v 17 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 49 ∨ ¬ v 225
  c4247 : v 17 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 49 ∨ v 57
  c4248 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ v 199 ∨ v 235
  c4249 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ v 199 ∨ ¬ v 225
  c4250 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ v 199 ∨ v 57
  c4251 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ v 235
  c4253 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ v 57
  c4254 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ v 235
  c4255 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ ¬ v 225
  c4256 : v 17 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ v 57
  c4258 : v 17 ∨ v 33 ∨ v 163 ∨ v 199 ∨ ¬ v 225
  c4259 : v 17 ∨ v 33 ∨ v 163 ∨ v 199 ∨ v 57
  c4265 : v 17 ∨ v 33 ∨ v 163 ∨ v 49 ∨ v 57
  c4274 : v 17 ∨ v 33 ∨ ¬ v 153 ∨ v 49 ∨ v 57
  c4275 : v 17 ∨ v 33 ∨ v 41 ∨ v 199 ∨ v 235
  c4276 : v 17 ∨ v 33 ∨ v 41 ∨ v 199 ∨ ¬ v 225
  c4277 : v 17 ∨ v 33 ∨ v 41 ∨ v 199 ∨ v 57
  c4278 : v 17 ∨ v 33 ∨ v 41 ∨ ¬ v 189 ∨ v 235
  c4281 : v 17 ∨ v 33 ∨ v 41 ∨ v 49 ∨ v 235
  c4283 : v 17 ∨ v 33 ∨ v 41 ∨ v 49 ∨ v 57
  c4285 : v 25 ∨ v 132 ∨ v 168 ∨ v 204 ∨ ¬ v 225
  c4286 : v 25 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 57
  c4289 : v 25 ∨ v 132 ∨ v 168 ∨ ¬ v 189 ∨ v 57
  c4290 : v 25 ∨ v 132 ∨ v 168 ∨ v 49 ∨ v 240
  c4293 : v 25 ∨ v 132 ∨ ¬ v 153 ∨ v 204 ∨ v 240
  c4295 : v 25 ∨ v 132 ∨ ¬ v 153 ∨ v 204 ∨ v 57
  c4296 : v 25 ∨ v 132 ∨ ¬ v 153 ∨ ¬ v 189 ∨ v 240
  c4302 : v 25 ∨ v 132 ∨ v 41 ∨ v 204 ∨ v 240
  c4303 : v 25 ∨ v 132 ∨ v 41 ∨ v 204 ∨ ¬ v 225
  c4304 : v 25 ∨ v 132 ∨ v 41 ∨ v 204 ∨ v 57
  c4305 : v 25 ∨ v 132 ∨ v 41 ∨ ¬ v 189 ∨ v 240
  c4308 : v 25 ∨ v 132 ∨ v 41 ∨ v 49 ∨ v 240
  c4309 : v 25 ∨ v 132 ∨ v 41 ∨ v 49 ∨ ¬ v 225
  c4310 : v 25 ∨ v 132 ∨ v 41 ∨ v 49 ∨ v 57
  c4311 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ v 204 ∨ v 240
  c4312 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ v 204 ∨ ¬ v 225
  c4313 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ v 204 ∨ v 57
  c4314 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ ¬ v 189 ∨ v 240
  c4315 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ ¬ v 189 ∨ ¬ v 225
  c4316 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ ¬ v 189 ∨ v 57
  c4317 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ v 49 ∨ v 240
  c4318 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ v 49 ∨ ¬ v 225
  c4319 : v 25 ∨ ¬ v 117 ∨ v 168 ∨ v 49 ∨ v 57
  c4321 : v 25 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 204 ∨ ¬ v 225
  c4322 : v 25 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 204 ∨ v 57
  c4326 : v 25 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 49 ∨ v 240
  c4328 : v 25 ∨ ¬ v 117 ∨ ¬ v 153 ∨ v 49 ∨ v 57
  c4329 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ v 204 ∨ v 240
  c4330 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ v 204 ∨ ¬ v 225
  c4331 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ v 204 ∨ v 57
  c4332 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ v 240
  c4334 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ ¬ v 189 ∨ v 57
  c4335 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ v 240
  c4336 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ ¬ v 225
  c4337 : v 25 ∨ ¬ v 117 ∨ v 41 ∨ v 49 ∨ v 57
  c4338 : v 25 ∨ v 33 ∨ v 168 ∨ v 204 ∨ v 240
  c4340 : v 25 ∨ v 33 ∨ v 168 ∨ v 204 ∨ v 57
  c4343 : v 25 ∨ v 33 ∨ v 168 ∨ ¬ v 189 ∨ v 57
  c4344 : v 25 ∨ v 33 ∨ v 168 ∨ v 49 ∨ v 240
  c4346 : v 25 ∨ v 33 ∨ v 168 ∨ v 49 ∨ v 57
  c4349 : v 25 ∨ v 33 ∨ ¬ v 153 ∨ v 204 ∨ v 57
  c4353 : v 25 ∨ v 33 ∨ ¬ v 153 ∨ v 49 ∨ v 240
  c4356 : v 25 ∨ v 33 ∨ v 41 ∨ v 204 ∨ v 240
  c4359 : v 25 ∨ v 33 ∨ v 41 ∨ ¬ v 189 ∨ v 240
  c4364 : v 25 ∨ v 33 ∨ v 41 ∨ v 49 ∨ v 57
  c4365 : v 122 ∨ v 158 ∨ v 194 ∨ v 230
  c4420 : v 2 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 225
  c4421 : v 2 ∨ v 34 ∨ v 153 ∨ v 189 ∨ ¬ v 230
  c4422 : v 2 ∨ v 34 ∨ v 153 ∨ v 189 ∨ v 58
  c4423 : v 2 ∨ v 34 ∨ v 153 ∨ ¬ v 194 ∨ v 225
  c4424 : v 2 ∨ v 34 ∨ v 153 ∨ ¬ v 194 ∨ ¬ v 230
  c4425 : v 2 ∨ v 34 ∨ v 153 ∨ ¬ v 194 ∨ v 58
  c4426 : v 2 ∨ v 34 ∨ v 153 ∨ v 50 ∨ v 225
  c4427 : v 2 ∨ v 34 ∨ v 153 ∨ v 50 ∨ ¬ v 230
  c4428 : v 2 ∨ v 34 ∨ v 153 ∨ v 50 ∨ v 58
  c4429 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ v 189 ∨ v 225

structure Input35 (v : Nat → Prop) : Prop where
  c4430 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ v 189 ∨ ¬ v 230
  c4431 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ v 189 ∨ v 58
  c4432 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 225
  c4433 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ ¬ v 230
  c4434 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 58
  c4435 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ v 225
  c4436 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 230
  c4437 : v 2 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ v 58
  c4438 : v 2 ∨ v 34 ∨ v 42 ∨ v 189 ∨ v 225
  c4439 : v 2 ∨ v 34 ∨ v 42 ∨ v 189 ∨ ¬ v 230
  c4440 : v 2 ∨ v 34 ∨ v 42 ∨ v 189 ∨ v 58
  c4441 : v 2 ∨ v 34 ∨ v 42 ∨ ¬ v 194 ∨ v 225
  c4444 : v 2 ∨ v 34 ∨ v 42 ∨ v 50 ∨ v 225
  c4445 : v 2 ∨ v 34 ∨ v 42 ∨ v 50 ∨ ¬ v 230
  c4447 : v 18 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c4449 : v 18 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 58
  c4450 : v 18 ∨ v 127 ∨ v 163 ∨ ¬ v 194 ∨ v 235
  c4451 : v 18 ∨ v 127 ∨ v 163 ∨ ¬ v 194 ∨ ¬ v 230
  c4452 : v 18 ∨ v 127 ∨ v 163 ∨ ¬ v 194 ∨ v 58
  c4453 : v 18 ∨ v 127 ∨ v 163 ∨ v 50 ∨ v 235
  c4454 : v 18 ∨ v 127 ∨ v 163 ∨ v 50 ∨ ¬ v 230
  c4455 : v 18 ∨ v 127 ∨ v 163 ∨ v 50 ∨ v 58
  c4456 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ v 199 ∨ v 235
  c4457 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ v 199 ∨ ¬ v 230
  c4458 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ v 199 ∨ v 58
  c4459 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 235
  c4461 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 58
  c4462 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ v 50 ∨ v 235
  c4463 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 230
  c4464 : v 18 ∨ v 127 ∨ ¬ v 158 ∨ v 50 ∨ v 58
  c4465 : v 18 ∨ v 127 ∨ v 42 ∨ v 199 ∨ v 235
  c4466 : v 18 ∨ v 127 ∨ v 42 ∨ v 199 ∨ ¬ v 230
  c4467 : v 18 ∨ v 127 ∨ v 42 ∨ v 199 ∨ v 58
  c4468 : v 18 ∨ v 127 ∨ v 42 ∨ ¬ v 194 ∨ v 235
  c4471 : v 18 ∨ v 127 ∨ v 42 ∨ v 50 ∨ v 235
  c4472 : v 18 ∨ v 127 ∨ v 42 ∨ v 50 ∨ ¬ v 230
  c4473 : v 18 ∨ v 127 ∨ v 42 ∨ v 50 ∨ v 58
  c4474 : v 18 ∨ ¬ v 122 ∨ v 163 ∨ v 199 ∨ v 235
  c4475 : v 18 ∨ ¬ v 122 ∨ v 163 ∨ v 199 ∨ ¬ v 230
  c4482 : v 18 ∨ ¬ v 122 ∨ v 163 ∨ v 50 ∨ v 58
  c4483 : v 18 ∨ ¬ v 122 ∨ ¬ v 158 ∨ v 199 ∨ v 235
  c4489 : v 18 ∨ ¬ v 122 ∨ ¬ v 158 ∨ v 50 ∨ v 235
  c4492 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ v 199 ∨ v 235
  c4493 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ v 199 ∨ ¬ v 230
  c4494 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ v 199 ∨ v 58
  c4495 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ ¬ v 194 ∨ v 235
  c4498 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ v 50 ∨ v 235
  c4499 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ v 50 ∨ ¬ v 230
  c4500 : v 18 ∨ ¬ v 122 ∨ v 42 ∨ v 50 ∨ v 58
  c4501 : v 18 ∨ v 34 ∨ v 163 ∨ v 199 ∨ v 235
  c4502 : v 18 ∨ v 34 ∨ v 163 ∨ v 199 ∨ ¬ v 230
  c4503 : v 18 ∨ v 34 ∨ v 163 ∨ v 199 ∨ v 58
  c4504 : v 18 ∨ v 34 ∨ v 163 ∨ ¬ v 194 ∨ v 235
  c4507 : v 18 ∨ v 34 ∨ v 163 ∨ v 50 ∨ v 235
  c4509 : v 18 ∨ v 34 ∨ v 163 ∨ v 50 ∨ v 58
  c4510 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ v 199 ∨ v 235
  c4511 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ v 199 ∨ ¬ v 230
  c4512 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ v 199 ∨ v 58
  c4513 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 235
  c4514 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ ¬ v 230
  c4516 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ v 235
  c4517 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 230
  c4518 : v 18 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ v 58
  c4519 : v 18 ∨ v 34 ∨ v 42 ∨ v 199 ∨ v 235
  c4520 : v 18 ∨ v 34 ∨ v 42 ∨ v 199 ∨ ¬ v 230
  c4521 : v 18 ∨ v 34 ∨ v 42 ∨ v 199 ∨ v 58
  c4522 : v 18 ∨ v 34 ∨ v 42 ∨ ¬ v 194 ∨ v 235
  c4523 : v 18 ∨ v 34 ∨ v 42 ∨ ¬ v 194 ∨ ¬ v 230
  c4525 : v 18 ∨ v 34 ∨ v 42 ∨ v 50 ∨ v 235
  c4526 : v 18 ∨ v 34 ∨ v 42 ∨ v 50 ∨ ¬ v 230
  c4527 : v 18 ∨ v 34 ∨ v 42 ∨ v 50 ∨ v 58
  c4528 : v 26 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 240
  c4529 : v 26 ∨ v 132 ∨ v 168 ∨ v 204 ∨ ¬ v 230
  c4530 : v 26 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 58
  c4531 : v 26 ∨ v 132 ∨ v 168 ∨ ¬ v 194 ∨ v 240
  c4533 : v 26 ∨ v 132 ∨ v 168 ∨ ¬ v 194 ∨ v 58
  c4534 : v 26 ∨ v 132 ∨ v 168 ∨ v 50 ∨ v 240
  c4535 : v 26 ∨ v 132 ∨ v 168 ∨ v 50 ∨ ¬ v 230
  c4536 : v 26 ∨ v 132 ∨ v 168 ∨ v 50 ∨ v 58
  c4537 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 204 ∨ v 240

structure Input36 (v : Nat → Prop) : Prop where
  c4538 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 204 ∨ ¬ v 230
  c4539 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 204 ∨ v 58
  c4540 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 240
  c4543 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 50 ∨ v 240
  c4544 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 230
  c4545 : v 26 ∨ v 132 ∨ ¬ v 158 ∨ v 50 ∨ v 58
  c4546 : v 26 ∨ v 132 ∨ v 42 ∨ v 204 ∨ v 240
  c4547 : v 26 ∨ v 132 ∨ v 42 ∨ v 204 ∨ ¬ v 230
  c4548 : v 26 ∨ v 132 ∨ v 42 ∨ v 204 ∨ v 58
  c4552 : v 26 ∨ v 132 ∨ v 42 ∨ v 50 ∨ v 240
  c4553 : v 26 ∨ v 132 ∨ v 42 ∨ v 50 ∨ ¬ v 230
  c4554 : v 26 ∨ v 132 ∨ v 42 ∨ v 50 ∨ v 58
  c4555 : v 26 ∨ ¬ v 122 ∨ v 168 ∨ v 204 ∨ v 240
  c4557 : v 26 ∨ ¬ v 122 ∨ v 168 ∨ v 204 ∨ v 58
  c4561 : v 26 ∨ ¬ v 122 ∨ v 168 ∨ v 50 ∨ v 240
  c4562 : v 26 ∨ ¬ v 122 ∨ v 168 ∨ v 50 ∨ ¬ v 230
  c4563 : v 26 ∨ ¬ v 122 ∨ v 168 ∨ v 50 ∨ v 58
  c4565 : v 26 ∨ ¬ v 122 ∨ ¬ v 158 ∨ v 204 ∨ ¬ v 230
  c4566 : v 26 ∨ ¬ v 122 ∨ ¬ v 158 ∨ v 204 ∨ v 58
  c4573 : v 26 ∨ ¬ v 122 ∨ v 42 ∨ v 204 ∨ v 240
  c4574 : v 26 ∨ ¬ v 122 ∨ v 42 ∨ v 204 ∨ ¬ v 230
  c4575 : v 26 ∨ ¬ v 122 ∨ v 42 ∨ v 204 ∨ v 58
  c4579 : v 26 ∨ ¬ v 122 ∨ v 42 ∨ v 50 ∨ v 240
  c4580 : v 26 ∨ ¬ v 122 ∨ v 42 ∨ v 50 ∨ ¬ v 230
  c4581 : v 26 ∨ ¬ v 122 ∨ v 42 ∨ v 50 ∨ v 58
  c4582 : v 26 ∨ v 34 ∨ v 168 ∨ v 204 ∨ v 240
  c4583 : v 26 ∨ v 34 ∨ v 168 ∨ v 204 ∨ ¬ v 230
  c4584 : v 26 ∨ v 34 ∨ v 168 ∨ v 204 ∨ v 58
  c4588 : v 26 ∨ v 34 ∨ v 168 ∨ v 50 ∨ v 240
  c4590 : v 26 ∨ v 34 ∨ v 168 ∨ v 50 ∨ v 58
  c4591 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ v 204 ∨ v 240
  c4592 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ v 204 ∨ ¬ v 230
  c4593 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ v 204 ∨ v 58
  c4594 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 240
  c4595 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ ¬ v 230
  c4596 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ ¬ v 194 ∨ v 58
  c4597 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ v 240
  c4598 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ ¬ v 230
  c4599 : v 26 ∨ v 34 ∨ ¬ v 158 ∨ v 50 ∨ v 58
  c4600 : v 26 ∨ v 34 ∨ v 42 ∨ v 204 ∨ v 240
  c4601 : v 26 ∨ v 34 ∨ v 42 ∨ v 204 ∨ ¬ v 230
  c4602 : v 26 ∨ v 34 ∨ v 42 ∨ v 204 ∨ v 58
  c4603 : v 26 ∨ v 34 ∨ v 42 ∨ ¬ v 194 ∨ v 240
  c4606 : v 26 ∨ v 34 ∨ v 42 ∨ v 50 ∨ v 240
  c4608 : v 26 ∨ v 34 ∨ v 42 ∨ v 50 ∨ v 58
  c4609 : v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c4664 : v 5 ∨ v 35 ∨ v 153 ∨ v 189 ∨ v 225
  c4665 : v 5 ∨ v 35 ∨ v 153 ∨ v 189 ∨ ¬ v 235
  c4666 : v 5 ∨ v 35 ∨ v 153 ∨ v 189 ∨ v 59
  c4667 : v 5 ∨ v 35 ∨ v 153 ∨ ¬ v 199 ∨ v 225
  c4668 : v 5 ∨ v 35 ∨ v 153 ∨ ¬ v 199 ∨ ¬ v 235
  c4669 : v 5 ∨ v 35 ∨ v 153 ∨ ¬ v 199 ∨ v 59
  c4670 : v 5 ∨ v 35 ∨ v 153 ∨ v 51 ∨ v 225
  c4671 : v 5 ∨ v 35 ∨ v 153 ∨ v 51 ∨ ¬ v 235
  c4672 : v 5 ∨ v 35 ∨ v 153 ∨ v 51 ∨ v 59
  c4673 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ v 189 ∨ v 225
  c4674 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ v 189 ∨ ¬ v 235
  c4675 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ v 189 ∨ v 59
  c4676 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 225
  c4677 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 235
  c4678 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 59
  c4679 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ v 225
  c4680 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ ¬ v 235
  c4681 : v 5 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ v 59
  c4682 : v 5 ∨ v 35 ∨ v 43 ∨ v 189 ∨ v 225
  c4683 : v 5 ∨ v 35 ∨ v 43 ∨ v 189 ∨ ¬ v 235
  c4684 : v 5 ∨ v 35 ∨ v 43 ∨ v 189 ∨ v 59
  c4685 : v 5 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ v 225
  c4686 : v 5 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ ¬ v 235
  c4687 : v 5 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ v 59
  c4688 : v 5 ∨ v 35 ∨ v 43 ∨ v 51 ∨ v 225
  c4689 : v 5 ∨ v 35 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4690 : v 5 ∨ v 35 ∨ v 43 ∨ v 51 ∨ v 59
  c4691 : v 6 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 230
  c4694 : v 6 ∨ v 122 ∨ v 158 ∨ ¬ v 199 ∨ v 230
  c4700 : v 6 ∨ v 122 ∨ ¬ v 163 ∨ v 194 ∨ v 230
  c4702 : v 6 ∨ v 122 ∨ ¬ v 163 ∨ v 194 ∨ v 59
  c4707 : v 6 ∨ v 122 ∨ ¬ v 163 ∨ v 51 ∨ ¬ v 235
  c4709 : v 6 ∨ v 122 ∨ v 43 ∨ v 194 ∨ v 230
  c4710 : v 6 ∨ v 122 ∨ v 43 ∨ v 194 ∨ ¬ v 235

structure Input37 (v : Nat → Prop) : Prop where
  c4711 : v 6 ∨ v 122 ∨ v 43 ∨ v 194 ∨ v 59
  c4712 : v 6 ∨ v 122 ∨ v 43 ∨ ¬ v 199 ∨ v 230
  c4713 : v 6 ∨ v 122 ∨ v 43 ∨ ¬ v 199 ∨ ¬ v 235
  c4714 : v 6 ∨ v 122 ∨ v 43 ∨ ¬ v 199 ∨ v 59
  c4715 : v 6 ∨ v 122 ∨ v 43 ∨ v 51 ∨ v 230
  c4716 : v 6 ∨ v 122 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4717 : v 6 ∨ v 122 ∨ v 43 ∨ v 51 ∨ v 59
  c4718 : v 6 ∨ ¬ v 127 ∨ v 158 ∨ v 194 ∨ v 230
  c4730 : v 6 ∨ ¬ v 127 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 230
  c4736 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ v 194 ∨ v 230
  c4737 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ v 194 ∨ ¬ v 235
  c4738 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ v 194 ∨ v 59
  c4739 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ ¬ v 199 ∨ v 230
  c4741 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ ¬ v 199 ∨ v 59
  c4742 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ v 51 ∨ v 230
  c4743 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4744 : v 6 ∨ ¬ v 127 ∨ v 43 ∨ v 51 ∨ v 59
  c4745 : v 6 ∨ v 35 ∨ v 158 ∨ v 194 ∨ v 230
  c4746 : v 6 ∨ v 35 ∨ v 158 ∨ v 194 ∨ ¬ v 235
  c4747 : v 6 ∨ v 35 ∨ v 158 ∨ v 194 ∨ v 59
  c4748 : v 6 ∨ v 35 ∨ v 158 ∨ ¬ v 199 ∨ v 230
  c4749 : v 6 ∨ v 35 ∨ v 158 ∨ ¬ v 199 ∨ ¬ v 235
  c4750 : v 6 ∨ v 35 ∨ v 158 ∨ ¬ v 199 ∨ v 59
  c4751 : v 6 ∨ v 35 ∨ v 158 ∨ v 51 ∨ v 230
  c4754 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ v 194 ∨ v 230
  c4755 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ v 194 ∨ ¬ v 235
  c4756 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ v 194 ∨ v 59
  c4757 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 230
  c4759 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 59
  c4760 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ v 230
  c4761 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ ¬ v 235
  c4762 : v 6 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ v 59
  c4763 : v 6 ∨ v 35 ∨ v 43 ∨ v 194 ∨ v 230
  c4764 : v 6 ∨ v 35 ∨ v 43 ∨ v 194 ∨ ¬ v 235
  c4765 : v 6 ∨ v 35 ∨ v 43 ∨ v 194 ∨ v 59
  c4766 : v 6 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ v 230
  c4767 : v 6 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ ¬ v 235
  c4768 : v 6 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ v 59
  c4769 : v 6 ∨ v 35 ∨ v 43 ∨ v 51 ∨ v 230
  c4770 : v 6 ∨ v 35 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4771 : v 6 ∨ v 35 ∨ v 43 ∨ v 51 ∨ v 59
  c4773 : v 27 ∨ v 132 ∨ v 168 ∨ v 204 ∨ ¬ v 235
  c4774 : v 27 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 59
  c4775 : v 27 ∨ v 132 ∨ v 168 ∨ ¬ v 199 ∨ v 240
  c4776 : v 27 ∨ v 132 ∨ v 168 ∨ ¬ v 199 ∨ ¬ v 235
  c4777 : v 27 ∨ v 132 ∨ v 168 ∨ ¬ v 199 ∨ v 59
  c4778 : v 27 ∨ v 132 ∨ v 168 ∨ v 51 ∨ v 240
  c4779 : v 27 ∨ v 132 ∨ v 168 ∨ v 51 ∨ ¬ v 235
  c4780 : v 27 ∨ v 132 ∨ v 168 ∨ v 51 ∨ v 59
  c4781 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ v 204 ∨ v 240
  c4782 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ v 204 ∨ ¬ v 235
  c4783 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ v 204 ∨ v 59
  c4784 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 240
  c4785 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 235
  c4786 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 59
  c4787 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ v 51 ∨ v 240
  c4788 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ v 51 ∨ ¬ v 235
  c4789 : v 27 ∨ v 132 ∨ ¬ v 163 ∨ v 51 ∨ v 59
  c4790 : v 27 ∨ v 132 ∨ v 43 ∨ v 204 ∨ v 240
  c4791 : v 27 ∨ v 132 ∨ v 43 ∨ v 204 ∨ ¬ v 235
  c4792 : v 27 ∨ v 132 ∨ v 43 ∨ v 204 ∨ v 59
  c4793 : v 27 ∨ v 132 ∨ v 43 ∨ ¬ v 199 ∨ v 240
  c4794 : v 27 ∨ v 132 ∨ v 43 ∨ ¬ v 199 ∨ ¬ v 235
  c4795 : v 27 ∨ v 132 ∨ v 43 ∨ ¬ v 199 ∨ v 59
  c4796 : v 27 ∨ v 132 ∨ v 43 ∨ v 51 ∨ v 240
  c4797 : v 27 ∨ v 132 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4798 : v 27 ∨ v 132 ∨ v 43 ∨ v 51 ∨ v 59
  c4799 : v 27 ∨ ¬ v 127 ∨ v 168 ∨ v 204 ∨ v 240
  c4800 : v 27 ∨ ¬ v 127 ∨ v 168 ∨ v 204 ∨ ¬ v 235
  c4801 : v 27 ∨ ¬ v 127 ∨ v 168 ∨ v 204 ∨ v 59
  c4805 : v 27 ∨ ¬ v 127 ∨ v 168 ∨ v 51 ∨ v 240
  c4806 : v 27 ∨ ¬ v 127 ∨ v 168 ∨ v 51 ∨ ¬ v 235
  c4807 : v 27 ∨ ¬ v 127 ∨ v 168 ∨ v 51 ∨ v 59
  c4808 : v 27 ∨ ¬ v 127 ∨ ¬ v 163 ∨ v 204 ∨ v 240
  c4814 : v 27 ∨ ¬ v 127 ∨ ¬ v 163 ∨ v 51 ∨ v 240
  c4816 : v 27 ∨ ¬ v 127 ∨ ¬ v 163 ∨ v 51 ∨ v 59
  c4817 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ v 204 ∨ v 240
  c4818 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ v 204 ∨ ¬ v 235
  c4819 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ v 204 ∨ v 59
  c4820 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ ¬ v 199 ∨ v 240

structure Input38 (v : Nat → Prop) : Prop where
  c4823 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ v 51 ∨ v 240
  c4824 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4825 : v 27 ∨ ¬ v 127 ∨ v 43 ∨ v 51 ∨ v 59
  c4826 : v 27 ∨ v 35 ∨ v 168 ∨ v 204 ∨ v 240
  c4827 : v 27 ∨ v 35 ∨ v 168 ∨ v 204 ∨ ¬ v 235
  c4828 : v 27 ∨ v 35 ∨ v 168 ∨ v 204 ∨ v 59
  c4829 : v 27 ∨ v 35 ∨ v 168 ∨ ¬ v 199 ∨ v 240
  c4830 : v 27 ∨ v 35 ∨ v 168 ∨ ¬ v 199 ∨ ¬ v 235
  c4831 : v 27 ∨ v 35 ∨ v 168 ∨ ¬ v 199 ∨ v 59
  c4832 : v 27 ∨ v 35 ∨ v 168 ∨ v 51 ∨ v 240
  c4833 : v 27 ∨ v 35 ∨ v 168 ∨ v 51 ∨ ¬ v 235
  c4834 : v 27 ∨ v 35 ∨ v 168 ∨ v 51 ∨ v 59
  c4835 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ v 204 ∨ v 240
  c4836 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ v 204 ∨ ¬ v 235
  c4837 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ v 204 ∨ v 59
  c4838 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 240
  c4839 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ ¬ v 235
  c4840 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ ¬ v 199 ∨ v 59
  c4841 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ v 240
  c4842 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ ¬ v 235
  c4843 : v 27 ∨ v 35 ∨ ¬ v 163 ∨ v 51 ∨ v 59
  c4844 : v 27 ∨ v 35 ∨ v 43 ∨ v 204 ∨ v 240
  c4845 : v 27 ∨ v 35 ∨ v 43 ∨ v 204 ∨ ¬ v 235
  c4846 : v 27 ∨ v 35 ∨ v 43 ∨ v 204 ∨ v 59
  c4847 : v 27 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ v 240
  c4848 : v 27 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ ¬ v 235
  c4849 : v 27 ∨ v 35 ∨ v 43 ∨ ¬ v 199 ∨ v 59
  c4850 : v 27 ∨ v 35 ∨ v 43 ∨ v 51 ∨ v 240
  c4851 : v 27 ∨ v 35 ∨ v 43 ∨ v 51 ∨ ¬ v 235
  c4852 : v 27 ∨ v 35 ∨ v 43 ∨ v 51 ∨ v 59
  c4853 : v 132 ∨ v 168 ∨ v 204 ∨ v 240
  c4908 : v 7 ∨ v 36 ∨ v 153 ∨ v 189 ∨ v 225
  c4909 : v 7 ∨ v 36 ∨ v 153 ∨ v 189 ∨ ¬ v 240
  c4910 : v 7 ∨ v 36 ∨ v 153 ∨ v 189 ∨ v 60
  c4911 : v 7 ∨ v 36 ∨ v 153 ∨ ¬ v 204 ∨ v 225
  c4912 : v 7 ∨ v 36 ∨ v 153 ∨ ¬ v 204 ∨ ¬ v 240
  c4913 : v 7 ∨ v 36 ∨ v 153 ∨ ¬ v 204 ∨ v 60
  c4914 : v 7 ∨ v 36 ∨ v 153 ∨ v 52 ∨ v 225
  c4915 : v 7 ∨ v 36 ∨ v 153 ∨ v 52 ∨ ¬ v 240
  c4916 : v 7 ∨ v 36 ∨ v 153 ∨ v 52 ∨ v 60
  c4917 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ v 189 ∨ v 225
  c4918 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ v 189 ∨ ¬ v 240
  c4919 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ v 189 ∨ v 60
  c4920 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 225
  c4921 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ ¬ v 204 ∨ ¬ v 240
  c4922 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 60
  c4923 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ v 225
  c4924 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ ¬ v 240
  c4925 : v 7 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ v 60
  c4926 : v 7 ∨ v 36 ∨ v 44 ∨ v 189 ∨ v 225
  c4927 : v 7 ∨ v 36 ∨ v 44 ∨ v 189 ∨ ¬ v 240
  c4928 : v 7 ∨ v 36 ∨ v 44 ∨ v 189 ∨ v 60
  c4929 : v 7 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ v 225
  c4930 : v 7 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ ¬ v 240
  c4932 : v 7 ∨ v 36 ∨ v 44 ∨ v 52 ∨ v 225
  c4933 : v 7 ∨ v 36 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c4935 : v 8 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 230
  c4940 : v 8 ∨ v 122 ∨ v 158 ∨ ¬ v 204 ∨ v 60
  c4942 : v 8 ∨ v 122 ∨ v 158 ∨ v 52 ∨ ¬ v 240
  c4944 : v 8 ∨ v 122 ∨ ¬ v 168 ∨ v 194 ∨ v 230
  c4949 : v 8 ∨ v 122 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 60
  c4950 : v 8 ∨ v 122 ∨ ¬ v 168 ∨ v 52 ∨ v 230
  c4953 : v 8 ∨ v 122 ∨ v 44 ∨ v 194 ∨ v 230
  c4954 : v 8 ∨ v 122 ∨ v 44 ∨ v 194 ∨ ¬ v 240
  c4955 : v 8 ∨ v 122 ∨ v 44 ∨ v 194 ∨ v 60
  c4956 : v 8 ∨ v 122 ∨ v 44 ∨ ¬ v 204 ∨ v 230
  c4957 : v 8 ∨ v 122 ∨ v 44 ∨ ¬ v 204 ∨ ¬ v 240
  c4958 : v 8 ∨ v 122 ∨ v 44 ∨ ¬ v 204 ∨ v 60
  c4959 : v 8 ∨ v 122 ∨ v 44 ∨ v 52 ∨ v 230
  c4960 : v 8 ∨ v 122 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c4961 : v 8 ∨ v 122 ∨ v 44 ∨ v 52 ∨ v 60
  c4964 : v 8 ∨ ¬ v 132 ∨ v 158 ∨ v 194 ∨ v 60
  c4980 : v 8 ∨ ¬ v 132 ∨ v 44 ∨ v 194 ∨ v 230
  c4981 : v 8 ∨ ¬ v 132 ∨ v 44 ∨ v 194 ∨ ¬ v 240
  c4982 : v 8 ∨ ¬ v 132 ∨ v 44 ∨ v 194 ∨ v 60
  c4986 : v 8 ∨ ¬ v 132 ∨ v 44 ∨ v 52 ∨ v 230
  c4987 : v 8 ∨ ¬ v 132 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c4988 : v 8 ∨ ¬ v 132 ∨ v 44 ∨ v 52 ∨ v 60
  c4989 : v 8 ∨ v 36 ∨ v 158 ∨ v 194 ∨ v 230
  c4990 : v 8 ∨ v 36 ∨ v 158 ∨ v 194 ∨ ¬ v 240

structure Input39 (v : Nat → Prop) : Prop where
  c4991 : v 8 ∨ v 36 ∨ v 158 ∨ v 194 ∨ v 60
  c4992 : v 8 ∨ v 36 ∨ v 158 ∨ ¬ v 204 ∨ v 230
  c4993 : v 8 ∨ v 36 ∨ v 158 ∨ ¬ v 204 ∨ ¬ v 240
  c4994 : v 8 ∨ v 36 ∨ v 158 ∨ ¬ v 204 ∨ v 60
  c4995 : v 8 ∨ v 36 ∨ v 158 ∨ v 52 ∨ v 230
  c4996 : v 8 ∨ v 36 ∨ v 158 ∨ v 52 ∨ ¬ v 240
  c4997 : v 8 ∨ v 36 ∨ v 158 ∨ v 52 ∨ v 60
  c4998 : v 8 ∨ v 36 ∨ ¬ v 168 ∨ v 194 ∨ v 230
  c4999 : v 8 ∨ v 36 ∨ ¬ v 168 ∨ v 194 ∨ ¬ v 240
  c5000 : v 8 ∨ v 36 ∨ ¬ v 168 ∨ v 194 ∨ v 60
  c5001 : v 8 ∨ v 36 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 230
  c5004 : v 8 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ v 230
  c5006 : v 8 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ v 60
  c5007 : v 8 ∨ v 36 ∨ v 44 ∨ v 194 ∨ v 230
  c5008 : v 8 ∨ v 36 ∨ v 44 ∨ v 194 ∨ ¬ v 240
  c5009 : v 8 ∨ v 36 ∨ v 44 ∨ v 194 ∨ v 60
  c5010 : v 8 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ v 230
  c5011 : v 8 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ ¬ v 240
  c5012 : v 8 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ v 60
  c5013 : v 8 ∨ v 36 ∨ v 44 ∨ v 52 ∨ v 230
  c5014 : v 8 ∨ v 36 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c5015 : v 8 ∨ v 36 ∨ v 44 ∨ v 52 ∨ v 60
  c5016 : v 20 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c5017 : v 20 ∨ v 127 ∨ v 163 ∨ v 199 ∨ ¬ v 240
  c5019 : v 20 ∨ v 127 ∨ v 163 ∨ ¬ v 204 ∨ v 235
  c5020 : v 20 ∨ v 127 ∨ v 163 ∨ ¬ v 204 ∨ ¬ v 240
  c5021 : v 20 ∨ v 127 ∨ v 163 ∨ ¬ v 204 ∨ v 60
  c5022 : v 20 ∨ v 127 ∨ v 163 ∨ v 52 ∨ v 235
  c5023 : v 20 ∨ v 127 ∨ v 163 ∨ v 52 ∨ ¬ v 240
  c5024 : v 20 ∨ v 127 ∨ v 163 ∨ v 52 ∨ v 60
  c5025 : v 20 ∨ v 127 ∨ ¬ v 168 ∨ v 199 ∨ v 235
  c5026 : v 20 ∨ v 127 ∨ ¬ v 168 ∨ v 199 ∨ ¬ v 240
  c5028 : v 20 ∨ v 127 ∨ ¬ v 168 ∨ ¬ v 204 ∨ v 235
  c5029 : v 20 ∨ v 127 ∨ ¬ v 168 ∨ ¬ v 204 ∨ ¬ v 240
  c5031 : v 20 ∨ v 127 ∨ ¬ v 168 ∨ v 52 ∨ v 235
  c5033 : v 20 ∨ v 127 ∨ ¬ v 168 ∨ v 52 ∨ v 60
  c5034 : v 20 ∨ v 127 ∨ v 44 ∨ v 199 ∨ v 235
  c5035 : v 20 ∨ v 127 ∨ v 44 ∨ v 199 ∨ ¬ v 240
  c5036 : v 20 ∨ v 127 ∨ v 44 ∨ v 199 ∨ v 60
  c5037 : v 20 ∨ v 127 ∨ v 44 ∨ ¬ v 204 ∨ v 235
  c5038 : v 20 ∨ v 127 ∨ v 44 ∨ ¬ v 204 ∨ ¬ v 240
  c5039 : v 20 ∨ v 127 ∨ v 44 ∨ ¬ v 204 ∨ v 60
  c5040 : v 20 ∨ v 127 ∨ v 44 ∨ v 52 ∨ v 235
  c5041 : v 20 ∨ v 127 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c5042 : v 20 ∨ v 127 ∨ v 44 ∨ v 52 ∨ v 60
  c5043 : v 20 ∨ ¬ v 132 ∨ v 163 ∨ v 199 ∨ v 235
  c5044 : v 20 ∨ ¬ v 132 ∨ v 163 ∨ v 199 ∨ ¬ v 240
  c5051 : v 20 ∨ ¬ v 132 ∨ v 163 ∨ v 52 ∨ v 60
  c5061 : v 20 ∨ ¬ v 132 ∨ v 44 ∨ v 199 ∨ v 235
  c5062 : v 20 ∨ ¬ v 132 ∨ v 44 ∨ v 199 ∨ ¬ v 240
  c5063 : v 20 ∨ ¬ v 132 ∨ v 44 ∨ v 199 ∨ v 60
  c5064 : v 20 ∨ ¬ v 132 ∨ v 44 ∨ ¬ v 204 ∨ v 235
  c5067 : v 20 ∨ ¬ v 132 ∨ v 44 ∨ v 52 ∨ v 235
  c5068 : v 20 ∨ ¬ v 132 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c5070 : v 20 ∨ v 36 ∨ v 163 ∨ v 199 ∨ v 235
  c5071 : v 20 ∨ v 36 ∨ v 163 ∨ v 199 ∨ ¬ v 240
  c5072 : v 20 ∨ v 36 ∨ v 163 ∨ v 199 ∨ v 60
  c5074 : v 20 ∨ v 36 ∨ v 163 ∨ ¬ v 204 ∨ ¬ v 240
  c5076 : v 20 ∨ v 36 ∨ v 163 ∨ v 52 ∨ v 235
  c5077 : v 20 ∨ v 36 ∨ v 163 ∨ v 52 ∨ ¬ v 240
  c5078 : v 20 ∨ v 36 ∨ v 163 ∨ v 52 ∨ v 60
  c5079 : v 20 ∨ v 36 ∨ ¬ v 168 ∨ v 199 ∨ v 235
  c5080 : v 20 ∨ v 36 ∨ ¬ v 168 ∨ v 199 ∨ ¬ v 240
  c5085 : v 20 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ v 235
  c5087 : v 20 ∨ v 36 ∨ ¬ v 168 ∨ v 52 ∨ v 60
  c5088 : v 20 ∨ v 36 ∨ v 44 ∨ v 199 ∨ v 235
  c5089 : v 20 ∨ v 36 ∨ v 44 ∨ v 199 ∨ ¬ v 240
  c5090 : v 20 ∨ v 36 ∨ v 44 ∨ v 199 ∨ v 60
  c5091 : v 20 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ v 235
  c5092 : v 20 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ ¬ v 240
  c5093 : v 20 ∨ v 36 ∨ v 44 ∨ ¬ v 204 ∨ v 60
  c5094 : v 20 ∨ v 36 ∨ v 44 ∨ v 52 ∨ v 235
  c5095 : v 20 ∨ v 36 ∨ v 44 ∨ v 52 ∨ ¬ v 240
  c5096 : v 20 ∨ v 36 ∨ v 44 ∨ v 52 ∨ v 60
  c5097 : v 136 ∨ v 172 ∨ v 208 ∨ v 244
  c5152 : v 9 ∨ v 37 ∨ v 153 ∨ v 189 ∨ v 225
  c5153 : v 9 ∨ v 37 ∨ v 153 ∨ v 189 ∨ ¬ v 244
  c5154 : v 9 ∨ v 37 ∨ v 153 ∨ v 189 ∨ v 61
  c5155 : v 9 ∨ v 37 ∨ v 153 ∨ ¬ v 208 ∨ v 225
  c5156 : v 9 ∨ v 37 ∨ v 153 ∨ ¬ v 208 ∨ ¬ v 244

structure Input40 (v : Nat → Prop) : Prop where
  c5157 : v 9 ∨ v 37 ∨ v 153 ∨ ¬ v 208 ∨ v 61
  c5158 : v 9 ∨ v 37 ∨ v 153 ∨ v 53 ∨ v 225
  c5159 : v 9 ∨ v 37 ∨ v 153 ∨ v 53 ∨ ¬ v 244
  c5160 : v 9 ∨ v 37 ∨ v 153 ∨ v 53 ∨ v 61
  c5161 : v 9 ∨ v 37 ∨ ¬ v 172 ∨ v 189 ∨ v 225
  c5163 : v 9 ∨ v 37 ∨ ¬ v 172 ∨ v 189 ∨ v 61
  c5167 : v 9 ∨ v 37 ∨ ¬ v 172 ∨ v 53 ∨ v 225
  c5169 : v 9 ∨ v 37 ∨ ¬ v 172 ∨ v 53 ∨ v 61
  c5170 : v 9 ∨ v 37 ∨ v 45 ∨ v 189 ∨ v 225
  c5171 : v 9 ∨ v 37 ∨ v 45 ∨ v 189 ∨ ¬ v 244
  c5172 : v 9 ∨ v 37 ∨ v 45 ∨ v 189 ∨ v 61
  c5173 : v 9 ∨ v 37 ∨ v 45 ∨ ¬ v 208 ∨ v 225
  c5175 : v 9 ∨ v 37 ∨ v 45 ∨ ¬ v 208 ∨ v 61
  c5176 : v 9 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 225
  c5177 : v 9 ∨ v 37 ∨ v 45 ∨ v 53 ∨ ¬ v 244
  c5178 : v 9 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 61
  c5181 : v 10 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 61
  c5182 : v 10 ∨ v 122 ∨ v 158 ∨ ¬ v 208 ∨ v 230
  c5185 : v 10 ∨ v 122 ∨ v 158 ∨ v 53 ∨ v 230
  c5188 : v 10 ∨ v 122 ∨ ¬ v 172 ∨ v 194 ∨ v 230
  c5197 : v 10 ∨ v 122 ∨ v 45 ∨ v 194 ∨ v 230
  c5198 : v 10 ∨ v 122 ∨ v 45 ∨ v 194 ∨ ¬ v 244
  c5199 : v 10 ∨ v 122 ∨ v 45 ∨ v 194 ∨ v 61
  c5200 : v 10 ∨ v 122 ∨ v 45 ∨ ¬ v 208 ∨ v 230
  c5201 : v 10 ∨ v 122 ∨ v 45 ∨ ¬ v 208 ∨ ¬ v 244
  c5202 : v 10 ∨ v 122 ∨ v 45 ∨ ¬ v 208 ∨ v 61
  c5203 : v 10 ∨ v 122 ∨ v 45 ∨ v 53 ∨ v 230
  c5204 : v 10 ∨ v 122 ∨ v 45 ∨ v 53 ∨ ¬ v 244
  c5205 : v 10 ∨ v 122 ∨ v 45 ∨ v 53 ∨ v 61
  c5206 : v 10 ∨ ¬ v 136 ∨ v 158 ∨ v 194 ∨ v 230
  c5224 : v 10 ∨ ¬ v 136 ∨ v 45 ∨ v 194 ∨ v 230
  c5226 : v 10 ∨ ¬ v 136 ∨ v 45 ∨ v 194 ∨ v 61
  c5230 : v 10 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ v 230
  c5232 : v 10 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ v 61
  c5233 : v 10 ∨ v 37 ∨ v 158 ∨ v 194 ∨ v 230
  c5234 : v 10 ∨ v 37 ∨ v 158 ∨ v 194 ∨ ¬ v 244
  c5235 : v 10 ∨ v 37 ∨ v 158 ∨ v 194 ∨ v 61
  c5236 : v 10 ∨ v 37 ∨ v 158 ∨ ¬ v 208 ∨ v 230
  c5238 : v 10 ∨ v 37 ∨ v 158 ∨ ¬ v 208 ∨ v 61
  c5239 : v 10 ∨ v 37 ∨ v 158 ∨ v 53 ∨ v 230
  c5241 : v 10 ∨ v 37 ∨ v 158 ∨ v 53 ∨ v 61
  c5242 : v 10 ∨ v 37 ∨ ¬ v 172 ∨ v 194 ∨ v 230
  c5251 : v 10 ∨ v 37 ∨ v 45 ∨ v 194 ∨ v 230
  c5252 : v 10 ∨ v 37 ∨ v 45 ∨ v 194 ∨ ¬ v 244
  c5253 : v 10 ∨ v 37 ∨ v 45 ∨ v 194 ∨ v 61
  c5257 : v 10 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 230
  c5259 : v 10 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 61
  c5260 : v 21 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c5261 : v 21 ∨ v 127 ∨ v 163 ∨ v 199 ∨ ¬ v 244
  c5263 : v 21 ∨ v 127 ∨ v 163 ∨ ¬ v 208 ∨ v 235
  c5264 : v 21 ∨ v 127 ∨ v 163 ∨ ¬ v 208 ∨ ¬ v 244
  c5265 : v 21 ∨ v 127 ∨ v 163 ∨ ¬ v 208 ∨ v 61
  c5266 : v 21 ∨ v 127 ∨ v 163 ∨ v 53 ∨ v 235
  c5267 : v 21 ∨ v 127 ∨ v 163 ∨ v 53 ∨ ¬ v 244
  c5268 : v 21 ∨ v 127 ∨ v 163 ∨ v 53 ∨ v 61
  c5269 : v 21 ∨ v 127 ∨ ¬ v 172 ∨ v 199 ∨ v 235
  c5272 : v 21 ∨ v 127 ∨ ¬ v 172 ∨ ¬ v 208 ∨ v 235
  c5275 : v 21 ∨ v 127 ∨ ¬ v 172 ∨ v 53 ∨ v 235
  c5278 : v 21 ∨ v 127 ∨ v 45 ∨ v 199 ∨ v 235
  c5280 : v 21 ∨ v 127 ∨ v 45 ∨ v 199 ∨ v 61
  c5281 : v 21 ∨ v 127 ∨ v 45 ∨ ¬ v 208 ∨ v 235
  c5283 : v 21 ∨ v 127 ∨ v 45 ∨ ¬ v 208 ∨ v 61
  c5284 : v 21 ∨ v 127 ∨ v 45 ∨ v 53 ∨ v 235
  c5285 : v 21 ∨ v 127 ∨ v 45 ∨ v 53 ∨ ¬ v 244
  c5286 : v 21 ∨ v 127 ∨ v 45 ∨ v 53 ∨ v 61
  c5290 : v 21 ∨ ¬ v 136 ∨ v 163 ∨ ¬ v 208 ∨ v 235
  c5293 : v 21 ∨ ¬ v 136 ∨ v 163 ∨ v 53 ∨ v 235
  c5295 : v 21 ∨ ¬ v 136 ∨ v 163 ∨ v 53 ∨ v 61
  c5305 : v 21 ∨ ¬ v 136 ∨ v 45 ∨ v 199 ∨ v 235
  c5307 : v 21 ∨ ¬ v 136 ∨ v 45 ∨ v 199 ∨ v 61
  c5308 : v 21 ∨ ¬ v 136 ∨ v 45 ∨ ¬ v 208 ∨ v 235
  c5311 : v 21 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ v 235
  c5312 : v 21 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ ¬ v 244
  c5313 : v 21 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ v 61
  c5314 : v 21 ∨ v 37 ∨ v 163 ∨ v 199 ∨ v 235
  c5315 : v 21 ∨ v 37 ∨ v 163 ∨ v 199 ∨ ¬ v 244
  c5316 : v 21 ∨ v 37 ∨ v 163 ∨ v 199 ∨ v 61
  c5317 : v 21 ∨ v 37 ∨ v 163 ∨ ¬ v 208 ∨ v 235
  c5318 : v 21 ∨ v 37 ∨ v 163 ∨ ¬ v 208 ∨ ¬ v 244
  c5319 : v 21 ∨ v 37 ∨ v 163 ∨ ¬ v 208 ∨ v 61

structure Input41 (v : Nat → Prop) : Prop where
  c5320 : v 21 ∨ v 37 ∨ v 163 ∨ v 53 ∨ v 235
  c5321 : v 21 ∨ v 37 ∨ v 163 ∨ v 53 ∨ ¬ v 244
  c5322 : v 21 ∨ v 37 ∨ v 163 ∨ v 53 ∨ v 61
  c5323 : v 21 ∨ v 37 ∨ ¬ v 172 ∨ v 199 ∨ v 235
  c5329 : v 21 ∨ v 37 ∨ ¬ v 172 ∨ v 53 ∨ v 235
  c5332 : v 21 ∨ v 37 ∨ v 45 ∨ v 199 ∨ v 235
  c5334 : v 21 ∨ v 37 ∨ v 45 ∨ v 199 ∨ v 61
  c5335 : v 21 ∨ v 37 ∨ v 45 ∨ ¬ v 208 ∨ v 235
  c5337 : v 21 ∨ v 37 ∨ v 45 ∨ ¬ v 208 ∨ v 61
  c5338 : v 21 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 235
  c5339 : v 21 ∨ v 37 ∨ v 45 ∨ v 53 ∨ ¬ v 244
  c5340 : v 21 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 61
  c5341 : v 29 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 240
  c5342 : v 29 ∨ v 132 ∨ v 168 ∨ v 204 ∨ ¬ v 244
  c5343 : v 29 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 61
  c5344 : v 29 ∨ v 132 ∨ v 168 ∨ ¬ v 208 ∨ v 240
  c5347 : v 29 ∨ v 132 ∨ v 168 ∨ v 53 ∨ v 240
  c5348 : v 29 ∨ v 132 ∨ v 168 ∨ v 53 ∨ ¬ v 244
  c5349 : v 29 ∨ v 132 ∨ v 168 ∨ v 53 ∨ v 61
  c5350 : v 29 ∨ v 132 ∨ ¬ v 172 ∨ v 204 ∨ v 240
  c5352 : v 29 ∨ v 132 ∨ ¬ v 172 ∨ v 204 ∨ v 61
  c5356 : v 29 ∨ v 132 ∨ ¬ v 172 ∨ v 53 ∨ v 240
  c5359 : v 29 ∨ v 132 ∨ v 45 ∨ v 204 ∨ v 240
  c5361 : v 29 ∨ v 132 ∨ v 45 ∨ v 204 ∨ v 61
  c5364 : v 29 ∨ v 132 ∨ v 45 ∨ ¬ v 208 ∨ v 61
  c5365 : v 29 ∨ v 132 ∨ v 45 ∨ v 53 ∨ v 240
  c5367 : v 29 ∨ v 132 ∨ v 45 ∨ v 53 ∨ v 61
  c5368 : v 29 ∨ ¬ v 136 ∨ v 168 ∨ v 204 ∨ v 240
  c5374 : v 29 ∨ ¬ v 136 ∨ v 168 ∨ v 53 ∨ v 240
  c5376 : v 29 ∨ ¬ v 136 ∨ v 168 ∨ v 53 ∨ v 61
  c5388 : v 29 ∨ ¬ v 136 ∨ v 45 ∨ v 204 ∨ v 61
  c5392 : v 29 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ v 240
  c5394 : v 29 ∨ ¬ v 136 ∨ v 45 ∨ v 53 ∨ v 61
  c5395 : v 29 ∨ v 37 ∨ v 168 ∨ v 204 ∨ v 240
  c5396 : v 29 ∨ v 37 ∨ v 168 ∨ v 204 ∨ ¬ v 244
  c5397 : v 29 ∨ v 37 ∨ v 168 ∨ v 204 ∨ v 61
  c5398 : v 29 ∨ v 37 ∨ v 168 ∨ ¬ v 208 ∨ v 240
  c5400 : v 29 ∨ v 37 ∨ v 168 ∨ ¬ v 208 ∨ v 61
  c5401 : v 29 ∨ v 37 ∨ v 168 ∨ v 53 ∨ v 240
  c5403 : v 29 ∨ v 37 ∨ v 168 ∨ v 53 ∨ v 61
  c5406 : v 29 ∨ v 37 ∨ ¬ v 172 ∨ v 204 ∨ v 61
  c5410 : v 29 ∨ v 37 ∨ ¬ v 172 ∨ v 53 ∨ v 240
  c5413 : v 29 ∨ v 37 ∨ v 45 ∨ v 204 ∨ v 240
  c5415 : v 29 ∨ v 37 ∨ v 45 ∨ v 204 ∨ v 61
  c5419 : v 29 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 240
  c5420 : v 29 ∨ v 37 ∨ v 45 ∨ v 53 ∨ ¬ v 244
  c5421 : v 29 ∨ v 37 ∨ v 45 ∨ v 53 ∨ v 61
  c5422 : v 140 ∨ v 176 ∨ v 212 ∨ v 248
  c5477 : v 11 ∨ v 38 ∨ v 153 ∨ v 189 ∨ v 225
  c5478 : v 11 ∨ v 38 ∨ v 153 ∨ v 189 ∨ ¬ v 248
  c5479 : v 11 ∨ v 38 ∨ v 153 ∨ v 189 ∨ v 62
  c5480 : v 11 ∨ v 38 ∨ v 153 ∨ ¬ v 212 ∨ v 225
  c5482 : v 11 ∨ v 38 ∨ v 153 ∨ ¬ v 212 ∨ v 62
  c5483 : v 11 ∨ v 38 ∨ v 153 ∨ v 54 ∨ v 225
  c5484 : v 11 ∨ v 38 ∨ v 153 ∨ v 54 ∨ ¬ v 248
  c5485 : v 11 ∨ v 38 ∨ v 153 ∨ v 54 ∨ v 62
  c5486 : v 11 ∨ v 38 ∨ ¬ v 176 ∨ v 189 ∨ v 225
  c5488 : v 11 ∨ v 38 ∨ ¬ v 176 ∨ v 189 ∨ v 62
  c5494 : v 11 ∨ v 38 ∨ ¬ v 176 ∨ v 54 ∨ v 62
  c5495 : v 11 ∨ v 38 ∨ v 46 ∨ v 189 ∨ v 225
  c5496 : v 11 ∨ v 38 ∨ v 46 ∨ v 189 ∨ ¬ v 248
  c5497 : v 11 ∨ v 38 ∨ v 46 ∨ v 189 ∨ v 62
  c5500 : v 11 ∨ v 38 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5504 : v 12 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 230
  c5506 : v 12 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 62
  c5507 : v 12 ∨ v 122 ∨ v 158 ∨ ¬ v 212 ∨ v 230
  c5510 : v 12 ∨ v 122 ∨ v 158 ∨ v 54 ∨ v 230
  c5513 : v 12 ∨ v 122 ∨ ¬ v 176 ∨ v 194 ∨ v 230
  c5522 : v 12 ∨ v 122 ∨ v 46 ∨ v 194 ∨ v 230
  c5523 : v 12 ∨ v 122 ∨ v 46 ∨ v 194 ∨ ¬ v 248
  c5524 : v 12 ∨ v 122 ∨ v 46 ∨ v 194 ∨ v 62
  c5525 : v 12 ∨ v 122 ∨ v 46 ∨ ¬ v 212 ∨ v 230
  c5527 : v 12 ∨ v 122 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5528 : v 12 ∨ v 122 ∨ v 46 ∨ v 54 ∨ v 230
  c5529 : v 12 ∨ v 122 ∨ v 46 ∨ v 54 ∨ ¬ v 248
  c5530 : v 12 ∨ v 122 ∨ v 46 ∨ v 54 ∨ v 62
  c5551 : v 12 ∨ ¬ v 140 ∨ v 46 ∨ v 194 ∨ v 62
  c5555 : v 12 ∨ ¬ v 140 ∨ v 46 ∨ v 54 ∨ v 230
  c5558 : v 12 ∨ v 38 ∨ v 158 ∨ v 194 ∨ v 230
  c5560 : v 12 ∨ v 38 ∨ v 158 ∨ v 194 ∨ v 62

structure Input42 (v : Nat → Prop) : Prop where
  c5563 : v 12 ∨ v 38 ∨ v 158 ∨ ¬ v 212 ∨ v 62
  c5564 : v 12 ∨ v 38 ∨ v 158 ∨ v 54 ∨ v 230
  c5566 : v 12 ∨ v 38 ∨ v 158 ∨ v 54 ∨ v 62
  c5575 : v 12 ∨ v 38 ∨ ¬ v 176 ∨ v 54 ∨ v 62
  c5576 : v 12 ∨ v 38 ∨ v 46 ∨ v 194 ∨ v 230
  c5577 : v 12 ∨ v 38 ∨ v 46 ∨ v 194 ∨ ¬ v 248
  c5578 : v 12 ∨ v 38 ∨ v 46 ∨ v 194 ∨ v 62
  c5579 : v 12 ∨ v 38 ∨ v 46 ∨ ¬ v 212 ∨ v 230
  c5581 : v 12 ∨ v 38 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5582 : v 12 ∨ v 38 ∨ v 46 ∨ v 54 ∨ v 230
  c5583 : v 12 ∨ v 38 ∨ v 46 ∨ v 54 ∨ ¬ v 248
  c5584 : v 12 ∨ v 38 ∨ v 46 ∨ v 54 ∨ v 62
  c5585 : v 22 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c5587 : v 22 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 62
  c5588 : v 22 ∨ v 127 ∨ v 163 ∨ ¬ v 212 ∨ v 235
  c5590 : v 22 ∨ v 127 ∨ v 163 ∨ ¬ v 212 ∨ v 62
  c5591 : v 22 ∨ v 127 ∨ v 163 ∨ v 54 ∨ v 235
  c5592 : v 22 ∨ v 127 ∨ v 163 ∨ v 54 ∨ ¬ v 248
  c5593 : v 22 ∨ v 127 ∨ v 163 ∨ v 54 ∨ v 62
  c5594 : v 22 ∨ v 127 ∨ ¬ v 176 ∨ v 199 ∨ v 235
  c5596 : v 22 ∨ v 127 ∨ ¬ v 176 ∨ v 199 ∨ v 62
  c5597 : v 22 ∨ v 127 ∨ ¬ v 176 ∨ ¬ v 212 ∨ v 235
  c5602 : v 22 ∨ v 127 ∨ ¬ v 176 ∨ v 54 ∨ v 62
  c5603 : v 22 ∨ v 127 ∨ v 46 ∨ v 199 ∨ v 235
  c5604 : v 22 ∨ v 127 ∨ v 46 ∨ v 199 ∨ ¬ v 248
  c5605 : v 22 ∨ v 127 ∨ v 46 ∨ v 199 ∨ v 62
  c5606 : v 22 ∨ v 127 ∨ v 46 ∨ ¬ v 212 ∨ v 235
  c5608 : v 22 ∨ v 127 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5609 : v 22 ∨ v 127 ∨ v 46 ∨ v 54 ∨ v 235
  c5610 : v 22 ∨ v 127 ∨ v 46 ∨ v 54 ∨ ¬ v 248
  c5611 : v 22 ∨ v 127 ∨ v 46 ∨ v 54 ∨ v 62
  c5612 : v 22 ∨ ¬ v 140 ∨ v 163 ∨ v 199 ∨ v 235
  c5620 : v 22 ∨ ¬ v 140 ∨ v 163 ∨ v 54 ∨ v 62
  c5630 : v 22 ∨ ¬ v 140 ∨ v 46 ∨ v 199 ∨ v 235
  c5639 : v 22 ∨ v 38 ∨ v 163 ∨ v 199 ∨ v 235
  c5640 : v 22 ∨ v 38 ∨ v 163 ∨ v 199 ∨ ¬ v 248
  c5641 : v 22 ∨ v 38 ∨ v 163 ∨ v 199 ∨ v 62
  c5642 : v 22 ∨ v 38 ∨ v 163 ∨ ¬ v 212 ∨ v 235
  c5644 : v 22 ∨ v 38 ∨ v 163 ∨ ¬ v 212 ∨ v 62
  c5645 : v 22 ∨ v 38 ∨ v 163 ∨ v 54 ∨ v 235
  c5646 : v 22 ∨ v 38 ∨ v 163 ∨ v 54 ∨ ¬ v 248
  c5647 : v 22 ∨ v 38 ∨ v 163 ∨ v 54 ∨ v 62
  c5648 : v 22 ∨ v 38 ∨ ¬ v 176 ∨ v 199 ∨ v 235
  c5650 : v 22 ∨ v 38 ∨ ¬ v 176 ∨ v 199 ∨ v 62
  c5654 : v 22 ∨ v 38 ∨ ¬ v 176 ∨ v 54 ∨ v 235
  c5657 : v 22 ∨ v 38 ∨ v 46 ∨ v 199 ∨ v 235
  c5659 : v 22 ∨ v 38 ∨ v 46 ∨ v 199 ∨ v 62
  c5660 : v 22 ∨ v 38 ∨ v 46 ∨ ¬ v 212 ∨ v 235
  c5662 : v 22 ∨ v 38 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5664 : v 22 ∨ v 38 ∨ v 46 ∨ v 54 ∨ ¬ v 248
  c5665 : v 22 ∨ v 38 ∨ v 46 ∨ v 54 ∨ v 62
  c5667 : v 30 ∨ v 132 ∨ v 168 ∨ v 204 ∨ ¬ v 248
  c5668 : v 30 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 62
  c5669 : v 30 ∨ v 132 ∨ v 168 ∨ ¬ v 212 ∨ v 240
  c5672 : v 30 ∨ v 132 ∨ v 168 ∨ v 54 ∨ v 240
  c5673 : v 30 ∨ v 132 ∨ v 168 ∨ v 54 ∨ ¬ v 248
  c5674 : v 30 ∨ v 132 ∨ v 168 ∨ v 54 ∨ v 62
  c5675 : v 30 ∨ v 132 ∨ ¬ v 176 ∨ v 204 ∨ v 240
  c5677 : v 30 ∨ v 132 ∨ ¬ v 176 ∨ v 204 ∨ v 62
  c5684 : v 30 ∨ v 132 ∨ v 46 ∨ v 204 ∨ v 240
  c5685 : v 30 ∨ v 132 ∨ v 46 ∨ v 204 ∨ ¬ v 248
  c5686 : v 30 ∨ v 132 ∨ v 46 ∨ v 204 ∨ v 62
  c5687 : v 30 ∨ v 132 ∨ v 46 ∨ ¬ v 212 ∨ v 240
  c5689 : v 30 ∨ v 132 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5690 : v 30 ∨ v 132 ∨ v 46 ∨ v 54 ∨ v 240
  c5691 : v 30 ∨ v 132 ∨ v 46 ∨ v 54 ∨ ¬ v 248
  c5692 : v 30 ∨ v 132 ∨ v 46 ∨ v 54 ∨ v 62
  c5720 : v 30 ∨ v 38 ∨ v 168 ∨ v 204 ∨ v 240
  c5722 : v 30 ∨ v 38 ∨ v 168 ∨ v 204 ∨ v 62
  c5725 : v 30 ∨ v 38 ∨ v 168 ∨ ¬ v 212 ∨ v 62
  c5737 : v 30 ∨ v 38 ∨ ¬ v 176 ∨ v 54 ∨ v 62
  c5738 : v 30 ∨ v 38 ∨ v 46 ∨ v 204 ∨ v 240
  c5740 : v 30 ∨ v 38 ∨ v 46 ∨ v 204 ∨ v 62
  c5743 : v 30 ∨ v 38 ∨ v 46 ∨ ¬ v 212 ∨ v 62
  c5745 : v 30 ∨ v 38 ∨ v 46 ∨ v 54 ∨ ¬ v 248
  c5746 : v 30 ∨ v 38 ∨ v 46 ∨ v 54 ∨ v 62
  c5747 : v 144 ∨ v 180 ∨ v 216 ∨ v 252
  c5802 : v 13 ∨ v 39 ∨ v 153 ∨ v 189 ∨ v 225
  c5803 : v 13 ∨ v 39 ∨ v 153 ∨ v 189 ∨ ¬ v 252
  c5804 : v 13 ∨ v 39 ∨ v 153 ∨ v 189 ∨ v 63

structure Input43 (v : Nat → Prop) : Prop where
  c5805 : v 13 ∨ v 39 ∨ v 153 ∨ ¬ v 216 ∨ v 225
  c5808 : v 13 ∨ v 39 ∨ v 153 ∨ v 55 ∨ v 225
  c5810 : v 13 ∨ v 39 ∨ v 153 ∨ v 55 ∨ v 63
  c5811 : v 13 ∨ v 39 ∨ ¬ v 180 ∨ v 189 ∨ v 225
  c5813 : v 13 ∨ v 39 ∨ ¬ v 180 ∨ v 189 ∨ v 63
  c5820 : v 13 ∨ v 39 ∨ v 47 ∨ v 189 ∨ v 225
  c5821 : v 13 ∨ v 39 ∨ v 47 ∨ v 189 ∨ ¬ v 252
  c5822 : v 13 ∨ v 39 ∨ v 47 ∨ v 189 ∨ v 63
  c5825 : v 13 ∨ v 39 ∨ v 47 ∨ ¬ v 216 ∨ v 63
  c5826 : v 13 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 225
  c5828 : v 13 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 63
  c5829 : v 14 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 230
  c5831 : v 14 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 63
  c5847 : v 14 ∨ v 122 ∨ v 47 ∨ v 194 ∨ v 230
  c5848 : v 14 ∨ v 122 ∨ v 47 ∨ v 194 ∨ ¬ v 252
  c5849 : v 14 ∨ v 122 ∨ v 47 ∨ v 194 ∨ v 63
  c5850 : v 14 ∨ v 122 ∨ v 47 ∨ ¬ v 216 ∨ v 230
  c5852 : v 14 ∨ v 122 ∨ v 47 ∨ ¬ v 216 ∨ v 63
  c5853 : v 14 ∨ v 122 ∨ v 47 ∨ v 55 ∨ v 230
  c5854 : v 14 ∨ v 122 ∨ v 47 ∨ v 55 ∨ ¬ v 252
  c5855 : v 14 ∨ v 122 ∨ v 47 ∨ v 55 ∨ v 63
  c5856 : v 14 ∨ ¬ v 144 ∨ v 158 ∨ v 194 ∨ v 230
  c5874 : v 14 ∨ ¬ v 144 ∨ v 47 ∨ v 194 ∨ v 230
  c5876 : v 14 ∨ ¬ v 144 ∨ v 47 ∨ v 194 ∨ v 63
  c5881 : v 14 ∨ ¬ v 144 ∨ v 47 ∨ v 55 ∨ ¬ v 252
  c5882 : v 14 ∨ ¬ v 144 ∨ v 47 ∨ v 55 ∨ v 63
  c5883 : v 14 ∨ v 39 ∨ v 158 ∨ v 194 ∨ v 230
  c5885 : v 14 ∨ v 39 ∨ v 158 ∨ v 194 ∨ v 63
  c5888 : v 14 ∨ v 39 ∨ v 158 ∨ ¬ v 216 ∨ v 63
  c5900 : v 14 ∨ v 39 ∨ ¬ v 180 ∨ v 55 ∨ v 63
  c5901 : v 14 ∨ v 39 ∨ v 47 ∨ v 194 ∨ v 230
  c5903 : v 14 ∨ v 39 ∨ v 47 ∨ v 194 ∨ v 63
  c5906 : v 14 ∨ v 39 ∨ v 47 ∨ ¬ v 216 ∨ v 63
  c5907 : v 14 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 230
  c5908 : v 14 ∨ v 39 ∨ v 47 ∨ v 55 ∨ ¬ v 252
  c5909 : v 14 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 63
  c5910 : v 23 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c5912 : v 23 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 63
  c5913 : v 23 ∨ v 127 ∨ v 163 ∨ ¬ v 216 ∨ v 235
  c5915 : v 23 ∨ v 127 ∨ v 163 ∨ ¬ v 216 ∨ v 63
  c5916 : v 23 ∨ v 127 ∨ v 163 ∨ v 55 ∨ v 235
  c5917 : v 23 ∨ v 127 ∨ v 163 ∨ v 55 ∨ ¬ v 252
  c5918 : v 23 ∨ v 127 ∨ v 163 ∨ v 55 ∨ v 63
  c5919 : v 23 ∨ v 127 ∨ ¬ v 180 ∨ v 199 ∨ v 235
  c5921 : v 23 ∨ v 127 ∨ ¬ v 180 ∨ v 199 ∨ v 63
  c5925 : v 23 ∨ v 127 ∨ ¬ v 180 ∨ v 55 ∨ v 235
  c5927 : v 23 ∨ v 127 ∨ ¬ v 180 ∨ v 55 ∨ v 63
  c5928 : v 23 ∨ v 127 ∨ v 47 ∨ v 199 ∨ v 235
  c5929 : v 23 ∨ v 127 ∨ v 47 ∨ v 199 ∨ ¬ v 252
  c5930 : v 23 ∨ v 127 ∨ v 47 ∨ v 199 ∨ v 63
  c5931 : v 23 ∨ v 127 ∨ v 47 ∨ ¬ v 216 ∨ v 235
  c5933 : v 23 ∨ v 127 ∨ v 47 ∨ ¬ v 216 ∨ v 63
  c5934 : v 23 ∨ v 127 ∨ v 47 ∨ v 55 ∨ v 235
  c5936 : v 23 ∨ v 127 ∨ v 47 ∨ v 55 ∨ v 63
  c5943 : v 23 ∨ ¬ v 144 ∨ v 163 ∨ v 55 ∨ v 235
  c5957 : v 23 ∨ ¬ v 144 ∨ v 47 ∨ v 199 ∨ v 63
  c5961 : v 23 ∨ ¬ v 144 ∨ v 47 ∨ v 55 ∨ v 235
  c5964 : v 23 ∨ v 39 ∨ v 163 ∨ v 199 ∨ v 235
  c5965 : v 23 ∨ v 39 ∨ v 163 ∨ v 199 ∨ ¬ v 252
  c5966 : v 23 ∨ v 39 ∨ v 163 ∨ v 199 ∨ v 63
  c5967 : v 23 ∨ v 39 ∨ v 163 ∨ ¬ v 216 ∨ v 235
  c5970 : v 23 ∨ v 39 ∨ v 163 ∨ v 55 ∨ v 235
  c5972 : v 23 ∨ v 39 ∨ v 163 ∨ v 55 ∨ v 63
  c5982 : v 23 ∨ v 39 ∨ v 47 ∨ v 199 ∨ v 235
  c5983 : v 23 ∨ v 39 ∨ v 47 ∨ v 199 ∨ ¬ v 252
  c5984 : v 23 ∨ v 39 ∨ v 47 ∨ v 199 ∨ v 63
  c5991 : v 31 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 240
  c5992 : v 31 ∨ v 132 ∨ v 168 ∨ v 204 ∨ ¬ v 252
  c5993 : v 31 ∨ v 132 ∨ v 168 ∨ v 204 ∨ v 63
  c5997 : v 31 ∨ v 132 ∨ v 168 ∨ v 55 ∨ v 240
  c5998 : v 31 ∨ v 132 ∨ v 168 ∨ v 55 ∨ ¬ v 252
  c5999 : v 31 ∨ v 132 ∨ v 168 ∨ v 55 ∨ v 63
  c6000 : v 31 ∨ v 132 ∨ ¬ v 180 ∨ v 204 ∨ v 240
  c6009 : v 31 ∨ v 132 ∨ v 47 ∨ v 204 ∨ v 240
  c6011 : v 31 ∨ v 132 ∨ v 47 ∨ v 204 ∨ v 63
  c6013 : v 31 ∨ v 132 ∨ v 47 ∨ ¬ v 216 ∨ ¬ v 252
  c6014 : v 31 ∨ v 132 ∨ v 47 ∨ ¬ v 216 ∨ v 63
  c6015 : v 31 ∨ v 132 ∨ v 47 ∨ v 55 ∨ v 240
  c6017 : v 31 ∨ v 132 ∨ v 47 ∨ v 55 ∨ v 63
  c6018 : v 31 ∨ ¬ v 144 ∨ v 168 ∨ v 204 ∨ v 240

structure Input44 (v : Nat → Prop) : Prop where
  c6045 : v 31 ∨ v 39 ∨ v 168 ∨ v 204 ∨ v 240
  c6053 : v 31 ∨ v 39 ∨ v 168 ∨ v 55 ∨ v 63
  c6063 : v 31 ∨ v 39 ∨ v 47 ∨ v 204 ∨ v 240
  c6071 : v 31 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 63
  c6072 : v 148 ∨ v 184 ∨ v 220 ∨ v 256
  c6127 : v 15 ∨ v 40 ∨ v 153 ∨ v 189 ∨ v 225
  c6128 : v 15 ∨ v 40 ∨ v 153 ∨ v 189 ∨ ¬ v 256
  c6129 : v 15 ∨ v 40 ∨ v 153 ∨ v 189 ∨ v 64
  c6130 : v 15 ∨ v 40 ∨ v 153 ∨ ¬ v 220 ∨ v 225
  c6131 : v 15 ∨ v 40 ∨ v 153 ∨ ¬ v 220 ∨ ¬ v 256
  c6132 : v 15 ∨ v 40 ∨ v 153 ∨ ¬ v 220 ∨ v 64
  c6133 : v 15 ∨ v 40 ∨ v 153 ∨ v 56 ∨ v 225
  c6134 : v 15 ∨ v 40 ∨ v 153 ∨ v 56 ∨ ¬ v 256
  c6135 : v 15 ∨ v 40 ∨ v 153 ∨ v 56 ∨ v 64
  c6136 : v 15 ∨ v 40 ∨ ¬ v 184 ∨ v 189 ∨ v 225
  c6138 : v 15 ∨ v 40 ∨ ¬ v 184 ∨ v 189 ∨ v 64
  c6144 : v 15 ∨ v 40 ∨ ¬ v 184 ∨ v 56 ∨ v 64
  c6145 : v 15 ∨ v 40 ∨ v 48 ∨ v 189 ∨ v 225
  c6147 : v 15 ∨ v 40 ∨ v 48 ∨ v 189 ∨ v 64
  c6154 : v 16 ∨ v 122 ∨ v 158 ∨ v 194 ∨ v 230
  c6157 : v 16 ∨ v 122 ∨ v 158 ∨ ¬ v 220 ∨ v 230
  c6163 : v 16 ∨ v 122 ∨ ¬ v 184 ∨ v 194 ∨ v 230
  c6172 : v 16 ∨ v 122 ∨ v 48 ∨ v 194 ∨ v 230
  c6173 : v 16 ∨ v 122 ∨ v 48 ∨ v 194 ∨ ¬ v 256
  c6174 : v 16 ∨ v 122 ∨ v 48 ∨ v 194 ∨ v 64
  c6175 : v 16 ∨ v 122 ∨ v 48 ∨ ¬ v 220 ∨ v 230
  c6177 : v 16 ∨ v 122 ∨ v 48 ∨ ¬ v 220 ∨ v 64
  c6178 : v 16 ∨ v 122 ∨ v 48 ∨ v 56 ∨ v 230
  c6179 : v 16 ∨ v 122 ∨ v 48 ∨ v 56 ∨ ¬ v 256
  c6180 : v 16 ∨ v 122 ∨ v 48 ∨ v 56 ∨ v 64
  c6181 : v 16 ∨ ¬ v 148 ∨ v 158 ∨ v 194 ∨ v 230
  c6183 : v 16 ∨ ¬ v 148 ∨ v 158 ∨ v 194 ∨ v 64
  c6201 : v 16 ∨ ¬ v 148 ∨ v 48 ∨ v 194 ∨ v 64
  c6207 : v 16 ∨ ¬ v 148 ∨ v 48 ∨ v 56 ∨ v 64
  c6208 : v 16 ∨ v 40 ∨ v 158 ∨ v 194 ∨ v 230
  c6210 : v 16 ∨ v 40 ∨ v 158 ∨ v 194 ∨ v 64
  c6211 : v 16 ∨ v 40 ∨ v 158 ∨ ¬ v 220 ∨ v 230
  c6219 : v 16 ∨ v 40 ∨ ¬ v 184 ∨ v 194 ∨ v 64
  c6222 : v 16 ∨ v 40 ∨ ¬ v 184 ∨ ¬ v 220 ∨ v 64
  c6226 : v 16 ∨ v 40 ∨ v 48 ∨ v 194 ∨ v 230
  c6228 : v 16 ∨ v 40 ∨ v 48 ∨ v 194 ∨ v 64
  c6232 : v 16 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 230
  c6234 : v 16 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 64
  c6235 : v 24 ∨ v 127 ∨ v 163 ∨ v 199 ∨ v 235
  c6236 : v 24 ∨ v 127 ∨ v 163 ∨ v 199 ∨ ¬ v 256
  c6238 : v 24 ∨ v 127 ∨ v 163 ∨ ¬ v 220 ∨ v 235
  c6241 : v 24 ∨ v 127 ∨ v 163 ∨ v 56 ∨ v 235
  c6242 : v 24 ∨ v 127 ∨ v 163 ∨ v 56 ∨ ¬ v 256
  c6243 : v 24 ∨ v 127 ∨ v 163 ∨ v 56 ∨ v 64
  c6244 : v 24 ∨ v 127 ∨ ¬ v 184 ∨ v 199 ∨ v 235
  c6246 : v 24 ∨ v 127 ∨ ¬ v 184 ∨ v 199 ∨ v 64
  c6249 : v 24 ∨ v 127 ∨ ¬ v 184 ∨ ¬ v 220 ∨ v 64
  c6250 : v 24 ∨ v 127 ∨ ¬ v 184 ∨ v 56 ∨ v 235
  c6252 : v 24 ∨ v 127 ∨ ¬ v 184 ∨ v 56 ∨ v 64
  c6253 : v 24 ∨ v 127 ∨ v 48 ∨ v 199 ∨ v 235
  c6254 : v 24 ∨ v 127 ∨ v 48 ∨ v 199 ∨ ¬ v 256
  c6255 : v 24 ∨ v 127 ∨ v 48 ∨ v 199 ∨ v 64
  c6256 : v 24 ∨ v 127 ∨ v 48 ∨ ¬ v 220 ∨ v 235
  c6259 : v 24 ∨ v 127 ∨ v 48 ∨ v 56 ∨ v 235
  c6261 : v 24 ∨ v 127 ∨ v 48 ∨ v 56 ∨ v 64
  c6282 : v 24 ∨ ¬ v 148 ∨ v 48 ∨ v 199 ∨ v 64
  c6283 : v 24 ∨ ¬ v 148 ∨ v 48 ∨ ¬ v 220 ∨ v 235
  c6289 : v 24 ∨ v 40 ∨ v 163 ∨ v 199 ∨ v 235
  c6291 : v 24 ∨ v 40 ∨ v 163 ∨ v 199 ∨ v 64
  c6292 : v 24 ∨ v 40 ∨ v 163 ∨ ¬ v 220 ∨ v 235
  c6295 : v 24 ∨ v 40 ∨ v 163 ∨ v 56 ∨ v 235
  c6297 : v 24 ∨ v 40 ∨ v 163 ∨ v 56 ∨ v 64
  c6307 : v 24 ∨ v 40 ∨ v 48 ∨ v 199 ∨ v 235
  c6309 : v 24 ∨ v 40 ∨ v 48 ∨ v 199 ∨ v 64
  c6310 : v 24 ∨ v 40 ∨ v 48 ∨ ¬ v 220 ∨ v 235
  c6312 : v 24 ∨ v 40 ∨ v 48 ∨ ¬ v 220 ∨ v 64
  c6313 : v 24 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 235
  c6314 : v 24 ∨ v 40 ∨ v 48 ∨ v 56 ∨ ¬ v 256
  c6315 : v 24 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 64
  c6322 : v 32 ∨ v 132 ∨ v 168 ∨ v 56 ∨ v 240
  c6323 : v 32 ∨ v 132 ∨ v 168 ∨ v 56 ∨ ¬ v 256
  c6325 : v 32 ∨ v 132 ∨ ¬ v 184 ∨ v 204 ∨ v 240
  c6334 : v 32 ∨ v 132 ∨ v 48 ∨ v 204 ∨ v 240
  c6336 : v 32 ∨ v 132 ∨ v 48 ∨ v 204 ∨ v 64
  c6337 : v 32 ∨ v 132 ∨ v 48 ∨ ¬ v 220 ∨ v 240

structure Input45 (v : Nat → Prop) : Prop where
  c6339 : v 32 ∨ v 132 ∨ v 48 ∨ ¬ v 220 ∨ v 64
  c6340 : v 32 ∨ v 132 ∨ v 48 ∨ v 56 ∨ v 240
  c6370 : v 32 ∨ v 40 ∨ v 168 ∨ v 204 ∨ v 240
  c6376 : v 32 ∨ v 40 ∨ v 168 ∨ v 56 ∨ v 240
  c6384 : v 32 ∨ v 40 ∨ ¬ v 184 ∨ ¬ v 220 ∨ v 64
  c6388 : v 32 ∨ v 40 ∨ v 48 ∨ v 204 ∨ v 240
  c6390 : v 32 ∨ v 40 ∨ v 48 ∨ v 204 ∨ v 64
  c6393 : v 32 ∨ v 40 ∨ v 48 ∨ ¬ v 220 ∨ v 64
  c6396 : v 32 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 64
  c6397 : ¬ v 257 ∨ v 117
  c6398 : ¬ v 257 ∨ ¬ v 122 ∨ v 2
  c6399 : ¬ v 257 ∨ ¬ v 127 ∨ v 5
  c6400 : ¬ v 257 ∨ ¬ v 132 ∨ v 7
  c6401 : ¬ v 257 ∨ ¬ v 136 ∨ v 9
  c6402 : ¬ v 257 ∨ ¬ v 140 ∨ v 11
  c6403 : ¬ v 257 ∨ ¬ v 144 ∨ v 13
  c6404 : ¬ v 257 ∨ ¬ v 148 ∨ v 15
  c6429 : v 257 ∨ v 258 ∨ v 259 ∨ v 260
  c6430 : ¬ v 261 ∨ v 122
  c6431 : ¬ v 261 ∨ ¬ v 117 ∨ v 3
  c6432 : ¬ v 261 ∨ ¬ v 127 ∨ v 6
  c6433 : ¬ v 261 ∨ ¬ v 132 ∨ v 8
  c6434 : ¬ v 261 ∨ ¬ v 136 ∨ v 10
  c6435 : ¬ v 261 ∨ ¬ v 140 ∨ v 12
  c6436 : ¬ v 261 ∨ ¬ v 144 ∨ v 14
  c6437 : ¬ v 261 ∨ ¬ v 148 ∨ v 16
  c6438 : ¬ v 262 ∨ v 158
  c6439 : ¬ v 262 ∨ ¬ v 153 ∨ v 3
  c6440 : ¬ v 262 ∨ ¬ v 163 ∨ v 6
  c6441 : ¬ v 262 ∨ ¬ v 168 ∨ v 8
  c6442 : ¬ v 262 ∨ ¬ v 172 ∨ v 10
  c6443 : ¬ v 262 ∨ ¬ v 176 ∨ v 12
  c6444 : ¬ v 262 ∨ ¬ v 180 ∨ v 14
  c6445 : ¬ v 262 ∨ ¬ v 184 ∨ v 16
  c6462 : v 261 ∨ v 262 ∨ v 263 ∨ v 264
  c6463 : ¬ v 265 ∨ v 127
  c6464 : ¬ v 265 ∨ ¬ v 117 ∨ v 17
  c6465 : ¬ v 265 ∨ ¬ v 122 ∨ v 18
  c6466 : ¬ v 265 ∨ ¬ v 132 ∨ v 20
  c6467 : ¬ v 265 ∨ ¬ v 136 ∨ v 21
  c6468 : ¬ v 265 ∨ ¬ v 140 ∨ v 22
  c6469 : ¬ v 265 ∨ ¬ v 144 ∨ v 23
  c6471 : ¬ v 266 ∨ v 163
  c6472 : ¬ v 266 ∨ ¬ v 153 ∨ v 17
  c6473 : ¬ v 266 ∨ ¬ v 158 ∨ v 18
  c6474 : ¬ v 266 ∨ ¬ v 168 ∨ v 20
  c6475 : ¬ v 266 ∨ ¬ v 172 ∨ v 21
  c6476 : ¬ v 266 ∨ ¬ v 176 ∨ v 22
  c6477 : ¬ v 266 ∨ ¬ v 180 ∨ v 23
  c6478 : ¬ v 266 ∨ ¬ v 184 ∨ v 24
  c6479 : ¬ v 267 ∨ v 199
  c6480 : ¬ v 267 ∨ ¬ v 189 ∨ v 17
  c6481 : ¬ v 267 ∨ ¬ v 194 ∨ v 18
  c6482 : ¬ v 267 ∨ ¬ v 204 ∨ v 20
  c6483 : ¬ v 267 ∨ ¬ v 208 ∨ v 21
  c6484 : ¬ v 267 ∨ ¬ v 212 ∨ v 22
  c6485 : ¬ v 267 ∨ ¬ v 216 ∨ v 23
  c6486 : ¬ v 267 ∨ ¬ v 220 ∨ v 24
  c6495 : v 265 ∨ v 266 ∨ v 267 ∨ v 268
  c6496 : ¬ v 269 ∨ v 132
  c6497 : ¬ v 269 ∨ ¬ v 117 ∨ v 25
  c6498 : ¬ v 269 ∨ ¬ v 122 ∨ v 26
  c6499 : ¬ v 269 ∨ ¬ v 127 ∨ v 27
  c6500 : ¬ v 269 ∨ ¬ v 136 ∨ v 29
  c6501 : ¬ v 269 ∨ ¬ v 140 ∨ v 30
  c6502 : ¬ v 269 ∨ ¬ v 144 ∨ v 31
  c6503 : ¬ v 269 ∨ ¬ v 148 ∨ v 32
  c6504 : ¬ v 270 ∨ v 168
  c6505 : ¬ v 270 ∨ ¬ v 153 ∨ v 25
  c6506 : ¬ v 270 ∨ ¬ v 158 ∨ v 26
  c6507 : ¬ v 270 ∨ ¬ v 163 ∨ v 27
  c6508 : ¬ v 270 ∨ ¬ v 172 ∨ v 29
  c6509 : ¬ v 270 ∨ ¬ v 176 ∨ v 30
  c6510 : ¬ v 270 ∨ ¬ v 180 ∨ v 31
  c6511 : ¬ v 270 ∨ ¬ v 184 ∨ v 32
  c6512 : ¬ v 271 ∨ v 204
  c6513 : ¬ v 271 ∨ ¬ v 189 ∨ v 25
  c6514 : ¬ v 271 ∨ ¬ v 194 ∨ v 26
  c6515 : ¬ v 271 ∨ ¬ v 199 ∨ v 27
  c6516 : ¬ v 271 ∨ ¬ v 208 ∨ v 29

structure Input46 (v : Nat → Prop) : Prop where
  c6517 : ¬ v 271 ∨ ¬ v 212 ∨ v 30
  c6518 : ¬ v 271 ∨ ¬ v 216 ∨ v 31
  c6519 : ¬ v 271 ∨ ¬ v 220 ∨ v 32
  c6520 : ¬ v 272 ∨ v 240
  c6521 : ¬ v 272 ∨ ¬ v 225 ∨ v 25
  c6522 : ¬ v 272 ∨ ¬ v 230 ∨ v 26
  c6523 : ¬ v 272 ∨ ¬ v 235 ∨ v 27
  c6524 : ¬ v 272 ∨ ¬ v 244 ∨ v 29
  c6525 : ¬ v 272 ∨ ¬ v 248 ∨ v 30
  c6526 : ¬ v 272 ∨ ¬ v 252 ∨ v 31
  c6527 : ¬ v 272 ∨ ¬ v 256 ∨ v 32
  c6528 : v 269 ∨ v 270 ∨ v 271 ∨ v 272
  c6529 : ¬ v 273 ∨ v 136
  c6530 : ¬ v 273 ∨ ¬ v 117 ∨ v 1
  c6537 : ¬ v 274 ∨ v 172
  c6538 : ¬ v 274 ∨ ¬ v 153 ∨ v 1
  c6539 : ¬ v 274 ∨ ¬ v 158 ∨ v 2
  c6540 : ¬ v 274 ∨ ¬ v 163 ∨ v 5
  c6541 : ¬ v 274 ∨ ¬ v 168 ∨ v 7
  c6542 : ¬ v 274 ∨ ¬ v 176 ∨ v 11
  c6543 : ¬ v 274 ∨ ¬ v 180 ∨ v 13
  c6544 : ¬ v 274 ∨ ¬ v 184 ∨ v 15
  c6545 : ¬ v 275 ∨ v 208
  c6546 : ¬ v 275 ∨ ¬ v 189 ∨ v 1
  c6547 : ¬ v 275 ∨ ¬ v 194 ∨ v 2
  c6548 : ¬ v 275 ∨ ¬ v 199 ∨ v 5
  c6549 : ¬ v 275 ∨ ¬ v 204 ∨ v 7
  c6550 : ¬ v 275 ∨ ¬ v 212 ∨ v 11
  c6551 : ¬ v 275 ∨ ¬ v 216 ∨ v 13
  c6552 : ¬ v 275 ∨ ¬ v 220 ∨ v 15
  c6553 : ¬ v 276 ∨ v 244
  c6554 : ¬ v 276 ∨ ¬ v 225 ∨ v 1
  c6555 : ¬ v 276 ∨ ¬ v 230 ∨ v 2
  c6556 : ¬ v 276 ∨ ¬ v 235 ∨ v 5
  c6557 : ¬ v 276 ∨ ¬ v 240 ∨ v 7
  c6558 : ¬ v 276 ∨ ¬ v 248 ∨ v 11
  c6559 : ¬ v 276 ∨ ¬ v 252 ∨ v 13
  c6560 : ¬ v 276 ∨ ¬ v 256 ∨ v 15
  c6561 : ¬ v 65 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276
  c6562 : ¬ v 277 ∨ v 136
  c6564 : ¬ v 277 ∨ ¬ v 122 ∨ v 4
  c6565 : ¬ v 277 ∨ ¬ v 127 ∨ v 6
  c6566 : ¬ v 277 ∨ ¬ v 132 ∨ v 8
  c6567 : ¬ v 277 ∨ ¬ v 140 ∨ v 12
  c6570 : ¬ v 278 ∨ v 172
  c6572 : ¬ v 278 ∨ ¬ v 158 ∨ v 4
  c6573 : ¬ v 278 ∨ ¬ v 163 ∨ v 6
  c6574 : ¬ v 278 ∨ ¬ v 168 ∨ v 8
  c6578 : ¬ v 279 ∨ v 208
  c6580 : ¬ v 279 ∨ ¬ v 194 ∨ v 4
  c6581 : ¬ v 279 ∨ ¬ v 199 ∨ v 6
  c6582 : ¬ v 279 ∨ ¬ v 204 ∨ v 8
  c6583 : ¬ v 279 ∨ ¬ v 212 ∨ v 12
  c6584 : ¬ v 279 ∨ ¬ v 216 ∨ v 14
  c6585 : ¬ v 279 ∨ ¬ v 220 ∨ v 16
  c6586 : ¬ v 280 ∨ v 244
  c6588 : ¬ v 280 ∨ ¬ v 230 ∨ v 4
  c6589 : ¬ v 280 ∨ ¬ v 235 ∨ v 6
  c6590 : ¬ v 280 ∨ ¬ v 240 ∨ v 8
  c6591 : ¬ v 280 ∨ ¬ v 248 ∨ v 12
  c6592 : ¬ v 280 ∨ ¬ v 252 ∨ v 14
  c6593 : ¬ v 280 ∨ ¬ v 256 ∨ v 16
  c6594 : ¬ v 69 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280
  c6595 : ¬ v 281 ∨ v 136
  c6596 : ¬ v 281 ∨ ¬ v 117 ∨ v 17
  c6597 : ¬ v 281 ∨ ¬ v 122 ∨ v 18
  c6598 : ¬ v 281 ∨ ¬ v 127 ∨ v 19
  c6599 : ¬ v 281 ∨ ¬ v 132 ∨ v 20
  c6600 : ¬ v 281 ∨ ¬ v 140 ∨ v 22
  c6601 : ¬ v 281 ∨ ¬ v 144 ∨ v 23
  c6602 : ¬ v 281 ∨ ¬ v 148 ∨ v 24
  c6603 : ¬ v 282 ∨ v 172
  c6604 : ¬ v 282 ∨ ¬ v 153 ∨ v 17
  c6605 : ¬ v 282 ∨ ¬ v 158 ∨ v 18
  c6606 : ¬ v 282 ∨ ¬ v 163 ∨ v 19
  c6607 : ¬ v 282 ∨ ¬ v 168 ∨ v 20
  c6608 : ¬ v 282 ∨ ¬ v 176 ∨ v 22
  c6611 : ¬ v 283 ∨ v 208
  c6612 : ¬ v 283 ∨ ¬ v 189 ∨ v 17
  c6613 : ¬ v 283 ∨ ¬ v 194 ∨ v 18

structure Input47 (v : Nat → Prop) : Prop where
  c6614 : ¬ v 283 ∨ ¬ v 199 ∨ v 19
  c6615 : ¬ v 283 ∨ ¬ v 204 ∨ v 20
  c6616 : ¬ v 283 ∨ ¬ v 212 ∨ v 22
  c6617 : ¬ v 283 ∨ ¬ v 216 ∨ v 23
  c6618 : ¬ v 283 ∨ ¬ v 220 ∨ v 24
  c6619 : ¬ v 284 ∨ v 244
  c6620 : ¬ v 284 ∨ ¬ v 225 ∨ v 17
  c6621 : ¬ v 284 ∨ ¬ v 230 ∨ v 18
  c6622 : ¬ v 284 ∨ ¬ v 235 ∨ v 19
  c6623 : ¬ v 284 ∨ ¬ v 240 ∨ v 20
  c6624 : ¬ v 284 ∨ ¬ v 248 ∨ v 22
  c6625 : ¬ v 284 ∨ ¬ v 252 ∨ v 23
  c6626 : ¬ v 284 ∨ ¬ v 256 ∨ v 24
  c6627 : ¬ v 73 ∨ v 281 ∨ v 282 ∨ v 283 ∨ v 284
  c6628 : ¬ v 285 ∨ v 136
  c6629 : ¬ v 285 ∨ ¬ v 117 ∨ v 25
  c6630 : ¬ v 285 ∨ ¬ v 122 ∨ v 26
  c6631 : ¬ v 285 ∨ ¬ v 127 ∨ v 27
  c6632 : ¬ v 285 ∨ ¬ v 132 ∨ v 28
  c6636 : ¬ v 286 ∨ v 172
  c6638 : ¬ v 286 ∨ ¬ v 158 ∨ v 26
  c6639 : ¬ v 286 ∨ ¬ v 163 ∨ v 27
  c6640 : ¬ v 286 ∨ ¬ v 168 ∨ v 28
  c6644 : ¬ v 287 ∨ v 208
  c6646 : ¬ v 287 ∨ ¬ v 194 ∨ v 26
  c6647 : ¬ v 287 ∨ ¬ v 199 ∨ v 27
  c6648 : ¬ v 287 ∨ ¬ v 204 ∨ v 28
  c6649 : ¬ v 287 ∨ ¬ v 212 ∨ v 30
  c6651 : ¬ v 287 ∨ ¬ v 220 ∨ v 32
  c6652 : ¬ v 288 ∨ v 244
  c6653 : ¬ v 288 ∨ ¬ v 225 ∨ v 25
  c6654 : ¬ v 288 ∨ ¬ v 230 ∨ v 26
  c6655 : ¬ v 288 ∨ ¬ v 235 ∨ v 27
  c6656 : ¬ v 288 ∨ ¬ v 240 ∨ v 28
  c6657 : ¬ v 288 ∨ ¬ v 248 ∨ v 30
  c6658 : ¬ v 288 ∨ ¬ v 252 ∨ v 31
  c6659 : ¬ v 288 ∨ ¬ v 256 ∨ v 32
  c6660 : ¬ v 77 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288
  c6661 : ¬ v 289 ∨ v 172
  c6663 : ¬ v 289 ∨ ¬ v 158 ∨ v 34
  c6664 : ¬ v 289 ∨ ¬ v 163 ∨ v 35
  c6665 : ¬ v 289 ∨ ¬ v 168 ∨ v 36
  c6669 : ¬ v 290 ∨ v 208
  c6670 : ¬ v 290 ∨ ¬ v 189 ∨ v 33
  c6671 : ¬ v 290 ∨ ¬ v 194 ∨ v 34
  c6672 : ¬ v 290 ∨ ¬ v 199 ∨ v 35
  c6673 : ¬ v 290 ∨ ¬ v 204 ∨ v 36
  c6674 : ¬ v 290 ∨ ¬ v 212 ∨ v 38
  c6675 : ¬ v 290 ∨ ¬ v 216 ∨ v 39
  c6676 : ¬ v 290 ∨ ¬ v 220 ∨ v 40
  c6677 : ¬ v 291 ∨ v 244
  c6678 : ¬ v 291 ∨ ¬ v 225 ∨ v 33
  c6679 : ¬ v 291 ∨ ¬ v 230 ∨ v 34
  c6680 : ¬ v 291 ∨ ¬ v 235 ∨ v 35
  c6681 : ¬ v 291 ∨ ¬ v 240 ∨ v 36
  c6683 : ¬ v 291 ∨ ¬ v 252 ∨ v 39
  c6684 : ¬ v 291 ∨ ¬ v 256 ∨ v 40
  c6685 : ¬ v 81 ∨ v 289 ∨ v 290 ∨ v 291
  c6686 : ¬ v 292 ∨ v 136
  c6687 : ¬ v 292 ∨ ¬ v 117 ∨ v 41
  c6688 : ¬ v 292 ∨ ¬ v 122 ∨ v 42
  c6689 : ¬ v 292 ∨ ¬ v 127 ∨ v 43
  c6690 : ¬ v 292 ∨ ¬ v 132 ∨ v 44
  c6694 : ¬ v 293 ∨ v 208
  c6695 : ¬ v 293 ∨ ¬ v 189 ∨ v 41
  c6696 : ¬ v 293 ∨ ¬ v 194 ∨ v 42
  c6697 : ¬ v 293 ∨ ¬ v 199 ∨ v 43
  c6698 : ¬ v 293 ∨ ¬ v 204 ∨ v 44
  c6699 : ¬ v 293 ∨ ¬ v 212 ∨ v 46
  c6702 : ¬ v 294 ∨ v 244
  c6704 : ¬ v 294 ∨ ¬ v 230 ∨ v 42
  c6705 : ¬ v 294 ∨ ¬ v 235 ∨ v 43
  c6706 : ¬ v 294 ∨ ¬ v 240 ∨ v 44
  c6707 : ¬ v 294 ∨ ¬ v 248 ∨ v 46
  c6709 : ¬ v 294 ∨ ¬ v 256 ∨ v 48
  c6710 : ¬ v 85 ∨ v 292 ∨ v 293 ∨ v 294
  c6711 : ¬ v 295 ∨ v 136
  c6712 : ¬ v 295 ∨ ¬ v 117 ∨ v 49
  c6713 : ¬ v 295 ∨ ¬ v 122 ∨ v 50
  c6714 : ¬ v 295 ∨ ¬ v 127 ∨ v 51

structure Input48 (v : Nat → Prop) : Prop where
  c6715 : ¬ v 295 ∨ ¬ v 132 ∨ v 52
  c6719 : ¬ v 296 ∨ v 172
  c6720 : ¬ v 296 ∨ ¬ v 153 ∨ v 49
  c6721 : ¬ v 296 ∨ ¬ v 158 ∨ v 50
  c6722 : ¬ v 296 ∨ ¬ v 163 ∨ v 51
  c6723 : ¬ v 296 ∨ ¬ v 168 ∨ v 52
  c6727 : ¬ v 297 ∨ v 244
  c6729 : ¬ v 297 ∨ ¬ v 230 ∨ v 50
  c6730 : ¬ v 297 ∨ ¬ v 235 ∨ v 51
  c6731 : ¬ v 297 ∨ ¬ v 240 ∨ v 52
  c6735 : ¬ v 89 ∨ v 295 ∨ v 296 ∨ v 297
  c6736 : ¬ v 298 ∨ v 136
  c6737 : ¬ v 298 ∨ ¬ v 117 ∨ v 57
  c6738 : ¬ v 298 ∨ ¬ v 122 ∨ v 58
  c6739 : ¬ v 298 ∨ ¬ v 127 ∨ v 59
  c6740 : ¬ v 298 ∨ ¬ v 132 ∨ v 60
  c6741 : ¬ v 298 ∨ ¬ v 140 ∨ v 62
  c6742 : ¬ v 298 ∨ ¬ v 144 ∨ v 63
  c6744 : ¬ v 299 ∨ v 172
  c6745 : ¬ v 299 ∨ ¬ v 153 ∨ v 57
  c6746 : ¬ v 299 ∨ ¬ v 158 ∨ v 58
  c6747 : ¬ v 299 ∨ ¬ v 163 ∨ v 59
  c6748 : ¬ v 299 ∨ ¬ v 168 ∨ v 60
  c6749 : ¬ v 299 ∨ ¬ v 176 ∨ v 62
  c6752 : ¬ v 300 ∨ v 208
  c6754 : ¬ v 300 ∨ ¬ v 194 ∨ v 58
  c6755 : ¬ v 300 ∨ ¬ v 199 ∨ v 59
  c6756 : ¬ v 300 ∨ ¬ v 204 ∨ v 60
  c6757 : ¬ v 300 ∨ ¬ v 212 ∨ v 62
  c6758 : ¬ v 300 ∨ ¬ v 216 ∨ v 63
  c6760 : ¬ v 93 ∨ v 298 ∨ v 299 ∨ v 300
  c6761 : ¬ v 301 ∨ v 140
  c6762 : ¬ v 301 ∨ ¬ v 117 ∨ v 1
  c6769 : ¬ v 302 ∨ v 176
  c6770 : ¬ v 302 ∨ ¬ v 153 ∨ v 1
  c6771 : ¬ v 302 ∨ ¬ v 158 ∨ v 2
  c6772 : ¬ v 302 ∨ ¬ v 163 ∨ v 5
  c6773 : ¬ v 302 ∨ ¬ v 168 ∨ v 7
  c6774 : ¬ v 302 ∨ ¬ v 172 ∨ v 9
  c6775 : ¬ v 302 ∨ ¬ v 180 ∨ v 13
  c6777 : ¬ v 303 ∨ v 212
  c6778 : ¬ v 303 ∨ ¬ v 189 ∨ v 1
  c6780 : ¬ v 303 ∨ ¬ v 199 ∨ v 5
  c6781 : ¬ v 303 ∨ ¬ v 204 ∨ v 7
  c6782 : ¬ v 303 ∨ ¬ v 208 ∨ v 9
  c6783 : ¬ v 303 ∨ ¬ v 216 ∨ v 13
  c6784 : ¬ v 303 ∨ ¬ v 220 ∨ v 15
  c6785 : ¬ v 304 ∨ v 248
  c6786 : ¬ v 304 ∨ ¬ v 225 ∨ v 1
  c6788 : ¬ v 304 ∨ ¬ v 235 ∨ v 5
  c6789 : ¬ v 304 ∨ ¬ v 240 ∨ v 7
  c6790 : ¬ v 304 ∨ ¬ v 244 ∨ v 9
  c6792 : ¬ v 304 ∨ ¬ v 256 ∨ v 15
  c6793 : ¬ v 66 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304
  c6794 : ¬ v 305 ∨ v 140
  c6795 : ¬ v 305 ∨ ¬ v 117 ∨ v 3
  c6796 : ¬ v 305 ∨ ¬ v 122 ∨ v 4
  c6797 : ¬ v 305 ∨ ¬ v 127 ∨ v 6
  c6798 : ¬ v 305 ∨ ¬ v 132 ∨ v 8
  c6799 : ¬ v 305 ∨ ¬ v 136 ∨ v 10
  c6800 : ¬ v 305 ∨ ¬ v 144 ∨ v 14
  c6802 : ¬ v 306 ∨ v 176
  c6804 : ¬ v 306 ∨ ¬ v 158 ∨ v 4
  c6805 : ¬ v 306 ∨ ¬ v 163 ∨ v 6
  c6806 : ¬ v 306 ∨ ¬ v 168 ∨ v 8
  c6807 : ¬ v 306 ∨ ¬ v 172 ∨ v 10
  c6810 : ¬ v 307 ∨ v 212
  c6811 : ¬ v 307 ∨ ¬ v 189 ∨ v 3
  c6812 : ¬ v 307 ∨ ¬ v 194 ∨ v 4
  c6813 : ¬ v 307 ∨ ¬ v 199 ∨ v 6
  c6814 : ¬ v 307 ∨ ¬ v 204 ∨ v 8
  c6815 : ¬ v 307 ∨ ¬ v 208 ∨ v 10
  c6816 : ¬ v 307 ∨ ¬ v 216 ∨ v 14
  c6817 : ¬ v 307 ∨ ¬ v 220 ∨ v 16
  c6818 : ¬ v 308 ∨ v 248
  c6819 : ¬ v 308 ∨ ¬ v 225 ∨ v 3
  c6820 : ¬ v 308 ∨ ¬ v 230 ∨ v 4
  c6821 : ¬ v 308 ∨ ¬ v 235 ∨ v 6
  c6822 : ¬ v 308 ∨ ¬ v 240 ∨ v 8
  c6823 : ¬ v 308 ∨ ¬ v 244 ∨ v 10

structure Input49 (v : Nat → Prop) : Prop where
  c6824 : ¬ v 308 ∨ ¬ v 252 ∨ v 14
  c6825 : ¬ v 308 ∨ ¬ v 256 ∨ v 16
  c6826 : ¬ v 70 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308
  c6827 : ¬ v 309 ∨ v 140
  c6828 : ¬ v 309 ∨ ¬ v 117 ∨ v 17
  c6829 : ¬ v 309 ∨ ¬ v 122 ∨ v 18
  c6830 : ¬ v 309 ∨ ¬ v 127 ∨ v 19
  c6831 : ¬ v 309 ∨ ¬ v 132 ∨ v 20
  c6832 : ¬ v 309 ∨ ¬ v 136 ∨ v 21
  c6833 : ¬ v 309 ∨ ¬ v 144 ∨ v 23
  c6835 : ¬ v 310 ∨ v 176
  c6836 : ¬ v 310 ∨ ¬ v 153 ∨ v 17
  c6837 : ¬ v 310 ∨ ¬ v 158 ∨ v 18
  c6838 : ¬ v 310 ∨ ¬ v 163 ∨ v 19
  c6839 : ¬ v 310 ∨ ¬ v 168 ∨ v 20
  c6840 : ¬ v 310 ∨ ¬ v 172 ∨ v 21
  c6841 : ¬ v 310 ∨ ¬ v 180 ∨ v 23
  c6842 : ¬ v 310 ∨ ¬ v 184 ∨ v 24
  c6843 : ¬ v 311 ∨ v 212
  c6844 : ¬ v 311 ∨ ¬ v 189 ∨ v 17
  c6845 : ¬ v 311 ∨ ¬ v 194 ∨ v 18
  c6846 : ¬ v 311 ∨ ¬ v 199 ∨ v 19
  c6847 : ¬ v 311 ∨ ¬ v 204 ∨ v 20
  c6848 : ¬ v 311 ∨ ¬ v 208 ∨ v 21
  c6849 : ¬ v 311 ∨ ¬ v 216 ∨ v 23
  c6850 : ¬ v 311 ∨ ¬ v 220 ∨ v 24
  c6851 : ¬ v 312 ∨ v 248
  c6852 : ¬ v 312 ∨ ¬ v 225 ∨ v 17
  c6853 : ¬ v 312 ∨ ¬ v 230 ∨ v 18
  c6854 : ¬ v 312 ∨ ¬ v 235 ∨ v 19
  c6855 : ¬ v 312 ∨ ¬ v 240 ∨ v 20
  c6856 : ¬ v 312 ∨ ¬ v 244 ∨ v 21
  c6857 : ¬ v 312 ∨ ¬ v 252 ∨ v 23
  c6858 : ¬ v 312 ∨ ¬ v 256 ∨ v 24
  c6859 : ¬ v 74 ∨ v 309 ∨ v 310 ∨ v 311 ∨ v 312
  c6860 : ¬ v 313 ∨ v 140
  c6861 : ¬ v 313 ∨ ¬ v 117 ∨ v 25
  c6862 : ¬ v 313 ∨ ¬ v 122 ∨ v 26
  c6863 : ¬ v 313 ∨ ¬ v 127 ∨ v 27
  c6864 : ¬ v 313 ∨ ¬ v 132 ∨ v 28
  c6865 : ¬ v 313 ∨ ¬ v 136 ∨ v 29
  c6868 : ¬ v 314 ∨ v 176
  c6869 : ¬ v 314 ∨ ¬ v 153 ∨ v 25
  c6870 : ¬ v 314 ∨ ¬ v 158 ∨ v 26
  c6871 : ¬ v 314 ∨ ¬ v 163 ∨ v 27
  c6872 : ¬ v 314 ∨ ¬ v 168 ∨ v 28
  c6873 : ¬ v 314 ∨ ¬ v 172 ∨ v 29
  c6875 : ¬ v 314 ∨ ¬ v 184 ∨ v 32
  c6876 : ¬ v 315 ∨ v 212
  c6877 : ¬ v 315 ∨ ¬ v 189 ∨ v 25
  c6878 : ¬ v 315 ∨ ¬ v 194 ∨ v 26
  c6879 : ¬ v 315 ∨ ¬ v 199 ∨ v 27
  c6880 : ¬ v 315 ∨ ¬ v 204 ∨ v 28
  c6881 : ¬ v 315 ∨ ¬ v 208 ∨ v 29
  c6882 : ¬ v 315 ∨ ¬ v 216 ∨ v 31
  c6883 : ¬ v 315 ∨ ¬ v 220 ∨ v 32
  c6884 : ¬ v 316 ∨ v 248
  c6885 : ¬ v 316 ∨ ¬ v 225 ∨ v 25
  c6886 : ¬ v 316 ∨ ¬ v 230 ∨ v 26
  c6887 : ¬ v 316 ∨ ¬ v 235 ∨ v 27
  c6888 : ¬ v 316 ∨ ¬ v 240 ∨ v 28
  c6889 : ¬ v 316 ∨ ¬ v 244 ∨ v 29
  c6890 : ¬ v 316 ∨ ¬ v 252 ∨ v 31
  c6891 : ¬ v 316 ∨ ¬ v 256 ∨ v 32
  c6892 : ¬ v 78 ∨ v 313 ∨ v 314 ∨ v 315 ∨ v 316
  c6893 : ¬ v 317 ∨ v 176
  c6894 : ¬ v 317 ∨ ¬ v 153 ∨ v 33
  c6895 : ¬ v 317 ∨ ¬ v 158 ∨ v 34
  c6896 : ¬ v 317 ∨ ¬ v 163 ∨ v 35
  c6897 : ¬ v 317 ∨ ¬ v 168 ∨ v 36
  c6898 : ¬ v 317 ∨ ¬ v 172 ∨ v 37
  c6900 : ¬ v 317 ∨ ¬ v 184 ∨ v 40
  c6901 : ¬ v 318 ∨ v 212
  c6902 : ¬ v 318 ∨ ¬ v 189 ∨ v 33
  c6903 : ¬ v 318 ∨ ¬ v 194 ∨ v 34
  c6904 : ¬ v 318 ∨ ¬ v 199 ∨ v 35
  c6905 : ¬ v 318 ∨ ¬ v 204 ∨ v 36
  c6906 : ¬ v 318 ∨ ¬ v 208 ∨ v 37
  c6907 : ¬ v 318 ∨ ¬ v 216 ∨ v 39
  c6908 : ¬ v 318 ∨ ¬ v 220 ∨ v 40

structure Input50 (v : Nat → Prop) : Prop where
  c6909 : ¬ v 319 ∨ v 248
  c6910 : ¬ v 319 ∨ ¬ v 225 ∨ v 33
  c6911 : ¬ v 319 ∨ ¬ v 230 ∨ v 34
  c6912 : ¬ v 319 ∨ ¬ v 235 ∨ v 35
  c6913 : ¬ v 319 ∨ ¬ v 240 ∨ v 36
  c6914 : ¬ v 319 ∨ ¬ v 244 ∨ v 37
  c6915 : ¬ v 319 ∨ ¬ v 252 ∨ v 39
  c6916 : ¬ v 319 ∨ ¬ v 256 ∨ v 40
  c6917 : ¬ v 82 ∨ v 317 ∨ v 318 ∨ v 319
  c6918 : ¬ v 320 ∨ v 140
  c6919 : ¬ v 320 ∨ ¬ v 117 ∨ v 41
  c6920 : ¬ v 320 ∨ ¬ v 122 ∨ v 42
  c6921 : ¬ v 320 ∨ ¬ v 127 ∨ v 43
  c6922 : ¬ v 320 ∨ ¬ v 132 ∨ v 44
  c6923 : ¬ v 320 ∨ ¬ v 136 ∨ v 45
  c6926 : ¬ v 321 ∨ v 212
  c6927 : ¬ v 321 ∨ ¬ v 189 ∨ v 41
  c6928 : ¬ v 321 ∨ ¬ v 194 ∨ v 42
  c6929 : ¬ v 321 ∨ ¬ v 199 ∨ v 43
  c6930 : ¬ v 321 ∨ ¬ v 204 ∨ v 44
  c6931 : ¬ v 321 ∨ ¬ v 208 ∨ v 45
  c6932 : ¬ v 321 ∨ ¬ v 216 ∨ v 47
  c6934 : ¬ v 322 ∨ v 248
  c6935 : ¬ v 322 ∨ ¬ v 225 ∨ v 41
  c6936 : ¬ v 322 ∨ ¬ v 230 ∨ v 42
  c6937 : ¬ v 322 ∨ ¬ v 235 ∨ v 43
  c6938 : ¬ v 322 ∨ ¬ v 240 ∨ v 44
  c6939 : ¬ v 322 ∨ ¬ v 244 ∨ v 45
  c6940 : ¬ v 322 ∨ ¬ v 252 ∨ v 47
  c6941 : ¬ v 322 ∨ ¬ v 256 ∨ v 48
  c6942 : ¬ v 86 ∨ v 320 ∨ v 321 ∨ v 322
  c6943 : ¬ v 323 ∨ v 140
  c6944 : ¬ v 323 ∨ ¬ v 117 ∨ v 49
  c6945 : ¬ v 323 ∨ ¬ v 122 ∨ v 50
  c6946 : ¬ v 323 ∨ ¬ v 127 ∨ v 51
  c6947 : ¬ v 323 ∨ ¬ v 132 ∨ v 52
  c6948 : ¬ v 323 ∨ ¬ v 136 ∨ v 53
  c6951 : ¬ v 324 ∨ v 176
  c6952 : ¬ v 324 ∨ ¬ v 153 ∨ v 49
  c6953 : ¬ v 324 ∨ ¬ v 158 ∨ v 50
  c6954 : ¬ v 324 ∨ ¬ v 163 ∨ v 51
  c6955 : ¬ v 324 ∨ ¬ v 168 ∨ v 52
  c6956 : ¬ v 324 ∨ ¬ v 172 ∨ v 53
  c6959 : ¬ v 325 ∨ v 248
  c6960 : ¬ v 325 ∨ ¬ v 225 ∨ v 49
  c6961 : ¬ v 325 ∨ ¬ v 230 ∨ v 50
  c6962 : ¬ v 325 ∨ ¬ v 235 ∨ v 51
  c6963 : ¬ v 325 ∨ ¬ v 240 ∨ v 52
  c6964 : ¬ v 325 ∨ ¬ v 244 ∨ v 53
  c6965 : ¬ v 325 ∨ ¬ v 252 ∨ v 55
  c6966 : ¬ v 325 ∨ ¬ v 256 ∨ v 56
  c6967 : ¬ v 90 ∨ v 323 ∨ v 324 ∨ v 325
  c6968 : ¬ v 326 ∨ v 140
  c6969 : ¬ v 326 ∨ ¬ v 117 ∨ v 57
  c6970 : ¬ v 326 ∨ ¬ v 122 ∨ v 58
  c6971 : ¬ v 326 ∨ ¬ v 127 ∨ v 59
  c6972 : ¬ v 326 ∨ ¬ v 132 ∨ v 60
  c6973 : ¬ v 326 ∨ ¬ v 136 ∨ v 61
  c6975 : ¬ v 326 ∨ ¬ v 148 ∨ v 64
  c6976 : ¬ v 327 ∨ v 176
  c6977 : ¬ v 327 ∨ ¬ v 153 ∨ v 57
  c6978 : ¬ v 327 ∨ ¬ v 158 ∨ v 58
  c6979 : ¬ v 327 ∨ ¬ v 163 ∨ v 59
  c6980 : ¬ v 327 ∨ ¬ v 168 ∨ v 60
  c6981 : ¬ v 327 ∨ ¬ v 172 ∨ v 61
  c6982 : ¬ v 327 ∨ ¬ v 180 ∨ v 63
  c6983 : ¬ v 327 ∨ ¬ v 184 ∨ v 64
  c6984 : ¬ v 328 ∨ v 212
  c6985 : ¬ v 328 ∨ ¬ v 189 ∨ v 57
  c6986 : ¬ v 328 ∨ ¬ v 194 ∨ v 58
  c6987 : ¬ v 328 ∨ ¬ v 199 ∨ v 59
  c6988 : ¬ v 328 ∨ ¬ v 204 ∨ v 60
  c6989 : ¬ v 328 ∨ ¬ v 208 ∨ v 61
  c6990 : ¬ v 328 ∨ ¬ v 216 ∨ v 63
  c6991 : ¬ v 328 ∨ ¬ v 220 ∨ v 64
  c6992 : ¬ v 94 ∨ v 326 ∨ v 327 ∨ v 328
  c6993 : ¬ v 329 ∨ v 144
  c6994 : ¬ v 329 ∨ ¬ v 117 ∨ v 1
  c7001 : ¬ v 330 ∨ v 180
  c7002 : ¬ v 330 ∨ ¬ v 153 ∨ v 1

structure Input51 (v : Nat → Prop) : Prop where
  c7003 : ¬ v 330 ∨ ¬ v 158 ∨ v 2
  c7004 : ¬ v 330 ∨ ¬ v 163 ∨ v 5
  c7005 : ¬ v 330 ∨ ¬ v 168 ∨ v 7
  c7006 : ¬ v 330 ∨ ¬ v 172 ∨ v 9
  c7007 : ¬ v 330 ∨ ¬ v 176 ∨ v 11
  c7009 : ¬ v 331 ∨ v 216
  c7010 : ¬ v 331 ∨ ¬ v 189 ∨ v 1
  c7011 : ¬ v 331 ∨ ¬ v 194 ∨ v 2
  c7012 : ¬ v 331 ∨ ¬ v 199 ∨ v 5
  c7013 : ¬ v 331 ∨ ¬ v 204 ∨ v 7
  c7014 : ¬ v 331 ∨ ¬ v 208 ∨ v 9
  c7015 : ¬ v 331 ∨ ¬ v 212 ∨ v 11
  c7016 : ¬ v 331 ∨ ¬ v 220 ∨ v 15
  c7017 : ¬ v 332 ∨ v 252
  c7018 : ¬ v 332 ∨ ¬ v 225 ∨ v 1
  c7019 : ¬ v 332 ∨ ¬ v 230 ∨ v 2
  c7020 : ¬ v 332 ∨ ¬ v 235 ∨ v 5
  c7021 : ¬ v 332 ∨ ¬ v 240 ∨ v 7
  c7022 : ¬ v 332 ∨ ¬ v 244 ∨ v 9
  c7023 : ¬ v 332 ∨ ¬ v 248 ∨ v 11
  c7024 : ¬ v 332 ∨ ¬ v 256 ∨ v 15
  c7025 : ¬ v 67 ∨ v 329 ∨ v 330 ∨ v 331 ∨ v 332
  c7026 : ¬ v 333 ∨ v 144
  c7027 : ¬ v 333 ∨ ¬ v 117 ∨ v 3
  c7028 : ¬ v 333 ∨ ¬ v 122 ∨ v 4
  c7029 : ¬ v 333 ∨ ¬ v 127 ∨ v 6
  c7030 : ¬ v 333 ∨ ¬ v 132 ∨ v 8
  c7031 : ¬ v 333 ∨ ¬ v 136 ∨ v 10
  c7032 : ¬ v 333 ∨ ¬ v 140 ∨ v 12
  c7034 : ¬ v 334 ∨ v 180
  c7036 : ¬ v 334 ∨ ¬ v 158 ∨ v 4
  c7037 : ¬ v 334 ∨ ¬ v 163 ∨ v 6
  c7038 : ¬ v 334 ∨ ¬ v 168 ∨ v 8
  c7039 : ¬ v 334 ∨ ¬ v 172 ∨ v 10
  c7040 : ¬ v 334 ∨ ¬ v 176 ∨ v 12
  c7042 : ¬ v 335 ∨ v 216
  c7043 : ¬ v 335 ∨ ¬ v 189 ∨ v 3
  c7044 : ¬ v 335 ∨ ¬ v 194 ∨ v 4
  c7045 : ¬ v 335 ∨ ¬ v 199 ∨ v 6
  c7046 : ¬ v 335 ∨ ¬ v 204 ∨ v 8
  c7047 : ¬ v 335 ∨ ¬ v 208 ∨ v 10
  c7048 : ¬ v 335 ∨ ¬ v 212 ∨ v 12
  c7050 : ¬ v 336 ∨ v 252
  c7051 : ¬ v 336 ∨ ¬ v 225 ∨ v 3
  c7052 : ¬ v 336 ∨ ¬ v 230 ∨ v 4
  c7053 : ¬ v 336 ∨ ¬ v 235 ∨ v 6
  c7054 : ¬ v 336 ∨ ¬ v 240 ∨ v 8
  c7055 : ¬ v 336 ∨ ¬ v 244 ∨ v 10
  c7056 : ¬ v 336 ∨ ¬ v 248 ∨ v 12
  c7058 : ¬ v 71 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336
  c7059 : ¬ v 337 ∨ v 144
  c7060 : ¬ v 337 ∨ ¬ v 117 ∨ v 17
  c7061 : ¬ v 337 ∨ ¬ v 122 ∨ v 18
  c7062 : ¬ v 337 ∨ ¬ v 127 ∨ v 19
  c7063 : ¬ v 337 ∨ ¬ v 132 ∨ v 20
  c7064 : ¬ v 337 ∨ ¬ v 136 ∨ v 21
  c7065 : ¬ v 337 ∨ ¬ v 140 ∨ v 22
  c7066 : ¬ v 337 ∨ ¬ v 148 ∨ v 24
  c7067 : ¬ v 338 ∨ v 180
  c7068 : ¬ v 338 ∨ ¬ v 153 ∨ v 17
  c7069 : ¬ v 338 ∨ ¬ v 158 ∨ v 18
  c7070 : ¬ v 338 ∨ ¬ v 163 ∨ v 19
  c7071 : ¬ v 338 ∨ ¬ v 168 ∨ v 20
  c7072 : ¬ v 338 ∨ ¬ v 172 ∨ v 21
  c7073 : ¬ v 338 ∨ ¬ v 176 ∨ v 22
  c7075 : ¬ v 339 ∨ v 216
  c7076 : ¬ v 339 ∨ ¬ v 189 ∨ v 17
  c7077 : ¬ v 339 ∨ ¬ v 194 ∨ v 18
  c7078 : ¬ v 339 ∨ ¬ v 199 ∨ v 19
  c7079 : ¬ v 339 ∨ ¬ v 204 ∨ v 20
  c7080 : ¬ v 339 ∨ ¬ v 208 ∨ v 21
  c7081 : ¬ v 339 ∨ ¬ v 212 ∨ v 22
  c7082 : ¬ v 339 ∨ ¬ v 220 ∨ v 24
  c7083 : ¬ v 340 ∨ v 252
  c7084 : ¬ v 340 ∨ ¬ v 225 ∨ v 17
  c7085 : ¬ v 340 ∨ ¬ v 230 ∨ v 18
  c7086 : ¬ v 340 ∨ ¬ v 235 ∨ v 19
  c7087 : ¬ v 340 ∨ ¬ v 240 ∨ v 20
  c7088 : ¬ v 340 ∨ ¬ v 244 ∨ v 21
  c7089 : ¬ v 340 ∨ ¬ v 248 ∨ v 22

structure Input52 (v : Nat → Prop) : Prop where
  c7090 : ¬ v 340 ∨ ¬ v 256 ∨ v 24
  c7091 : ¬ v 75 ∨ v 337 ∨ v 338 ∨ v 339 ∨ v 340
  c7092 : ¬ v 341 ∨ v 144
  c7093 : ¬ v 341 ∨ ¬ v 117 ∨ v 25
  c7094 : ¬ v 341 ∨ ¬ v 122 ∨ v 26
  c7095 : ¬ v 341 ∨ ¬ v 127 ∨ v 27
  c7096 : ¬ v 341 ∨ ¬ v 132 ∨ v 28
  c7097 : ¬ v 341 ∨ ¬ v 136 ∨ v 29
  c7100 : ¬ v 342 ∨ v 180
  c7101 : ¬ v 342 ∨ ¬ v 153 ∨ v 25
  c7102 : ¬ v 342 ∨ ¬ v 158 ∨ v 26
  c7103 : ¬ v 342 ∨ ¬ v 163 ∨ v 27
  c7104 : ¬ v 342 ∨ ¬ v 168 ∨ v 28
  c7105 : ¬ v 342 ∨ ¬ v 172 ∨ v 29
  c7106 : ¬ v 342 ∨ ¬ v 176 ∨ v 30
  c7107 : ¬ v 342 ∨ ¬ v 184 ∨ v 32
  c7108 : ¬ v 343 ∨ v 216
  c7109 : ¬ v 343 ∨ ¬ v 189 ∨ v 25
  c7110 : ¬ v 343 ∨ ¬ v 194 ∨ v 26
  c7111 : ¬ v 343 ∨ ¬ v 199 ∨ v 27
  c7112 : ¬ v 343 ∨ ¬ v 204 ∨ v 28
  c7113 : ¬ v 343 ∨ ¬ v 208 ∨ v 29
  c7114 : ¬ v 343 ∨ ¬ v 212 ∨ v 30
  c7115 : ¬ v 343 ∨ ¬ v 220 ∨ v 32
  c7116 : ¬ v 344 ∨ v 252
  c7117 : ¬ v 344 ∨ ¬ v 225 ∨ v 25
  c7118 : ¬ v 344 ∨ ¬ v 230 ∨ v 26
  c7119 : ¬ v 344 ∨ ¬ v 235 ∨ v 27
  c7120 : ¬ v 344 ∨ ¬ v 240 ∨ v 28
  c7121 : ¬ v 344 ∨ ¬ v 244 ∨ v 29
  c7122 : ¬ v 344 ∨ ¬ v 248 ∨ v 30
  c7123 : ¬ v 344 ∨ ¬ v 256 ∨ v 32
  c7124 : ¬ v 79 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344
  c7125 : ¬ v 345 ∨ v 180
  c7126 : ¬ v 345 ∨ ¬ v 153 ∨ v 33
  c7127 : ¬ v 345 ∨ ¬ v 158 ∨ v 34
  c7128 : ¬ v 345 ∨ ¬ v 163 ∨ v 35
  c7129 : ¬ v 345 ∨ ¬ v 168 ∨ v 36
  c7130 : ¬ v 345 ∨ ¬ v 172 ∨ v 37
  c7131 : ¬ v 345 ∨ ¬ v 176 ∨ v 38
  c7132 : ¬ v 345 ∨ ¬ v 184 ∨ v 40
  c7133 : ¬ v 346 ∨ v 216
  c7134 : ¬ v 346 ∨ ¬ v 189 ∨ v 33
  c7135 : ¬ v 346 ∨ ¬ v 194 ∨ v 34
  c7136 : ¬ v 346 ∨ ¬ v 199 ∨ v 35
  c7137 : ¬ v 346 ∨ ¬ v 204 ∨ v 36
  c7138 : ¬ v 346 ∨ ¬ v 208 ∨ v 37
  c7139 : ¬ v 346 ∨ ¬ v 212 ∨ v 38
  c7140 : ¬ v 346 ∨ ¬ v 220 ∨ v 40
  c7141 : ¬ v 347 ∨ v 252
  c7142 : ¬ v 347 ∨ ¬ v 225 ∨ v 33
  c7143 : ¬ v 347 ∨ ¬ v 230 ∨ v 34
  c7144 : ¬ v 347 ∨ ¬ v 235 ∨ v 35
  c7145 : ¬ v 347 ∨ ¬ v 240 ∨ v 36
  c7146 : ¬ v 347 ∨ ¬ v 244 ∨ v 37
  c7147 : ¬ v 347 ∨ ¬ v 248 ∨ v 38
  c7148 : ¬ v 347 ∨ ¬ v 256 ∨ v 40
  c7149 : ¬ v 83 ∨ v 345 ∨ v 346 ∨ v 347
  c7150 : ¬ v 348 ∨ v 144
  c7151 : ¬ v 348 ∨ ¬ v 117 ∨ v 41
  c7152 : ¬ v 348 ∨ ¬ v 122 ∨ v 42
  c7153 : ¬ v 348 ∨ ¬ v 127 ∨ v 43
  c7154 : ¬ v 348 ∨ ¬ v 132 ∨ v 44
  c7155 : ¬ v 348 ∨ ¬ v 136 ∨ v 45
  c7156 : ¬ v 348 ∨ ¬ v 140 ∨ v 46
  c7158 : ¬ v 349 ∨ v 216
  c7159 : ¬ v 349 ∨ ¬ v 189 ∨ v 41
  c7160 : ¬ v 349 ∨ ¬ v 194 ∨ v 42
  c7161 : ¬ v 349 ∨ ¬ v 199 ∨ v 43
  c7162 : ¬ v 349 ∨ ¬ v 204 ∨ v 44
  c7163 : ¬ v 349 ∨ ¬ v 208 ∨ v 45
  c7164 : ¬ v 349 ∨ ¬ v 212 ∨ v 46
  c7165 : ¬ v 349 ∨ ¬ v 220 ∨ v 48
  c7166 : ¬ v 350 ∨ v 252
  c7167 : ¬ v 350 ∨ ¬ v 225 ∨ v 41
  c7168 : ¬ v 350 ∨ ¬ v 230 ∨ v 42
  c7169 : ¬ v 350 ∨ ¬ v 235 ∨ v 43
  c7170 : ¬ v 350 ∨ ¬ v 240 ∨ v 44
  c7171 : ¬ v 350 ∨ ¬ v 244 ∨ v 45
  c7172 : ¬ v 350 ∨ ¬ v 248 ∨ v 46

structure Input53 (v : Nat → Prop) : Prop where
  c7173 : ¬ v 350 ∨ ¬ v 256 ∨ v 48
  c7174 : ¬ v 87 ∨ v 348 ∨ v 349 ∨ v 350
  c7175 : ¬ v 351 ∨ v 144
  c7176 : ¬ v 351 ∨ ¬ v 117 ∨ v 49
  c7177 : ¬ v 351 ∨ ¬ v 122 ∨ v 50
  c7178 : ¬ v 351 ∨ ¬ v 127 ∨ v 51
  c7179 : ¬ v 351 ∨ ¬ v 132 ∨ v 52
  c7180 : ¬ v 351 ∨ ¬ v 136 ∨ v 53
  c7182 : ¬ v 351 ∨ ¬ v 148 ∨ v 56
  c7183 : ¬ v 352 ∨ v 180
  c7184 : ¬ v 352 ∨ ¬ v 153 ∨ v 49
  c7185 : ¬ v 352 ∨ ¬ v 158 ∨ v 50
  c7186 : ¬ v 352 ∨ ¬ v 163 ∨ v 51
  c7187 : ¬ v 352 ∨ ¬ v 168 ∨ v 52
  c7188 : ¬ v 352 ∨ ¬ v 172 ∨ v 53
  c7189 : ¬ v 352 ∨ ¬ v 176 ∨ v 54
  c7190 : ¬ v 352 ∨ ¬ v 184 ∨ v 56
  c7191 : ¬ v 353 ∨ v 252
  c7192 : ¬ v 353 ∨ ¬ v 225 ∨ v 49
  c7193 : ¬ v 353 ∨ ¬ v 230 ∨ v 50
  c7194 : ¬ v 353 ∨ ¬ v 235 ∨ v 51
  c7195 : ¬ v 353 ∨ ¬ v 240 ∨ v 52
  c7196 : ¬ v 353 ∨ ¬ v 244 ∨ v 53
  c7197 : ¬ v 353 ∨ ¬ v 248 ∨ v 54
  c7198 : ¬ v 353 ∨ ¬ v 256 ∨ v 56
  c7199 : ¬ v 91 ∨ v 351 ∨ v 352 ∨ v 353
  c7200 : ¬ v 354 ∨ v 144
  c7201 : ¬ v 354 ∨ ¬ v 117 ∨ v 57
  c7202 : ¬ v 354 ∨ ¬ v 122 ∨ v 58
  c7203 : ¬ v 354 ∨ ¬ v 127 ∨ v 59
  c7204 : ¬ v 354 ∨ ¬ v 132 ∨ v 60
  c7205 : ¬ v 354 ∨ ¬ v 136 ∨ v 61
  c7206 : ¬ v 354 ∨ ¬ v 140 ∨ v 62
  c7207 : ¬ v 354 ∨ ¬ v 148 ∨ v 64
  c7208 : ¬ v 355 ∨ v 180
  c7209 : ¬ v 355 ∨ ¬ v 153 ∨ v 57
  c7210 : ¬ v 355 ∨ ¬ v 158 ∨ v 58
  c7211 : ¬ v 355 ∨ ¬ v 163 ∨ v 59
  c7212 : ¬ v 355 ∨ ¬ v 168 ∨ v 60
  c7213 : ¬ v 355 ∨ ¬ v 172 ∨ v 61
  c7214 : ¬ v 355 ∨ ¬ v 176 ∨ v 62
  c7215 : ¬ v 355 ∨ ¬ v 184 ∨ v 64
  c7216 : ¬ v 356 ∨ v 216
  c7217 : ¬ v 356 ∨ ¬ v 189 ∨ v 57
  c7218 : ¬ v 356 ∨ ¬ v 194 ∨ v 58
  c7219 : ¬ v 356 ∨ ¬ v 199 ∨ v 59
  c7220 : ¬ v 356 ∨ ¬ v 204 ∨ v 60
  c7221 : ¬ v 356 ∨ ¬ v 208 ∨ v 61
  c7222 : ¬ v 356 ∨ ¬ v 212 ∨ v 62
  c7223 : ¬ v 356 ∨ ¬ v 220 ∨ v 64
  c7224 : ¬ v 95 ∨ v 354 ∨ v 355 ∨ v 356
  c7225 : ¬ v 357 ∨ v 148
  c7226 : ¬ v 357 ∨ ¬ v 117 ∨ v 1
  c7233 : ¬ v 358 ∨ v 184
  c7234 : ¬ v 358 ∨ ¬ v 153 ∨ v 1
  c7235 : ¬ v 358 ∨ ¬ v 158 ∨ v 2
  c7236 : ¬ v 358 ∨ ¬ v 163 ∨ v 5
  c7237 : ¬ v 358 ∨ ¬ v 168 ∨ v 7
  c7238 : ¬ v 358 ∨ ¬ v 172 ∨ v 9
  c7241 : ¬ v 359 ∨ v 220
  c7242 : ¬ v 359 ∨ ¬ v 189 ∨ v 1
  c7243 : ¬ v 359 ∨ ¬ v 194 ∨ v 2
  c7244 : ¬ v 359 ∨ ¬ v 199 ∨ v 5
  c7245 : ¬ v 359 ∨ ¬ v 204 ∨ v 7
  c7246 : ¬ v 359 ∨ ¬ v 208 ∨ v 9
  c7247 : ¬ v 359 ∨ ¬ v 212 ∨ v 11
  c7248 : ¬ v 359 ∨ ¬ v 216 ∨ v 13
  c7249 : ¬ v 360 ∨ v 256
  c7250 : ¬ v 360 ∨ ¬ v 225 ∨ v 1
  c7251 : ¬ v 360 ∨ ¬ v 230 ∨ v 2
  c7252 : ¬ v 360 ∨ ¬ v 235 ∨ v 5
  c7254 : ¬ v 360 ∨ ¬ v 244 ∨ v 9
  c7255 : ¬ v 360 ∨ ¬ v 248 ∨ v 11
  c7256 : ¬ v 360 ∨ ¬ v 252 ∨ v 13
  c7257 : ¬ v 68 ∨ v 357 ∨ v 358 ∨ v 359 ∨ v 360
  c7258 : ¬ v 361 ∨ v 148
  c7259 : ¬ v 361 ∨ ¬ v 117 ∨ v 3
  c7260 : ¬ v 361 ∨ ¬ v 122 ∨ v 4
  c7261 : ¬ v 361 ∨ ¬ v 127 ∨ v 6
  c7262 : ¬ v 361 ∨ ¬ v 132 ∨ v 8

structure Input54 (v : Nat → Prop) : Prop where
  c7263 : ¬ v 361 ∨ ¬ v 136 ∨ v 10
  c7264 : ¬ v 361 ∨ ¬ v 140 ∨ v 12
  c7266 : ¬ v 362 ∨ v 184
  c7268 : ¬ v 362 ∨ ¬ v 158 ∨ v 4
  c7269 : ¬ v 362 ∨ ¬ v 163 ∨ v 6
  c7270 : ¬ v 362 ∨ ¬ v 168 ∨ v 8
  c7274 : ¬ v 363 ∨ v 220
  c7275 : ¬ v 363 ∨ ¬ v 189 ∨ v 3
  c7276 : ¬ v 363 ∨ ¬ v 194 ∨ v 4
  c7277 : ¬ v 363 ∨ ¬ v 199 ∨ v 6
  c7278 : ¬ v 363 ∨ ¬ v 204 ∨ v 8
  c7279 : ¬ v 363 ∨ ¬ v 208 ∨ v 10
  c7280 : ¬ v 363 ∨ ¬ v 212 ∨ v 12
  c7282 : ¬ v 364 ∨ v 256
  c7283 : ¬ v 364 ∨ ¬ v 225 ∨ v 3
  c7284 : ¬ v 364 ∨ ¬ v 230 ∨ v 4
  c7285 : ¬ v 364 ∨ ¬ v 235 ∨ v 6
  c7286 : ¬ v 364 ∨ ¬ v 240 ∨ v 8
  c7287 : ¬ v 364 ∨ ¬ v 244 ∨ v 10
  c7288 : ¬ v 364 ∨ ¬ v 248 ∨ v 12
  c7290 : ¬ v 72 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c7291 : ¬ v 365 ∨ v 148
  c7292 : ¬ v 365 ∨ ¬ v 117 ∨ v 17
  c7293 : ¬ v 365 ∨ ¬ v 122 ∨ v 18
  c7294 : ¬ v 365 ∨ ¬ v 127 ∨ v 19
  c7295 : ¬ v 365 ∨ ¬ v 132 ∨ v 20
  c7296 : ¬ v 365 ∨ ¬ v 136 ∨ v 21
  c7297 : ¬ v 365 ∨ ¬ v 140 ∨ v 22
  c7299 : ¬ v 366 ∨ v 184
  c7300 : ¬ v 366 ∨ ¬ v 153 ∨ v 17
  c7301 : ¬ v 366 ∨ ¬ v 158 ∨ v 18
  c7302 : ¬ v 366 ∨ ¬ v 163 ∨ v 19
  c7303 : ¬ v 366 ∨ ¬ v 168 ∨ v 20
  c7304 : ¬ v 366 ∨ ¬ v 172 ∨ v 21
  c7305 : ¬ v 366 ∨ ¬ v 176 ∨ v 22
  c7306 : ¬ v 366 ∨ ¬ v 180 ∨ v 23
  c7307 : ¬ v 367 ∨ v 220
  c7308 : ¬ v 367 ∨ ¬ v 189 ∨ v 17
  c7309 : ¬ v 367 ∨ ¬ v 194 ∨ v 18
  c7310 : ¬ v 367 ∨ ¬ v 199 ∨ v 19
  c7311 : ¬ v 367 ∨ ¬ v 204 ∨ v 20
  c7312 : ¬ v 367 ∨ ¬ v 208 ∨ v 21
  c7313 : ¬ v 367 ∨ ¬ v 212 ∨ v 22
  c7314 : ¬ v 367 ∨ ¬ v 216 ∨ v 23
  c7315 : ¬ v 368 ∨ v 256
  c7316 : ¬ v 368 ∨ ¬ v 225 ∨ v 17
  c7317 : ¬ v 368 ∨ ¬ v 230 ∨ v 18
  c7318 : ¬ v 368 ∨ ¬ v 235 ∨ v 19
  c7319 : ¬ v 368 ∨ ¬ v 240 ∨ v 20
  c7320 : ¬ v 368 ∨ ¬ v 244 ∨ v 21
  c7321 : ¬ v 368 ∨ ¬ v 248 ∨ v 22
  c7322 : ¬ v 368 ∨ ¬ v 252 ∨ v 23
  c7323 : ¬ v 76 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368
  c7324 : ¬ v 369 ∨ v 148
  c7325 : ¬ v 369 ∨ ¬ v 117 ∨ v 25
  c7326 : ¬ v 369 ∨ ¬ v 122 ∨ v 26
  c7327 : ¬ v 369 ∨ ¬ v 127 ∨ v 27
  c7328 : ¬ v 369 ∨ ¬ v 132 ∨ v 28
  c7329 : ¬ v 369 ∨ ¬ v 136 ∨ v 29
  c7332 : ¬ v 370 ∨ v 184
  c7333 : ¬ v 370 ∨ ¬ v 153 ∨ v 25
  c7334 : ¬ v 370 ∨ ¬ v 158 ∨ v 26
  c7335 : ¬ v 370 ∨ ¬ v 163 ∨ v 27
  c7336 : ¬ v 370 ∨ ¬ v 168 ∨ v 28
  c7337 : ¬ v 370 ∨ ¬ v 172 ∨ v 29
  c7338 : ¬ v 370 ∨ ¬ v 176 ∨ v 30
  c7340 : ¬ v 371 ∨ v 220
  c7341 : ¬ v 371 ∨ ¬ v 189 ∨ v 25
  c7342 : ¬ v 371 ∨ ¬ v 194 ∨ v 26
  c7343 : ¬ v 371 ∨ ¬ v 199 ∨ v 27
  c7344 : ¬ v 371 ∨ ¬ v 204 ∨ v 28
  c7345 : ¬ v 371 ∨ ¬ v 208 ∨ v 29
  c7346 : ¬ v 371 ∨ ¬ v 212 ∨ v 30
  c7348 : ¬ v 372 ∨ v 256
  c7349 : ¬ v 372 ∨ ¬ v 225 ∨ v 25
  c7350 : ¬ v 372 ∨ ¬ v 230 ∨ v 26
  c7351 : ¬ v 372 ∨ ¬ v 235 ∨ v 27
  c7352 : ¬ v 372 ∨ ¬ v 240 ∨ v 28
  c7353 : ¬ v 372 ∨ ¬ v 244 ∨ v 29
  c7354 : ¬ v 372 ∨ ¬ v 248 ∨ v 30

structure Input55 (v : Nat → Prop) : Prop where
  c7355 : ¬ v 372 ∨ ¬ v 252 ∨ v 31
  c7356 : ¬ v 80 ∨ v 369 ∨ v 370 ∨ v 371 ∨ v 372
  c7357 : ¬ v 373 ∨ v 184
  c7358 : ¬ v 373 ∨ ¬ v 153 ∨ v 33
  c7359 : ¬ v 373 ∨ ¬ v 158 ∨ v 34
  c7360 : ¬ v 373 ∨ ¬ v 163 ∨ v 35
  c7361 : ¬ v 373 ∨ ¬ v 168 ∨ v 36
  c7362 : ¬ v 373 ∨ ¬ v 172 ∨ v 37
  c7363 : ¬ v 373 ∨ ¬ v 176 ∨ v 38
  c7364 : ¬ v 373 ∨ ¬ v 180 ∨ v 39
  c7365 : ¬ v 374 ∨ v 220
  c7366 : ¬ v 374 ∨ ¬ v 189 ∨ v 33
  c7367 : ¬ v 374 ∨ ¬ v 194 ∨ v 34
  c7368 : ¬ v 374 ∨ ¬ v 199 ∨ v 35
  c7369 : ¬ v 374 ∨ ¬ v 204 ∨ v 36
  c7370 : ¬ v 374 ∨ ¬ v 208 ∨ v 37
  c7371 : ¬ v 374 ∨ ¬ v 212 ∨ v 38
  c7372 : ¬ v 374 ∨ ¬ v 216 ∨ v 39
  c7373 : ¬ v 375 ∨ v 256
  c7374 : ¬ v 375 ∨ ¬ v 225 ∨ v 33
  c7375 : ¬ v 375 ∨ ¬ v 230 ∨ v 34
  c7376 : ¬ v 375 ∨ ¬ v 235 ∨ v 35
  c7377 : ¬ v 375 ∨ ¬ v 240 ∨ v 36
  c7378 : ¬ v 375 ∨ ¬ v 244 ∨ v 37
  c7379 : ¬ v 375 ∨ ¬ v 248 ∨ v 38
  c7380 : ¬ v 375 ∨ ¬ v 252 ∨ v 39
  c7381 : ¬ v 84 ∨ v 373 ∨ v 374 ∨ v 375
  c7382 : ¬ v 376 ∨ v 148
  c7383 : ¬ v 376 ∨ ¬ v 117 ∨ v 41
  c7384 : ¬ v 376 ∨ ¬ v 122 ∨ v 42
  c7385 : ¬ v 376 ∨ ¬ v 127 ∨ v 43
  c7386 : ¬ v 376 ∨ ¬ v 132 ∨ v 44
  c7387 : ¬ v 376 ∨ ¬ v 136 ∨ v 45
  c7389 : ¬ v 376 ∨ ¬ v 144 ∨ v 47
  c7390 : ¬ v 377 ∨ v 220
  c7391 : ¬ v 377 ∨ ¬ v 189 ∨ v 41
  c7392 : ¬ v 377 ∨ ¬ v 194 ∨ v 42
  c7393 : ¬ v 377 ∨ ¬ v 199 ∨ v 43
  c7394 : ¬ v 377 ∨ ¬ v 204 ∨ v 44
  c7395 : ¬ v 377 ∨ ¬ v 208 ∨ v 45
  c7396 : ¬ v 377 ∨ ¬ v 212 ∨ v 46
  c7397 : ¬ v 377 ∨ ¬ v 216 ∨ v 47
  c7398 : ¬ v 378 ∨ v 256
  c7399 : ¬ v 378 ∨ ¬ v 225 ∨ v 41
  c7400 : ¬ v 378 ∨ ¬ v 230 ∨ v 42
  c7401 : ¬ v 378 ∨ ¬ v 235 ∨ v 43
  c7402 : ¬ v 378 ∨ ¬ v 240 ∨ v 44
  c7403 : ¬ v 378 ∨ ¬ v 244 ∨ v 45
  c7404 : ¬ v 378 ∨ ¬ v 248 ∨ v 46
  c7405 : ¬ v 378 ∨ ¬ v 252 ∨ v 47
  c7406 : ¬ v 88 ∨ v 376 ∨ v 377 ∨ v 378
  c7407 : ¬ v 379 ∨ v 148
  c7408 : ¬ v 379 ∨ ¬ v 117 ∨ v 49
  c7409 : ¬ v 379 ∨ ¬ v 122 ∨ v 50
  c7410 : ¬ v 379 ∨ ¬ v 127 ∨ v 51
  c7411 : ¬ v 379 ∨ ¬ v 132 ∨ v 52
  c7412 : ¬ v 379 ∨ ¬ v 136 ∨ v 53
  c7413 : ¬ v 379 ∨ ¬ v 140 ∨ v 54
  c7414 : ¬ v 379 ∨ ¬ v 144 ∨ v 55
  c7415 : ¬ v 380 ∨ v 184
  c7416 : ¬ v 380 ∨ ¬ v 153 ∨ v 49
  c7417 : ¬ v 380 ∨ ¬ v 158 ∨ v 50
  c7418 : ¬ v 380 ∨ ¬ v 163 ∨ v 51
  c7419 : ¬ v 380 ∨ ¬ v 168 ∨ v 52
  c7420 : ¬ v 380 ∨ ¬ v 172 ∨ v 53
  c7421 : ¬ v 380 ∨ ¬ v 176 ∨ v 54
  c7422 : ¬ v 380 ∨ ¬ v 180 ∨ v 55
  c7423 : ¬ v 381 ∨ v 256
  c7424 : ¬ v 381 ∨ ¬ v 225 ∨ v 49
  c7425 : ¬ v 381 ∨ ¬ v 230 ∨ v 50
  c7426 : ¬ v 381 ∨ ¬ v 235 ∨ v 51
  c7427 : ¬ v 381 ∨ ¬ v 240 ∨ v 52
  c7428 : ¬ v 381 ∨ ¬ v 244 ∨ v 53
  c7429 : ¬ v 381 ∨ ¬ v 248 ∨ v 54
  c7430 : ¬ v 381 ∨ ¬ v 252 ∨ v 55
  c7431 : ¬ v 92 ∨ v 379 ∨ v 380 ∨ v 381
  c7432 : ¬ v 382 ∨ v 148
  c7433 : ¬ v 382 ∨ ¬ v 117 ∨ v 57
  c7434 : ¬ v 382 ∨ ¬ v 122 ∨ v 58
  c7435 : ¬ v 382 ∨ ¬ v 127 ∨ v 59

structure Input56 (v : Nat → Prop) : Prop where
  c7436 : ¬ v 382 ∨ ¬ v 132 ∨ v 60
  c7437 : ¬ v 382 ∨ ¬ v 136 ∨ v 61
  c7438 : ¬ v 382 ∨ ¬ v 140 ∨ v 62
  c7439 : ¬ v 382 ∨ ¬ v 144 ∨ v 63
  c7440 : ¬ v 383 ∨ v 184
  c7441 : ¬ v 383 ∨ ¬ v 153 ∨ v 57
  c7442 : ¬ v 383 ∨ ¬ v 158 ∨ v 58
  c7443 : ¬ v 383 ∨ ¬ v 163 ∨ v 59
  c7444 : ¬ v 383 ∨ ¬ v 168 ∨ v 60
  c7445 : ¬ v 383 ∨ ¬ v 172 ∨ v 61
  c7446 : ¬ v 383 ∨ ¬ v 176 ∨ v 62
  c7447 : ¬ v 383 ∨ ¬ v 180 ∨ v 63
  c7448 : ¬ v 384 ∨ v 220
  c7449 : ¬ v 384 ∨ ¬ v 189 ∨ v 57
  c7450 : ¬ v 384 ∨ ¬ v 194 ∨ v 58
  c7451 : ¬ v 384 ∨ ¬ v 199 ∨ v 59
  c7452 : ¬ v 384 ∨ ¬ v 204 ∨ v 60
  c7453 : ¬ v 384 ∨ ¬ v 208 ∨ v 61
  c7454 : ¬ v 384 ∨ ¬ v 212 ∨ v 62
  c7455 : ¬ v 384 ∨ ¬ v 216 ∨ v 63
  c7456 : ¬ v 96 ∨ v 382 ∨ v 383 ∨ v 384
  c7463 : ¬ v 98
  c7464 : ¬ v 99
  c7465 : ¬ v 100
  c7466 : ¬ v 101 ∨ ¬ v 102
  c7473 : ¬ v 103 ∨ v 98
  c7474 : ¬ v 104 ∨ v 99
  c7476 : ¬ v 105 ∨ ¬ v 107
  c7478 : ¬ v 106 ∨ ¬ v 107
  c7482 : ¬ v 107 ∨ v 98 ∨ v 102
  c7483 : ¬ v 108 ∨ v 99 ∨ v 103
  c7484 : ¬ v 109 ∨ ¬ v 110
  c7487 : ¬ v 110 ∨ ¬ v 111
  c7491 : ¬ v 111 ∨ v 98 ∨ v 102 ∨ v 106
  c7492 : ¬ v 112 ∨ v 99 ∨ v 103 ∨ v 107
  c7499 : ¬ v 258
  c7500 : ¬ v 259
  c7501 : ¬ v 260
  c7502 : ¬ v 261 ∨ ¬ v 262
  c7509 : ¬ v 263 ∨ v 258
  c7510 : ¬ v 264 ∨ v 259
  c7511 : ¬ v 265 ∨ ¬ v 266
  c7512 : ¬ v 265 ∨ ¬ v 267
  c7514 : ¬ v 266 ∨ ¬ v 267
  c7518 : ¬ v 267 ∨ v 258 ∨ v 262
  c7519 : ¬ v 268 ∨ v 259 ∨ v 263
  c7521 : ¬ v 269 ∨ ¬ v 271
  c7523 : ¬ v 270 ∨ ¬ v 271
  c7527 : ¬ v 271 ∨ v 258 ∨ v 262 ∨ v 266
  c7528 : ¬ v 272 ∨ v 259 ∨ v 263 ∨ v 267

structure Inputs (v : Nat → Prop) : Prop where
  g0 : Input0 v
  g1 : Input1 v
  g2 : Input2 v
  g3 : Input3 v
  g4 : Input4 v
  g5 : Input5 v
  g6 : Input6 v
  g7 : Input7 v
  g8 : Input8 v
  g9 : Input9 v
  g10 : Input10 v
  g11 : Input11 v
  g12 : Input12 v
  g13 : Input13 v
  g14 : Input14 v
  g15 : Input15 v
  g16 : Input16 v
  g17 : Input17 v
  g18 : Input18 v
  g19 : Input19 v
  g20 : Input20 v
  g21 : Input21 v
  g22 : Input22 v
  g23 : Input23 v
  g24 : Input24 v
  g25 : Input25 v
  g26 : Input26 v
  g27 : Input27 v
  g28 : Input28 v
  g29 : Input29 v
  g30 : Input30 v
  g31 : Input31 v
  g32 : Input32 v
  g33 : Input33 v
  g34 : Input34 v
  g35 : Input35 v
  g36 : Input36 v
  g37 : Input37 v
  g38 : Input38 v
  g39 : Input39 v
  g40 : Input40 v
  g41 : Input41 v
  g42 : Input42 v
  g43 : Input43 v
  g44 : Input44 v
  g45 : Input45 v
  g46 : Input46 v
  g47 : Input47 v
  g48 : Input48 v
  g49 : Input49 v
  g50 : Input50 v
  g51 : Input51 v
  g52 : Input52 v
  g53 : Input53 v
  g54 : Input54 v
  g55 : Input55 v
  g56 : Input56 v

end Cached8101.EightSquare
