import PEqualNP.Defs

namespace Cached8101.AX1Trace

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

theorem u14x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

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

theorem u15x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (n16 rest)))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p18 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => rest))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (n19 rest)))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (n20 rest)))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (n22 rest)))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (n24 rest)))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (Or.elim rest n29 (fun rest => (Or.elim rest n30 (fun rest => (Or.elim rest n31 (fun rest => (Or.elim rest n32 (fun rest => (n33 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u35x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (False.elim (n34 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u42x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) (n40 : ¬ p40) (n41 : ¬ p41) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (Or.elim rest (fun x => False.elim (n39 x)) (fun rest => (Or.elim rest (fun x => False.elim (n40 x)) (fun rest => (False.elim (n41 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c4 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10
  c5 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12
  c6 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6
  c7 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8
  c8 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10
  c9 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12
  c10 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c11 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c12 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c13 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10
  c14 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12
  c15 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12
  c16 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 14
  c17 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 15
  c18 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 16
  c19 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17
  c20 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 18
  c21 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 14 ∨ ¬ v 15
  c22 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 14 ∨ ¬ v 16
  c23 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 17
  c24 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 18
  c25 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 16
  c26 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17
  c27 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 18
  c28 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 17
  c29 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 18
  c30 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 18
  c31 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 20
  c32 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 21
  c33 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 19 ∨ ¬ v 22
  c34 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 19 ∨ ¬ v 23
  c35 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 24
  c36 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21
  c37 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 22
  c38 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 23
  c39 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 20 ∨ ¬ v 24
  c40 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 21 ∨ ¬ v 22
  c41 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 23
  c42 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 21 ∨ ¬ v 24
  c43 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 23
  c44 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 24
  c45 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 24
  c46 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 25 ∨ ¬ v 26
  c47 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 25 ∨ ¬ v 27
  c48 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 25 ∨ ¬ v 28
  c49 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 29
  c50 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 30
  c51 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 27
  c52 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 28
  c53 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 26 ∨ ¬ v 29
  c54 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 30
  c55 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 27 ∨ ¬ v 28
  c56 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 27 ∨ ¬ v 29
  c57 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 30
  c58 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 28 ∨ ¬ v 29
  c59 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 28 ∨ ¬ v 30
  c60 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 30
  c61 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 31 ∨ ¬ v 32
  c62 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 31 ∨ ¬ v 33
  c63 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 34
  c64 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 35
  c65 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 36
  c66 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 32 ∨ ¬ v 33
  c67 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 34
  c68 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 35
  c69 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 36
  c70 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 34
  c71 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 35
  c72 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 36
  c73 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 35
  c74 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 34 ∨ ¬ v 36
  c75 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 36
  c76 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 38
  c77 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 39
  c78 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 40
  c79 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 41
  c80 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 42

structure Input1 (v : Nat → Prop) : Prop where
  c81 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 39
  c82 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 40
  c83 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 41
  c84 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 42
  c85 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 39 ∨ ¬ v 40
  c86 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 41
  c87 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 42
  c88 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 41
  c89 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 42
  c90 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 42
  c91 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 14
  c92 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 15
  c93 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 16
  c94 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 17
  c95 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 18
  c96 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 15
  c97 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 16
  c98 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 17
  c99 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 18
  c100 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 16
  c101 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 17
  c102 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 18
  c103 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 17
  c104 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 18
  c105 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 18
  c106 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20
  c107 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21
  c108 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 22
  c109 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23
  c110 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 24
  c111 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21
  c112 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 22
  c113 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23
  c114 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 24
  c115 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 22
  c116 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23
  c117 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 24
  c118 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 23
  c119 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 24
  c120 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 24
  c121 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26
  c122 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27
  c123 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28
  c124 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29
  c125 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 25 ∨ ¬ v 30
  c126 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27
  c127 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28
  c128 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29
  c129 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 30
  c130 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28
  c131 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 29
  c132 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30
  c133 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29
  c134 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30
  c135 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30
  c136 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 31 ∨ ¬ v 32
  c137 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 33
  c138 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 34
  c139 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 35
  c140 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 36
  c141 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 33
  c142 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 32 ∨ ¬ v 34
  c143 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 35
  c144 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 36
  c145 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 34
  c146 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 35
  c147 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36
  c148 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 35
  c149 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 34 ∨ ¬ v 36
  c150 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 36
  c151 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 37 ∨ ¬ v 38
  c152 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 39
  c153 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40
  c154 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 41
  c155 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 42
  c156 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 39
  c157 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 40
  c158 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 41
  c159 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 38 ∨ ¬ v 42
  c160 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 40

structure Input2 (v : Nat → Prop) : Prop where
  c161 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 41
  c162 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 39 ∨ ¬ v 42
  c163 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 41
  c164 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 42
  c165 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 42
  c166 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 20
  c167 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 21
  c168 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 22
  c169 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 23
  c170 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 24
  c171 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 21
  c172 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 22
  c173 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 23
  c174 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 24
  c175 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 22
  c176 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 23
  c177 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 24
  c178 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 23
  c179 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 24
  c180 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 24
  c181 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 26
  c182 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 27
  c183 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 28
  c184 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 29
  c185 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 30
  c186 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 27
  c187 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 28
  c188 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 29
  c189 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 30
  c190 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 28
  c191 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 27 ∨ ¬ v 29
  c192 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 27 ∨ ¬ v 30
  c193 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 28 ∨ ¬ v 29
  c194 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 30
  c195 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 30
  c196 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 32
  c197 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 33
  c198 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 34
  c199 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 35
  c200 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36
  c201 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 33
  c202 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 34
  c203 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 35
  c205 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 34
  c206 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 35
  c207 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 36
  c208 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 35
  c209 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36
  c210 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 36
  c211 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 38
  c212 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 37 ∨ ¬ v 39
  c213 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 40
  c214 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 37 ∨ ¬ v 41
  c215 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 42
  c216 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 39
  c217 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40
  c218 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 41
  c219 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 42
  c220 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 40
  c221 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 39 ∨ ¬ v 41
  c222 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 42
  c223 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 40 ∨ ¬ v 41
  c224 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 40 ∨ ¬ v 42
  c225 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42
  c226 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 26
  c227 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 27
  c228 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 28
  c229 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 29
  c230 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 30
  c231 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 27
  c232 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 28
  c233 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 29
  c234 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 30
  c235 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 28
  c236 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 29
  c237 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 30
  c238 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 29
  c239 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 30
  c240 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 30
  c241 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 32

structure Input3 (v : Nat → Prop) : Prop where
  c242 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 33
  c243 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 31 ∨ ¬ v 34
  c244 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 35
  c245 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 36
  c246 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 33
  c247 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 32 ∨ ¬ v 34
  c248 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 32 ∨ ¬ v 35
  c249 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 36
  c250 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 34
  c251 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 35
  c252 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 36
  c253 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 34 ∨ ¬ v 35
  c254 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 36
  c255 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 36
  c256 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 38
  c257 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 39
  c258 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 37 ∨ ¬ v 40
  c259 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 41
  c260 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 42
  c261 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 39
  c262 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 40
  c263 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 41
  c264 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 42
  c265 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 40
  c266 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 41
  c267 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 42
  c268 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 40 ∨ ¬ v 41
  c269 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 42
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
  c306 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 39
  c307 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 40
  c308 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 41
  c309 : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 42
  c310 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 40
  c311 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 41
  c312 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 42
  c313 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 41
  c314 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 42
  c315 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 42
  c322 : v 49
  c323 : ¬ v 50
  c324 : ¬ v 51
  c325 : ¬ v 52
  c326 : ¬ v 53
  c327 : ¬ v 54
  c328 : ¬ v 55

structure Input4 (v : Nat → Prop) : Prop where
  c329 : ¬ v 56
  c330 : v 57 ∨ v 58 ∨ v 59 ∨ v 60
  c332 : v 68 ∨ v 69 ∨ v 70 ∨ v 71
  c334 : ¬ v 68 ∨ v 61
  c336 : ¬ v 69 ∨ v 50
  c337 : ¬ v 70 ∨ v 66
  c338 : ¬ v 70 ∨ v 62
  c339 : ¬ v 71 ∨ v 67
  c340 : ¬ v 71 ∨ v 63
  c341 : ¬ v 57 ∨ v 61
  c343 : ¬ v 57 ∨ ¬ v 73 ∨ v 3
  c344 : ¬ v 57 ∨ ¬ v 74 ∨ v 13
  c345 : ¬ v 57 ∨ ¬ v 75 ∨ v 19
  c346 : ¬ v 57 ∨ ¬ v 76 ∨ v 25
  c347 : ¬ v 57 ∨ ¬ v 77 ∨ v 31
  c348 : ¬ v 57 ∨ ¬ v 78 ∨ v 37
  c349 : ¬ v 58 ∨ v 50
  c357 : ¬ v 59 ∨ v 62
  c358 : ¬ v 59 ∨ ¬ v 80
  c359 : ¬ v 59 ∨ ¬ v 81 ∨ v 3
  c360 : ¬ v 59 ∨ ¬ v 82 ∨ v 13
  c361 : ¬ v 59 ∨ ¬ v 83 ∨ v 19
  c362 : ¬ v 59 ∨ ¬ v 84 ∨ v 25
  c363 : ¬ v 59 ∨ ¬ v 85 ∨ v 31
  c364 : ¬ v 59 ∨ ¬ v 86 ∨ v 37
  c365 : ¬ v 60 ∨ v 63
  c366 : ¬ v 60 ∨ ¬ v 87
  c367 : ¬ v 60 ∨ ¬ v 88 ∨ v 3
  c368 : ¬ v 60 ∨ ¬ v 89 ∨ v 13
  c369 : ¬ v 60 ∨ ¬ v 90 ∨ v 19
  c370 : ¬ v 60 ∨ ¬ v 91 ∨ v 25
  c371 : ¬ v 60 ∨ ¬ v 92 ∨ v 31
  c372 : ¬ v 60 ∨ ¬ v 93 ∨ v 37
  c373 : ¬ v 94 ∨ v 61
  c374 : ¬ v 94 ∨ ¬ v 73
  c381 : ¬ v 100 ∨ v 50
  c389 : ¬ v 106 ∨ v 62
  c390 : ¬ v 106 ∨ ¬ v 81
  c391 : ¬ v 106 ∨ ¬ v 80 ∨ v 3
  c392 : ¬ v 106 ∨ ¬ v 107 ∨ v 4
  c393 : ¬ v 106 ∨ ¬ v 108 ∨ v 6
  c394 : ¬ v 106 ∨ ¬ v 109 ∨ v 8
  c395 : ¬ v 106 ∨ ¬ v 110 ∨ v 10
  c396 : ¬ v 106 ∨ ¬ v 111 ∨ v 12
  c397 : ¬ v 112 ∨ v 63
  c398 : ¬ v 112 ∨ ¬ v 88
  c399 : ¬ v 112 ∨ ¬ v 87 ∨ v 3
  c400 : ¬ v 112 ∨ ¬ v 113 ∨ v 4
  c401 : ¬ v 112 ∨ ¬ v 114 ∨ v 6
  c402 : ¬ v 112 ∨ ¬ v 115 ∨ v 8
  c403 : ¬ v 112 ∨ ¬ v 116 ∨ v 10
  c405 : v 3 ∨ v 94 ∨ v 100 ∨ v 106 ∨ v 112
  c406 : ¬ v 118 ∨ v 61
  c407 : ¬ v 118 ∨ ¬ v 74
  c414 : ¬ v 119 ∨ v 50
  c422 : ¬ v 120 ∨ v 62
  c423 : ¬ v 120 ∨ ¬ v 82
  c424 : ¬ v 120 ∨ ¬ v 80 ∨ v 13
  c425 : ¬ v 120 ∨ ¬ v 107 ∨ v 14
  c426 : ¬ v 120 ∨ ¬ v 108 ∨ v 15
  c430 : ¬ v 121 ∨ v 63
  c431 : ¬ v 121 ∨ ¬ v 89
  c432 : ¬ v 121 ∨ ¬ v 87 ∨ v 13
  c433 : ¬ v 121 ∨ ¬ v 113 ∨ v 14
  c434 : ¬ v 121 ∨ ¬ v 114 ∨ v 15
  c435 : ¬ v 121 ∨ ¬ v 115 ∨ v 16
  c436 : ¬ v 121 ∨ ¬ v 116 ∨ v 17
  c437 : ¬ v 121 ∨ ¬ v 117 ∨ v 18
  c438 : v 13 ∨ v 118 ∨ v 119 ∨ v 120 ∨ v 121
  c439 : ¬ v 122 ∨ v 61
  c440 : ¬ v 122 ∨ ¬ v 75
  c447 : ¬ v 123 ∨ v 50
  c455 : ¬ v 124 ∨ v 62
  c456 : ¬ v 124 ∨ ¬ v 83
  c457 : ¬ v 124 ∨ ¬ v 80 ∨ v 19
  c460 : ¬ v 124 ∨ ¬ v 109 ∨ v 22
  c461 : ¬ v 124 ∨ ¬ v 110 ∨ v 23
  c462 : ¬ v 124 ∨ ¬ v 111 ∨ v 24
  c463 : ¬ v 125 ∨ v 63
  c464 : ¬ v 125 ∨ ¬ v 90

structure Input5 (v : Nat → Prop) : Prop where
  c465 : ¬ v 125 ∨ ¬ v 87 ∨ v 19
  c466 : ¬ v 125 ∨ ¬ v 113 ∨ v 20
  c467 : ¬ v 125 ∨ ¬ v 114 ∨ v 21
  c468 : ¬ v 125 ∨ ¬ v 115 ∨ v 22
  c471 : v 19 ∨ v 122 ∨ v 123 ∨ v 124 ∨ v 125
  c472 : ¬ v 126 ∨ v 61
  c473 : ¬ v 126 ∨ ¬ v 76
  c480 : ¬ v 127 ∨ v 50
  c488 : ¬ v 128 ∨ v 62
  c489 : ¬ v 128 ∨ ¬ v 84
  c490 : ¬ v 128 ∨ ¬ v 80 ∨ v 25
  c492 : ¬ v 128 ∨ ¬ v 108 ∨ v 27
  c493 : ¬ v 128 ∨ ¬ v 109 ∨ v 28
  c494 : ¬ v 128 ∨ ¬ v 110 ∨ v 29
  c496 : ¬ v 129 ∨ v 63
  c497 : ¬ v 129 ∨ ¬ v 91
  c499 : ¬ v 129 ∨ ¬ v 113 ∨ v 26
  c501 : ¬ v 129 ∨ ¬ v 115 ∨ v 28
  c502 : ¬ v 129 ∨ ¬ v 116 ∨ v 29
  c504 : v 25 ∨ v 126 ∨ v 127 ∨ v 128 ∨ v 129
  c505 : ¬ v 130 ∨ v 61
  c506 : ¬ v 130 ∨ ¬ v 77
  c513 : ¬ v 131 ∨ v 50
  c521 : ¬ v 132 ∨ v 62
  c522 : ¬ v 132 ∨ ¬ v 85
  c525 : ¬ v 132 ∨ ¬ v 108 ∨ v 33
  c527 : ¬ v 132 ∨ ¬ v 110 ∨ v 35
  c529 : ¬ v 133 ∨ v 63
  c530 : ¬ v 133 ∨ ¬ v 92
  c534 : ¬ v 133 ∨ ¬ v 115 ∨ v 34
  c535 : ¬ v 133 ∨ ¬ v 116 ∨ v 35
  c537 : v 31 ∨ v 130 ∨ v 131 ∨ v 132 ∨ v 133
  c538 : ¬ v 134 ∨ v 61
  c539 : ¬ v 134 ∨ ¬ v 78
  c546 : ¬ v 135 ∨ v 50
  c554 : ¬ v 136 ∨ v 62
  c555 : ¬ v 136 ∨ ¬ v 86
  c556 : ¬ v 136 ∨ ¬ v 80 ∨ v 37
  c557 : ¬ v 136 ∨ ¬ v 107 ∨ v 38
  c558 : ¬ v 136 ∨ ¬ v 108 ∨ v 39
  c559 : ¬ v 136 ∨ ¬ v 109 ∨ v 40
  c562 : ¬ v 137 ∨ v 63
  c563 : ¬ v 137 ∨ ¬ v 93
  c564 : ¬ v 137 ∨ ¬ v 87 ∨ v 37
  c565 : ¬ v 137 ∨ ¬ v 113 ∨ v 38
  c566 : ¬ v 137 ∨ ¬ v 114 ∨ v 39
  c567 : ¬ v 137 ∨ ¬ v 115 ∨ v 40
  c568 : ¬ v 137 ∨ ¬ v 116 ∨ v 41
  c570 : v 37 ∨ v 134 ∨ v 135 ∨ v 136 ∨ v 137
  c571 : v 138 ∨ v 139 ∨ v 140 ∨ v 141
  c573 : v 142 ∨ v 143 ∨ v 144 ∨ v 145
  c575 : ¬ v 142 ∨ v 73
  c577 : ¬ v 143 ∨ v 51
  c578 : ¬ v 144 ∨ v 66
  c579 : ¬ v 144 ∨ v 81
  c580 : ¬ v 145 ∨ v 67
  c581 : ¬ v 145 ∨ v 88
  c582 : ¬ v 138 ∨ v 73
  c584 : ¬ v 138 ∨ ¬ v 61 ∨ v 2
  c585 : ¬ v 138 ∨ ¬ v 74 ∨ v 14
  c586 : ¬ v 138 ∨ ¬ v 75 ∨ v 20
  c587 : ¬ v 138 ∨ ¬ v 76 ∨ v 26
  c588 : ¬ v 138 ∨ ¬ v 77 ∨ v 32
  c589 : ¬ v 138 ∨ ¬ v 78 ∨ v 38
  c590 : ¬ v 139 ∨ v 51
  c598 : ¬ v 140 ∨ v 81
  c599 : ¬ v 140 ∨ ¬ v 107
  c600 : ¬ v 140 ∨ ¬ v 62 ∨ v 2
  c601 : ¬ v 140 ∨ ¬ v 82 ∨ v 14
  c602 : ¬ v 140 ∨ ¬ v 83 ∨ v 20
  c603 : ¬ v 140 ∨ ¬ v 84 ∨ v 26
  c604 : ¬ v 140 ∨ ¬ v 85 ∨ v 32
  c605 : ¬ v 140 ∨ ¬ v 86 ∨ v 38
  c606 : ¬ v 141 ∨ v 88
  c607 : ¬ v 141 ∨ ¬ v 113
  c608 : ¬ v 141 ∨ ¬ v 63 ∨ v 2
  c609 : ¬ v 141 ∨ ¬ v 89 ∨ v 14
  c610 : ¬ v 141 ∨ ¬ v 90 ∨ v 20
  c611 : ¬ v 141 ∨ ¬ v 91 ∨ v 26
  c612 : ¬ v 141 ∨ ¬ v 92 ∨ v 32

structure Input6 (v : Nat → Prop) : Prop where
  c613 : ¬ v 141 ∨ ¬ v 93 ∨ v 38
  c614 : ¬ v 146 ∨ v 73
  c615 : ¬ v 146 ∨ ¬ v 61
  c622 : ¬ v 147 ∨ v 51
  c630 : ¬ v 148 ∨ v 81
  c631 : ¬ v 148 ∨ ¬ v 62
  c632 : ¬ v 148 ∨ ¬ v 80 ∨ v 1
  c633 : ¬ v 148 ∨ ¬ v 107 ∨ v 2
  c634 : ¬ v 148 ∨ ¬ v 108 ∨ v 5
  c635 : ¬ v 148 ∨ ¬ v 109 ∨ v 7
  c638 : ¬ v 149 ∨ v 88
  c639 : ¬ v 149 ∨ ¬ v 63
  c640 : ¬ v 149 ∨ ¬ v 87 ∨ v 1
  c641 : ¬ v 149 ∨ ¬ v 113 ∨ v 2
  c642 : ¬ v 149 ∨ ¬ v 114 ∨ v 5
  c643 : ¬ v 149 ∨ ¬ v 115 ∨ v 7
  c644 : ¬ v 149 ∨ ¬ v 116 ∨ v 9
  c646 : v 2 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149
  c647 : ¬ v 150 ∨ v 73
  c648 : ¬ v 150 ∨ ¬ v 74
  c655 : ¬ v 151 ∨ v 51
  c663 : ¬ v 152 ∨ v 81
  c664 : ¬ v 152 ∨ ¬ v 82
  c665 : ¬ v 152 ∨ ¬ v 80 ∨ v 13
  c666 : ¬ v 152 ∨ ¬ v 107 ∨ v 14
  c667 : ¬ v 152 ∨ ¬ v 108 ∨ v 15
  c668 : ¬ v 152 ∨ ¬ v 109 ∨ v 16
  c669 : ¬ v 152 ∨ ¬ v 110 ∨ v 17
  c670 : ¬ v 152 ∨ ¬ v 111 ∨ v 18
  c671 : ¬ v 153 ∨ v 88
  c672 : ¬ v 153 ∨ ¬ v 89
  c673 : ¬ v 153 ∨ ¬ v 87 ∨ v 13
  c674 : ¬ v 153 ∨ ¬ v 113 ∨ v 14
  c675 : ¬ v 153 ∨ ¬ v 114 ∨ v 15
  c676 : ¬ v 153 ∨ ¬ v 115 ∨ v 16
  c677 : ¬ v 153 ∨ ¬ v 116 ∨ v 17
  c678 : ¬ v 153 ∨ ¬ v 117 ∨ v 18
  c679 : v 14 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153
  c680 : ¬ v 154 ∨ v 73
  c681 : ¬ v 154 ∨ ¬ v 75
  c688 : ¬ v 155 ∨ v 51
  c696 : ¬ v 156 ∨ v 81
  c697 : ¬ v 156 ∨ ¬ v 83
  c698 : ¬ v 156 ∨ ¬ v 80 ∨ v 19
  c699 : ¬ v 156 ∨ ¬ v 107 ∨ v 20
  c700 : ¬ v 156 ∨ ¬ v 108 ∨ v 21
  c701 : ¬ v 156 ∨ ¬ v 109 ∨ v 22
  c702 : ¬ v 156 ∨ ¬ v 110 ∨ v 23
  c704 : ¬ v 157 ∨ v 88
  c705 : ¬ v 157 ∨ ¬ v 90
  c706 : ¬ v 157 ∨ ¬ v 87 ∨ v 19
  c707 : ¬ v 157 ∨ ¬ v 113 ∨ v 20
  c709 : ¬ v 157 ∨ ¬ v 115 ∨ v 22
  c710 : ¬ v 157 ∨ ¬ v 116 ∨ v 23
  c712 : v 20 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157
  c713 : ¬ v 158 ∨ v 73
  c714 : ¬ v 158 ∨ ¬ v 76
  c721 : ¬ v 159 ∨ v 51
  c729 : ¬ v 160 ∨ v 81
  c730 : ¬ v 160 ∨ ¬ v 84
  c731 : ¬ v 160 ∨ ¬ v 80 ∨ v 25
  c734 : ¬ v 160 ∨ ¬ v 109 ∨ v 28
  c735 : ¬ v 160 ∨ ¬ v 110 ∨ v 29
  c737 : ¬ v 161 ∨ v 88
  c738 : ¬ v 161 ∨ ¬ v 91
  c739 : ¬ v 161 ∨ ¬ v 87 ∨ v 25
  c742 : ¬ v 161 ∨ ¬ v 115 ∨ v 28
  c743 : ¬ v 161 ∨ ¬ v 116 ∨ v 29
  c744 : ¬ v 161 ∨ ¬ v 117 ∨ v 30
  c745 : v 26 ∨ v 158 ∨ v 159 ∨ v 160 ∨ v 161
  c746 : ¬ v 162 ∨ v 73
  c747 : ¬ v 162 ∨ ¬ v 77
  c754 : ¬ v 163 ∨ v 51
  c762 : ¬ v 164 ∨ v 81
  c763 : ¬ v 164 ∨ ¬ v 85
  c764 : ¬ v 164 ∨ ¬ v 80 ∨ v 31
  c766 : ¬ v 164 ∨ ¬ v 108 ∨ v 33
  c769 : ¬ v 164 ∨ ¬ v 111 ∨ v 36
  c770 : ¬ v 165 ∨ v 88
  c771 : ¬ v 165 ∨ ¬ v 92

structure Input7 (v : Nat → Prop) : Prop where
  c772 : ¬ v 165 ∨ ¬ v 87 ∨ v 31
  c774 : ¬ v 165 ∨ ¬ v 114 ∨ v 33
  c775 : ¬ v 165 ∨ ¬ v 115 ∨ v 34
  c776 : ¬ v 165 ∨ ¬ v 116 ∨ v 35
  c778 : v 32 ∨ v 162 ∨ v 163 ∨ v 164 ∨ v 165
  c779 : ¬ v 166 ∨ v 73
  c780 : ¬ v 166 ∨ ¬ v 78
  c787 : ¬ v 167 ∨ v 51
  c795 : ¬ v 168 ∨ v 81
  c796 : ¬ v 168 ∨ ¬ v 86
  c797 : ¬ v 168 ∨ ¬ v 80 ∨ v 37
  c798 : ¬ v 168 ∨ ¬ v 107 ∨ v 38
  c799 : ¬ v 168 ∨ ¬ v 108 ∨ v 39
  c800 : ¬ v 168 ∨ ¬ v 109 ∨ v 40
  c801 : ¬ v 168 ∨ ¬ v 110 ∨ v 41
  c802 : ¬ v 168 ∨ ¬ v 111 ∨ v 42
  c803 : ¬ v 169 ∨ v 88
  c804 : ¬ v 169 ∨ ¬ v 93
  c805 : ¬ v 169 ∨ ¬ v 87 ∨ v 37
  c806 : ¬ v 169 ∨ ¬ v 113 ∨ v 38
  c807 : ¬ v 169 ∨ ¬ v 114 ∨ v 39
  c808 : ¬ v 169 ∨ ¬ v 115 ∨ v 40
  c809 : ¬ v 169 ∨ ¬ v 116 ∨ v 41
  c811 : v 38 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169
  c812 : v 170 ∨ v 171 ∨ v 172 ∨ v 173
  c814 : v 174 ∨ v 175 ∨ v 176 ∨ v 177
  c816 : ¬ v 174 ∨ v 74
  c818 : ¬ v 175 ∨ v 52
  c819 : ¬ v 176 ∨ v 66
  c820 : ¬ v 176 ∨ v 82
  c821 : ¬ v 177 ∨ v 67
  c822 : ¬ v 177 ∨ v 89
  c823 : ¬ v 170 ∨ v 74
  c825 : ¬ v 170 ∨ ¬ v 61 ∨ v 5
  c826 : ¬ v 170 ∨ ¬ v 73 ∨ v 6
  c827 : ¬ v 170 ∨ ¬ v 75 ∨ v 21
  c828 : ¬ v 170 ∨ ¬ v 76 ∨ v 27
  c829 : ¬ v 170 ∨ ¬ v 77 ∨ v 33
  c830 : ¬ v 170 ∨ ¬ v 78 ∨ v 39
  c831 : ¬ v 171 ∨ v 52
  c839 : ¬ v 172 ∨ v 82
  c840 : ¬ v 172 ∨ ¬ v 108
  c841 : ¬ v 172 ∨ ¬ v 62 ∨ v 5
  c842 : ¬ v 172 ∨ ¬ v 81 ∨ v 6
  c843 : ¬ v 172 ∨ ¬ v 83 ∨ v 21
  c844 : ¬ v 172 ∨ ¬ v 84 ∨ v 27
  c845 : ¬ v 172 ∨ ¬ v 85 ∨ v 33
  c846 : ¬ v 172 ∨ ¬ v 86 ∨ v 39
  c847 : ¬ v 173 ∨ v 89
  c848 : ¬ v 173 ∨ ¬ v 114
  c849 : ¬ v 173 ∨ ¬ v 63 ∨ v 5
  c850 : ¬ v 173 ∨ ¬ v 88 ∨ v 6
  c851 : ¬ v 173 ∨ ¬ v 90 ∨ v 21
  c852 : ¬ v 173 ∨ ¬ v 91 ∨ v 27
  c853 : ¬ v 173 ∨ ¬ v 92 ∨ v 33
  c854 : ¬ v 173 ∨ ¬ v 93 ∨ v 39
  c855 : ¬ v 178 ∨ v 74
  c856 : ¬ v 178 ∨ ¬ v 61
  c863 : ¬ v 179 ∨ v 52
  c871 : ¬ v 180 ∨ v 82
  c872 : ¬ v 180 ∨ ¬ v 62
  c873 : ¬ v 180 ∨ ¬ v 80 ∨ v 1
  c874 : ¬ v 180 ∨ ¬ v 107 ∨ v 2
  c875 : ¬ v 180 ∨ ¬ v 108 ∨ v 5
  c876 : ¬ v 180 ∨ ¬ v 109 ∨ v 7
  c877 : ¬ v 180 ∨ ¬ v 110 ∨ v 9
  c878 : ¬ v 180 ∨ ¬ v 111 ∨ v 11
  c879 : ¬ v 181 ∨ v 89
  c880 : ¬ v 181 ∨ ¬ v 63
  c881 : ¬ v 181 ∨ ¬ v 87 ∨ v 1
  c882 : ¬ v 181 ∨ ¬ v 113 ∨ v 2
  c883 : ¬ v 181 ∨ ¬ v 114 ∨ v 5
  c884 : ¬ v 181 ∨ ¬ v 115 ∨ v 7
  c885 : ¬ v 181 ∨ ¬ v 116 ∨ v 9
  c886 : ¬ v 181 ∨ ¬ v 117 ∨ v 11
  c887 : v 5 ∨ v 178 ∨ v 179 ∨ v 180 ∨ v 181
  c888 : ¬ v 182 ∨ v 74
  c889 : ¬ v 182 ∨ ¬ v 73
  c896 : ¬ v 183 ∨ v 52
  c904 : ¬ v 184 ∨ v 82

structure Input8 (v : Nat → Prop) : Prop where
  c905 : ¬ v 184 ∨ ¬ v 81
  c906 : ¬ v 184 ∨ ¬ v 80 ∨ v 3
  c907 : ¬ v 184 ∨ ¬ v 107 ∨ v 4
  c908 : ¬ v 184 ∨ ¬ v 108 ∨ v 6
  c909 : ¬ v 184 ∨ ¬ v 109 ∨ v 8
  c910 : ¬ v 184 ∨ ¬ v 110 ∨ v 10
  c912 : ¬ v 185 ∨ v 89
  c913 : ¬ v 185 ∨ ¬ v 88
  c914 : ¬ v 185 ∨ ¬ v 87 ∨ v 3
  c915 : ¬ v 185 ∨ ¬ v 113 ∨ v 4
  c916 : ¬ v 185 ∨ ¬ v 114 ∨ v 6
  c917 : ¬ v 185 ∨ ¬ v 115 ∨ v 8
  c918 : ¬ v 185 ∨ ¬ v 116 ∨ v 10
  c919 : ¬ v 185 ∨ ¬ v 117 ∨ v 12
  c920 : v 6 ∨ v 182 ∨ v 183 ∨ v 184 ∨ v 185
  c921 : ¬ v 186 ∨ v 74
  c922 : ¬ v 186 ∨ ¬ v 75
  c929 : ¬ v 187 ∨ v 52
  c937 : ¬ v 188 ∨ v 82
  c938 : ¬ v 188 ∨ ¬ v 83
  c939 : ¬ v 188 ∨ ¬ v 80 ∨ v 19
  c940 : ¬ v 188 ∨ ¬ v 107 ∨ v 20
  c941 : ¬ v 188 ∨ ¬ v 108 ∨ v 21
  c942 : ¬ v 188 ∨ ¬ v 109 ∨ v 22
  c943 : ¬ v 188 ∨ ¬ v 110 ∨ v 23
  c944 : ¬ v 188 ∨ ¬ v 111 ∨ v 24
  c945 : ¬ v 189 ∨ v 89
  c946 : ¬ v 189 ∨ ¬ v 90
  c947 : ¬ v 189 ∨ ¬ v 87 ∨ v 19
  c948 : ¬ v 189 ∨ ¬ v 113 ∨ v 20
  c950 : ¬ v 189 ∨ ¬ v 115 ∨ v 22
  c951 : ¬ v 189 ∨ ¬ v 116 ∨ v 23
  c952 : ¬ v 189 ∨ ¬ v 117 ∨ v 24
  c953 : v 21 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189
  c954 : ¬ v 190 ∨ v 74
  c955 : ¬ v 190 ∨ ¬ v 76
  c962 : ¬ v 191 ∨ v 52
  c970 : ¬ v 192 ∨ v 82
  c971 : ¬ v 192 ∨ ¬ v 84
  c972 : ¬ v 192 ∨ ¬ v 80 ∨ v 25
  c974 : ¬ v 192 ∨ ¬ v 108 ∨ v 27
  c975 : ¬ v 192 ∨ ¬ v 109 ∨ v 28
  c976 : ¬ v 192 ∨ ¬ v 110 ∨ v 29
  c977 : ¬ v 192 ∨ ¬ v 111 ∨ v 30
  c978 : ¬ v 193 ∨ v 89
  c979 : ¬ v 193 ∨ ¬ v 91
  c980 : ¬ v 193 ∨ ¬ v 87 ∨ v 25
  c981 : ¬ v 193 ∨ ¬ v 113 ∨ v 26
  c983 : ¬ v 193 ∨ ¬ v 115 ∨ v 28
  c984 : ¬ v 193 ∨ ¬ v 116 ∨ v 29
  c986 : v 27 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193
  c987 : ¬ v 194 ∨ v 74
  c988 : ¬ v 194 ∨ ¬ v 77
  c995 : ¬ v 195 ∨ v 52
  c1003 : ¬ v 196 ∨ v 82
  c1004 : ¬ v 196 ∨ ¬ v 85
  c1006 : ¬ v 196 ∨ ¬ v 107 ∨ v 32
  c1007 : ¬ v 196 ∨ ¬ v 108 ∨ v 33
  c1009 : ¬ v 196 ∨ ¬ v 110 ∨ v 35
  c1010 : ¬ v 196 ∨ ¬ v 111 ∨ v 36
  c1011 : ¬ v 197 ∨ v 89
  c1012 : ¬ v 197 ∨ ¬ v 92
  c1014 : ¬ v 197 ∨ ¬ v 113 ∨ v 32
  c1016 : ¬ v 197 ∨ ¬ v 115 ∨ v 34
  c1017 : ¬ v 197 ∨ ¬ v 116 ∨ v 35
  c1018 : ¬ v 197 ∨ ¬ v 117 ∨ v 36
  c1019 : v 33 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197
  c1020 : ¬ v 198 ∨ v 74
  c1021 : ¬ v 198 ∨ ¬ v 78
  c1028 : ¬ v 199 ∨ v 52
  c1036 : ¬ v 200 ∨ v 82
  c1037 : ¬ v 200 ∨ ¬ v 86
  c1038 : ¬ v 200 ∨ ¬ v 80 ∨ v 37
  c1039 : ¬ v 200 ∨ ¬ v 107 ∨ v 38
  c1040 : ¬ v 200 ∨ ¬ v 108 ∨ v 39
  c1041 : ¬ v 200 ∨ ¬ v 109 ∨ v 40
  c1042 : ¬ v 200 ∨ ¬ v 110 ∨ v 41
  c1043 : ¬ v 200 ∨ ¬ v 111 ∨ v 42
  c1044 : ¬ v 201 ∨ v 89
  c1045 : ¬ v 201 ∨ ¬ v 93

structure Input9 (v : Nat → Prop) : Prop where
  c1046 : ¬ v 201 ∨ ¬ v 87 ∨ v 37
  c1047 : ¬ v 201 ∨ ¬ v 113 ∨ v 38
  c1048 : ¬ v 201 ∨ ¬ v 114 ∨ v 39
  c1049 : ¬ v 201 ∨ ¬ v 115 ∨ v 40
  c1050 : ¬ v 201 ∨ ¬ v 116 ∨ v 41
  c1052 : v 39 ∨ v 198 ∨ v 199 ∨ v 200 ∨ v 201
  c1053 : v 202 ∨ v 203 ∨ v 204 ∨ v 205
  c1055 : v 206 ∨ v 207 ∨ v 208 ∨ v 209
  c1057 : ¬ v 206 ∨ v 75
  c1059 : ¬ v 207 ∨ v 53
  c1060 : ¬ v 208 ∨ v 66
  c1061 : ¬ v 208 ∨ v 83
  c1062 : ¬ v 209 ∨ v 67
  c1063 : ¬ v 209 ∨ v 90
  c1064 : ¬ v 202 ∨ v 75
  c1066 : ¬ v 202 ∨ ¬ v 61 ∨ v 7
  c1067 : ¬ v 202 ∨ ¬ v 73 ∨ v 8
  c1068 : ¬ v 202 ∨ ¬ v 74 ∨ v 16
  c1069 : ¬ v 202 ∨ ¬ v 76 ∨ v 28
  c1070 : ¬ v 202 ∨ ¬ v 77 ∨ v 34
  c1071 : ¬ v 202 ∨ ¬ v 78 ∨ v 40
  c1072 : ¬ v 203 ∨ v 53
  c1080 : ¬ v 204 ∨ v 83
  c1081 : ¬ v 204 ∨ ¬ v 109
  c1082 : ¬ v 204 ∨ ¬ v 62 ∨ v 7
  c1083 : ¬ v 204 ∨ ¬ v 81 ∨ v 8
  c1084 : ¬ v 204 ∨ ¬ v 82 ∨ v 16
  c1085 : ¬ v 204 ∨ ¬ v 84 ∨ v 28
  c1086 : ¬ v 204 ∨ ¬ v 85 ∨ v 34
  c1087 : ¬ v 204 ∨ ¬ v 86 ∨ v 40
  c1088 : ¬ v 205 ∨ v 90
  c1089 : ¬ v 205 ∨ ¬ v 115
  c1090 : ¬ v 205 ∨ ¬ v 63 ∨ v 7
  c1091 : ¬ v 205 ∨ ¬ v 88 ∨ v 8
  c1092 : ¬ v 205 ∨ ¬ v 89 ∨ v 16
  c1093 : ¬ v 205 ∨ ¬ v 91 ∨ v 28
  c1094 : ¬ v 205 ∨ ¬ v 92 ∨ v 34
  c1095 : ¬ v 205 ∨ ¬ v 93 ∨ v 40
  c1096 : ¬ v 210 ∨ v 75
  c1097 : ¬ v 210 ∨ ¬ v 61
  c1104 : ¬ v 211 ∨ v 53
  c1112 : ¬ v 212 ∨ v 83
  c1113 : ¬ v 212 ∨ ¬ v 62
  c1114 : ¬ v 212 ∨ ¬ v 80 ∨ v 1
  c1115 : ¬ v 212 ∨ ¬ v 107 ∨ v 2
  c1116 : ¬ v 212 ∨ ¬ v 108 ∨ v 5
  c1117 : ¬ v 212 ∨ ¬ v 109 ∨ v 7
  c1118 : ¬ v 212 ∨ ¬ v 110 ∨ v 9
  c1119 : ¬ v 212 ∨ ¬ v 111 ∨ v 11
  c1120 : ¬ v 213 ∨ v 90
  c1121 : ¬ v 213 ∨ ¬ v 63
  c1122 : ¬ v 213 ∨ ¬ v 87 ∨ v 1
  c1123 : ¬ v 213 ∨ ¬ v 113 ∨ v 2
  c1124 : ¬ v 213 ∨ ¬ v 114 ∨ v 5
  c1125 : ¬ v 213 ∨ ¬ v 115 ∨ v 7
  c1127 : ¬ v 213 ∨ ¬ v 117 ∨ v 11
  c1128 : v 7 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213
  c1129 : ¬ v 214 ∨ v 75
  c1130 : ¬ v 214 ∨ ¬ v 73
  c1137 : ¬ v 215 ∨ v 53
  c1145 : ¬ v 216 ∨ v 83
  c1146 : ¬ v 216 ∨ ¬ v 81
  c1147 : ¬ v 216 ∨ ¬ v 80 ∨ v 3
  c1148 : ¬ v 216 ∨ ¬ v 107 ∨ v 4
  c1149 : ¬ v 216 ∨ ¬ v 108 ∨ v 6
  c1150 : ¬ v 216 ∨ ¬ v 109 ∨ v 8
  c1151 : ¬ v 216 ∨ ¬ v 110 ∨ v 10
  c1153 : ¬ v 217 ∨ v 90
  c1154 : ¬ v 217 ∨ ¬ v 88
  c1155 : ¬ v 217 ∨ ¬ v 87 ∨ v 3
  c1156 : ¬ v 217 ∨ ¬ v 113 ∨ v 4
  c1157 : ¬ v 217 ∨ ¬ v 114 ∨ v 6
  c1158 : ¬ v 217 ∨ ¬ v 115 ∨ v 8
  c1159 : ¬ v 217 ∨ ¬ v 116 ∨ v 10
  c1161 : v 8 ∨ v 214 ∨ v 215 ∨ v 216 ∨ v 217
  c1162 : ¬ v 218 ∨ v 75
  c1163 : ¬ v 218 ∨ ¬ v 74
  c1170 : ¬ v 219 ∨ v 53
  c1178 : ¬ v 220 ∨ v 83
  c1179 : ¬ v 220 ∨ ¬ v 82

structure Input10 (v : Nat → Prop) : Prop where
  c1180 : ¬ v 220 ∨ ¬ v 80 ∨ v 13
  c1181 : ¬ v 220 ∨ ¬ v 107 ∨ v 14
  c1182 : ¬ v 220 ∨ ¬ v 108 ∨ v 15
  c1183 : ¬ v 220 ∨ ¬ v 109 ∨ v 16
  c1184 : ¬ v 220 ∨ ¬ v 110 ∨ v 17
  c1185 : ¬ v 220 ∨ ¬ v 111 ∨ v 18
  c1186 : ¬ v 221 ∨ v 90
  c1187 : ¬ v 221 ∨ ¬ v 89
  c1188 : ¬ v 221 ∨ ¬ v 87 ∨ v 13
  c1189 : ¬ v 221 ∨ ¬ v 113 ∨ v 14
  c1190 : ¬ v 221 ∨ ¬ v 114 ∨ v 15
  c1191 : ¬ v 221 ∨ ¬ v 115 ∨ v 16
  c1192 : ¬ v 221 ∨ ¬ v 116 ∨ v 17
  c1193 : ¬ v 221 ∨ ¬ v 117 ∨ v 18
  c1194 : v 16 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221
  c1195 : ¬ v 222 ∨ v 75
  c1196 : ¬ v 222 ∨ ¬ v 76
  c1203 : ¬ v 223 ∨ v 53
  c1211 : ¬ v 224 ∨ v 83
  c1212 : ¬ v 224 ∨ ¬ v 84
  c1213 : ¬ v 224 ∨ ¬ v 80 ∨ v 25
  c1215 : ¬ v 224 ∨ ¬ v 108 ∨ v 27
  c1216 : ¬ v 224 ∨ ¬ v 109 ∨ v 28
  c1217 : ¬ v 224 ∨ ¬ v 110 ∨ v 29
  c1219 : ¬ v 225 ∨ v 90
  c1220 : ¬ v 225 ∨ ¬ v 91
  c1221 : ¬ v 225 ∨ ¬ v 87 ∨ v 25
  c1222 : ¬ v 225 ∨ ¬ v 113 ∨ v 26
  c1223 : ¬ v 225 ∨ ¬ v 114 ∨ v 27
  c1224 : ¬ v 225 ∨ ¬ v 115 ∨ v 28
  c1225 : ¬ v 225 ∨ ¬ v 116 ∨ v 29
  c1226 : ¬ v 225 ∨ ¬ v 117 ∨ v 30
  c1227 : v 28 ∨ v 222 ∨ v 223 ∨ v 224 ∨ v 225
  c1228 : ¬ v 226 ∨ v 75
  c1229 : ¬ v 226 ∨ ¬ v 77
  c1236 : ¬ v 227 ∨ v 53
  c1244 : ¬ v 228 ∨ v 83
  c1245 : ¬ v 228 ∨ ¬ v 85
  c1247 : ¬ v 228 ∨ ¬ v 107 ∨ v 32
  c1248 : ¬ v 228 ∨ ¬ v 108 ∨ v 33
  c1249 : ¬ v 228 ∨ ¬ v 109 ∨ v 34
  c1250 : ¬ v 228 ∨ ¬ v 110 ∨ v 35
  c1251 : ¬ v 228 ∨ ¬ v 111 ∨ v 36
  c1252 : ¬ v 229 ∨ v 90
  c1253 : ¬ v 229 ∨ ¬ v 92
  c1254 : ¬ v 229 ∨ ¬ v 87 ∨ v 31
  c1255 : ¬ v 229 ∨ ¬ v 113 ∨ v 32
  c1258 : ¬ v 229 ∨ ¬ v 116 ∨ v 35
  c1259 : ¬ v 229 ∨ ¬ v 117 ∨ v 36
  c1260 : v 34 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229
  c1261 : ¬ v 230 ∨ v 75
  c1262 : ¬ v 230 ∨ ¬ v 78
  c1269 : ¬ v 231 ∨ v 53
  c1277 : ¬ v 232 ∨ v 83
  c1278 : ¬ v 232 ∨ ¬ v 86
  c1279 : ¬ v 232 ∨ ¬ v 80 ∨ v 37
  c1280 : ¬ v 232 ∨ ¬ v 107 ∨ v 38
  c1281 : ¬ v 232 ∨ ¬ v 108 ∨ v 39
  c1282 : ¬ v 232 ∨ ¬ v 109 ∨ v 40
  c1283 : ¬ v 232 ∨ ¬ v 110 ∨ v 41
  c1284 : ¬ v 232 ∨ ¬ v 111 ∨ v 42
  c1285 : ¬ v 233 ∨ v 90
  c1286 : ¬ v 233 ∨ ¬ v 93
  c1287 : ¬ v 233 ∨ ¬ v 87 ∨ v 37
  c1288 : ¬ v 233 ∨ ¬ v 113 ∨ v 38
  c1289 : ¬ v 233 ∨ ¬ v 114 ∨ v 39
  c1290 : ¬ v 233 ∨ ¬ v 115 ∨ v 40
  c1291 : ¬ v 233 ∨ ¬ v 116 ∨ v 41
  c1292 : ¬ v 233 ∨ ¬ v 117 ∨ v 42
  c1293 : v 40 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233
  c1294 : v 234 ∨ v 235 ∨ v 236 ∨ v 237
  c1296 : v 238 ∨ v 239 ∨ v 240 ∨ v 241
  c1298 : ¬ v 238 ∨ v 76
  c1300 : ¬ v 239 ∨ v 54
  c1301 : ¬ v 240 ∨ v 66
  c1302 : ¬ v 240 ∨ v 84
  c1303 : ¬ v 241 ∨ v 67
  c1304 : ¬ v 241 ∨ v 91
  c1305 : ¬ v 234 ∨ v 76
  c1307 : ¬ v 234 ∨ ¬ v 61 ∨ v 9

structure Input11 (v : Nat → Prop) : Prop where
  c1308 : ¬ v 234 ∨ ¬ v 73 ∨ v 10
  c1309 : ¬ v 234 ∨ ¬ v 74 ∨ v 17
  c1310 : ¬ v 234 ∨ ¬ v 75 ∨ v 23
  c1311 : ¬ v 234 ∨ ¬ v 77 ∨ v 35
  c1312 : ¬ v 234 ∨ ¬ v 78 ∨ v 41
  c1313 : ¬ v 235 ∨ v 54
  c1321 : ¬ v 236 ∨ v 84
  c1322 : ¬ v 236 ∨ ¬ v 110
  c1323 : ¬ v 236 ∨ ¬ v 62 ∨ v 9
  c1324 : ¬ v 236 ∨ ¬ v 81 ∨ v 10
  c1325 : ¬ v 236 ∨ ¬ v 82 ∨ v 17
  c1326 : ¬ v 236 ∨ ¬ v 83 ∨ v 23
  c1327 : ¬ v 236 ∨ ¬ v 85 ∨ v 35
  c1328 : ¬ v 236 ∨ ¬ v 86 ∨ v 41
  c1329 : ¬ v 237 ∨ v 91
  c1330 : ¬ v 237 ∨ ¬ v 116
  c1331 : ¬ v 237 ∨ ¬ v 63 ∨ v 9
  c1332 : ¬ v 237 ∨ ¬ v 88 ∨ v 10
  c1333 : ¬ v 237 ∨ ¬ v 89 ∨ v 17
  c1334 : ¬ v 237 ∨ ¬ v 90 ∨ v 23
  c1335 : ¬ v 237 ∨ ¬ v 92 ∨ v 35
  c1336 : ¬ v 237 ∨ ¬ v 93 ∨ v 41
  c1337 : ¬ v 242 ∨ v 76
  c1338 : ¬ v 242 ∨ ¬ v 61
  c1345 : ¬ v 243 ∨ v 54
  c1353 : ¬ v 244 ∨ v 84
  c1354 : ¬ v 244 ∨ ¬ v 62
  c1355 : ¬ v 244 ∨ ¬ v 80 ∨ v 1
  c1356 : ¬ v 244 ∨ ¬ v 107 ∨ v 2
  c1357 : ¬ v 244 ∨ ¬ v 108 ∨ v 5
  c1359 : ¬ v 244 ∨ ¬ v 110 ∨ v 9
  c1361 : ¬ v 245 ∨ v 91
  c1362 : ¬ v 245 ∨ ¬ v 63
  c1363 : ¬ v 245 ∨ ¬ v 87 ∨ v 1
  c1364 : ¬ v 245 ∨ ¬ v 113 ∨ v 2
  c1365 : ¬ v 245 ∨ ¬ v 114 ∨ v 5
  c1366 : ¬ v 245 ∨ ¬ v 115 ∨ v 7
  c1367 : ¬ v 245 ∨ ¬ v 116 ∨ v 9
  c1368 : ¬ v 245 ∨ ¬ v 117 ∨ v 11
  c1369 : v 9 ∨ v 242 ∨ v 243 ∨ v 244 ∨ v 245
  c1370 : ¬ v 246 ∨ v 76
  c1371 : ¬ v 246 ∨ ¬ v 73
  c1378 : ¬ v 247 ∨ v 54
  c1386 : ¬ v 248 ∨ v 84
  c1387 : ¬ v 248 ∨ ¬ v 81
  c1388 : ¬ v 248 ∨ ¬ v 80 ∨ v 3
  c1389 : ¬ v 248 ∨ ¬ v 107 ∨ v 4
  c1390 : ¬ v 248 ∨ ¬ v 108 ∨ v 6
  c1391 : ¬ v 248 ∨ ¬ v 109 ∨ v 8
  c1392 : ¬ v 248 ∨ ¬ v 110 ∨ v 10
  c1393 : ¬ v 248 ∨ ¬ v 111 ∨ v 12
  c1394 : ¬ v 249 ∨ v 91
  c1395 : ¬ v 249 ∨ ¬ v 88
  c1396 : ¬ v 249 ∨ ¬ v 87 ∨ v 3
  c1397 : ¬ v 249 ∨ ¬ v 113 ∨ v 4
  c1398 : ¬ v 249 ∨ ¬ v 114 ∨ v 6
  c1399 : ¬ v 249 ∨ ¬ v 115 ∨ v 8
  c1400 : ¬ v 249 ∨ ¬ v 116 ∨ v 10
  c1402 : v 10 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249
  c1403 : ¬ v 250 ∨ v 76
  c1404 : ¬ v 250 ∨ ¬ v 74
  c1411 : ¬ v 251 ∨ v 54
  c1419 : ¬ v 252 ∨ v 84
  c1420 : ¬ v 252 ∨ ¬ v 82
  c1421 : ¬ v 252 ∨ ¬ v 80 ∨ v 13
  c1423 : ¬ v 252 ∨ ¬ v 108 ∨ v 15
  c1424 : ¬ v 252 ∨ ¬ v 109 ∨ v 16
  c1425 : ¬ v 252 ∨ ¬ v 110 ∨ v 17
  c1426 : ¬ v 252 ∨ ¬ v 111 ∨ v 18
  c1427 : ¬ v 253 ∨ v 91
  c1428 : ¬ v 253 ∨ ¬ v 89
  c1431 : ¬ v 253 ∨ ¬ v 114 ∨ v 15
  c1432 : ¬ v 253 ∨ ¬ v 115 ∨ v 16
  c1433 : ¬ v 253 ∨ ¬ v 116 ∨ v 17
  c1435 : v 17 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253
  c1436 : ¬ v 254 ∨ v 76
  c1437 : ¬ v 254 ∨ ¬ v 75
  c1444 : ¬ v 255 ∨ v 54
  c1452 : ¬ v 256 ∨ v 84
  c1453 : ¬ v 256 ∨ ¬ v 83

structure Input12 (v : Nat → Prop) : Prop where
  c1454 : ¬ v 256 ∨ ¬ v 80 ∨ v 19
  c1455 : ¬ v 256 ∨ ¬ v 107 ∨ v 20
  c1457 : ¬ v 256 ∨ ¬ v 109 ∨ v 22
  c1458 : ¬ v 256 ∨ ¬ v 110 ∨ v 23
  c1459 : ¬ v 256 ∨ ¬ v 111 ∨ v 24
  c1460 : ¬ v 257 ∨ v 91
  c1461 : ¬ v 257 ∨ ¬ v 90
  c1462 : ¬ v 257 ∨ ¬ v 87 ∨ v 19
  c1463 : ¬ v 257 ∨ ¬ v 113 ∨ v 20
  c1464 : ¬ v 257 ∨ ¬ v 114 ∨ v 21
  c1465 : ¬ v 257 ∨ ¬ v 115 ∨ v 22
  c1466 : ¬ v 257 ∨ ¬ v 116 ∨ v 23
  c1467 : ¬ v 257 ∨ ¬ v 117 ∨ v 24
  c1468 : v 23 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257
  c1469 : ¬ v 258 ∨ v 76
  c1470 : ¬ v 258 ∨ ¬ v 77
  c1477 : ¬ v 259 ∨ v 54
  c1485 : ¬ v 260 ∨ v 84
  c1486 : ¬ v 260 ∨ ¬ v 85
  c1487 : ¬ v 260 ∨ ¬ v 80 ∨ v 31
  c1489 : ¬ v 260 ∨ ¬ v 108 ∨ v 33
  c1491 : ¬ v 260 ∨ ¬ v 110 ∨ v 35
  c1492 : ¬ v 260 ∨ ¬ v 111 ∨ v 36
  c1493 : ¬ v 261 ∨ v 91
  c1494 : ¬ v 261 ∨ ¬ v 92
  c1499 : ¬ v 261 ∨ ¬ v 116 ∨ v 35
  c1500 : ¬ v 261 ∨ ¬ v 117 ∨ v 36
  c1501 : v 35 ∨ v 258 ∨ v 259 ∨ v 260 ∨ v 261
  c1502 : ¬ v 262 ∨ v 76
  c1503 : ¬ v 262 ∨ ¬ v 78
  c1510 : ¬ v 263 ∨ v 54
  c1518 : ¬ v 264 ∨ v 84
  c1519 : ¬ v 264 ∨ ¬ v 86
  c1520 : ¬ v 264 ∨ ¬ v 80 ∨ v 37
  c1521 : ¬ v 264 ∨ ¬ v 107 ∨ v 38
  c1522 : ¬ v 264 ∨ ¬ v 108 ∨ v 39
  c1523 : ¬ v 264 ∨ ¬ v 109 ∨ v 40
  c1524 : ¬ v 264 ∨ ¬ v 110 ∨ v 41
  c1525 : ¬ v 264 ∨ ¬ v 111 ∨ v 42
  c1526 : ¬ v 265 ∨ v 91
  c1527 : ¬ v 265 ∨ ¬ v 93
  c1528 : ¬ v 265 ∨ ¬ v 87 ∨ v 37
  c1529 : ¬ v 265 ∨ ¬ v 113 ∨ v 38
  c1530 : ¬ v 265 ∨ ¬ v 114 ∨ v 39
  c1531 : ¬ v 265 ∨ ¬ v 115 ∨ v 40
  c1532 : ¬ v 265 ∨ ¬ v 116 ∨ v 41
  c1533 : ¬ v 265 ∨ ¬ v 117 ∨ v 42
  c1534 : v 41 ∨ v 262 ∨ v 263 ∨ v 264 ∨ v 265
  c1535 : v 266 ∨ v 267 ∨ v 268 ∨ v 269
  c1537 : v 270 ∨ v 271 ∨ v 272 ∨ v 273
  c1539 : ¬ v 270 ∨ v 77
  c1541 : ¬ v 271 ∨ v 55
  c1542 : ¬ v 272 ∨ v 66
  c1543 : ¬ v 272 ∨ v 85
  c1544 : ¬ v 273 ∨ v 67
  c1545 : ¬ v 273 ∨ v 92
  c1546 : ¬ v 266 ∨ v 77
  c1548 : ¬ v 266 ∨ ¬ v 61 ∨ v 11
  c1549 : ¬ v 266 ∨ ¬ v 73 ∨ v 12
  c1550 : ¬ v 266 ∨ ¬ v 74 ∨ v 18
  c1551 : ¬ v 266 ∨ ¬ v 75 ∨ v 24
  c1552 : ¬ v 266 ∨ ¬ v 76 ∨ v 30
  c1553 : ¬ v 266 ∨ ¬ v 78 ∨ v 42
  c1554 : ¬ v 267 ∨ v 55
  c1562 : ¬ v 268 ∨ v 85
  c1563 : ¬ v 268 ∨ ¬ v 111
  c1564 : ¬ v 268 ∨ ¬ v 62 ∨ v 11
  c1565 : ¬ v 268 ∨ ¬ v 81 ∨ v 12
  c1566 : ¬ v 268 ∨ ¬ v 82 ∨ v 18
  c1567 : ¬ v 268 ∨ ¬ v 83 ∨ v 24
  c1568 : ¬ v 268 ∨ ¬ v 84 ∨ v 30
  c1569 : ¬ v 268 ∨ ¬ v 86 ∨ v 42
  c1570 : ¬ v 269 ∨ v 92
  c1571 : ¬ v 269 ∨ ¬ v 117
  c1572 : ¬ v 269 ∨ ¬ v 63 ∨ v 11
  c1573 : ¬ v 269 ∨ ¬ v 88 ∨ v 12
  c1574 : ¬ v 269 ∨ ¬ v 89 ∨ v 18
  c1575 : ¬ v 269 ∨ ¬ v 90 ∨ v 24
  c1576 : ¬ v 269 ∨ ¬ v 91 ∨ v 30
  c1577 : ¬ v 269 ∨ ¬ v 93 ∨ v 42

structure Input13 (v : Nat → Prop) : Prop where
  c1578 : ¬ v 274 ∨ v 77
  c1579 : ¬ v 274 ∨ ¬ v 61
  c1586 : ¬ v 275 ∨ v 55
  c1594 : ¬ v 276 ∨ v 85
  c1595 : ¬ v 276 ∨ ¬ v 62
  c1596 : ¬ v 276 ∨ ¬ v 80 ∨ v 1
  c1597 : ¬ v 276 ∨ ¬ v 107 ∨ v 2
  c1598 : ¬ v 276 ∨ ¬ v 108 ∨ v 5
  c1599 : ¬ v 276 ∨ ¬ v 109 ∨ v 7
  c1600 : ¬ v 276 ∨ ¬ v 110 ∨ v 9
  c1601 : ¬ v 276 ∨ ¬ v 111 ∨ v 11
  c1602 : ¬ v 277 ∨ v 92
  c1603 : ¬ v 277 ∨ ¬ v 63
  c1604 : ¬ v 277 ∨ ¬ v 87 ∨ v 1
  c1605 : ¬ v 277 ∨ ¬ v 113 ∨ v 2
  c1606 : ¬ v 277 ∨ ¬ v 114 ∨ v 5
  c1607 : ¬ v 277 ∨ ¬ v 115 ∨ v 7
  c1609 : ¬ v 277 ∨ ¬ v 117 ∨ v 11
  c1610 : v 11 ∨ v 274 ∨ v 275 ∨ v 276 ∨ v 277
  c1611 : ¬ v 278 ∨ v 77
  c1612 : ¬ v 278 ∨ ¬ v 73
  c1619 : ¬ v 279 ∨ v 55
  c1627 : ¬ v 280 ∨ v 85
  c1628 : ¬ v 280 ∨ ¬ v 81
  c1629 : ¬ v 280 ∨ ¬ v 80 ∨ v 3
  c1630 : ¬ v 280 ∨ ¬ v 107 ∨ v 4
  c1631 : ¬ v 280 ∨ ¬ v 108 ∨ v 6
  c1632 : ¬ v 280 ∨ ¬ v 109 ∨ v 8
  c1635 : ¬ v 281 ∨ v 92
  c1636 : ¬ v 281 ∨ ¬ v 88
  c1637 : ¬ v 281 ∨ ¬ v 87 ∨ v 3
  c1638 : ¬ v 281 ∨ ¬ v 113 ∨ v 4
  c1639 : ¬ v 281 ∨ ¬ v 114 ∨ v 6
  c1640 : ¬ v 281 ∨ ¬ v 115 ∨ v 8
  c1641 : ¬ v 281 ∨ ¬ v 116 ∨ v 10
  c1642 : ¬ v 281 ∨ ¬ v 117 ∨ v 12
  c1643 : v 12 ∨ v 278 ∨ v 279 ∨ v 280 ∨ v 281
  c1644 : ¬ v 282 ∨ v 77
  c1645 : ¬ v 282 ∨ ¬ v 74
  c1652 : ¬ v 283 ∨ v 55
  c1660 : ¬ v 284 ∨ v 85
  c1661 : ¬ v 284 ∨ ¬ v 82
  c1662 : ¬ v 284 ∨ ¬ v 80 ∨ v 13
  c1663 : ¬ v 284 ∨ ¬ v 107 ∨ v 14
  c1664 : ¬ v 284 ∨ ¬ v 108 ∨ v 15
  c1665 : ¬ v 284 ∨ ¬ v 109 ∨ v 16
  c1666 : ¬ v 284 ∨ ¬ v 110 ∨ v 17
  c1667 : ¬ v 284 ∨ ¬ v 111 ∨ v 18
  c1668 : ¬ v 285 ∨ v 92
  c1669 : ¬ v 285 ∨ ¬ v 89
  c1670 : ¬ v 285 ∨ ¬ v 87 ∨ v 13
  c1671 : ¬ v 285 ∨ ¬ v 113 ∨ v 14
  c1672 : ¬ v 285 ∨ ¬ v 114 ∨ v 15
  c1673 : ¬ v 285 ∨ ¬ v 115 ∨ v 16
  c1674 : ¬ v 285 ∨ ¬ v 116 ∨ v 17
  c1676 : v 18 ∨ v 282 ∨ v 283 ∨ v 284 ∨ v 285
  c1677 : ¬ v 286 ∨ v 77
  c1678 : ¬ v 286 ∨ ¬ v 75
  c1685 : ¬ v 287 ∨ v 55
  c1693 : ¬ v 288 ∨ v 85
  c1694 : ¬ v 288 ∨ ¬ v 83
  c1695 : ¬ v 288 ∨ ¬ v 80 ∨ v 19
  c1696 : ¬ v 288 ∨ ¬ v 107 ∨ v 20
  c1697 : ¬ v 288 ∨ ¬ v 108 ∨ v 21
  c1698 : ¬ v 288 ∨ ¬ v 109 ∨ v 22
  c1699 : ¬ v 288 ∨ ¬ v 110 ∨ v 23
  c1701 : ¬ v 289 ∨ v 92
  c1702 : ¬ v 289 ∨ ¬ v 90
  c1703 : ¬ v 289 ∨ ¬ v 87 ∨ v 19
  c1704 : ¬ v 289 ∨ ¬ v 113 ∨ v 20
  c1705 : ¬ v 289 ∨ ¬ v 114 ∨ v 21
  c1706 : ¬ v 289 ∨ ¬ v 115 ∨ v 22
  c1707 : ¬ v 289 ∨ ¬ v 116 ∨ v 23
  c1708 : ¬ v 289 ∨ ¬ v 117 ∨ v 24
  c1709 : v 24 ∨ v 286 ∨ v 287 ∨ v 288 ∨ v 289
  c1710 : ¬ v 290 ∨ v 77
  c1711 : ¬ v 290 ∨ ¬ v 76
  c1718 : ¬ v 291 ∨ v 55
  c1726 : ¬ v 292 ∨ v 85
  c1727 : ¬ v 292 ∨ ¬ v 84

structure Input14 (v : Nat → Prop) : Prop where
  c1728 : ¬ v 292 ∨ ¬ v 80 ∨ v 25
  c1731 : ¬ v 292 ∨ ¬ v 109 ∨ v 28
  c1732 : ¬ v 292 ∨ ¬ v 110 ∨ v 29
  c1734 : ¬ v 293 ∨ v 92
  c1735 : ¬ v 293 ∨ ¬ v 91
  c1736 : ¬ v 293 ∨ ¬ v 87 ∨ v 25
  c1737 : ¬ v 293 ∨ ¬ v 113 ∨ v 26
  c1738 : ¬ v 293 ∨ ¬ v 114 ∨ v 27
  c1739 : ¬ v 293 ∨ ¬ v 115 ∨ v 28
  c1740 : ¬ v 293 ∨ ¬ v 116 ∨ v 29
  c1741 : ¬ v 293 ∨ ¬ v 117 ∨ v 30
  c1742 : v 30 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293
  c1743 : ¬ v 294 ∨ v 77
  c1744 : ¬ v 294 ∨ ¬ v 78
  c1751 : ¬ v 295 ∨ v 55
  c1759 : ¬ v 296 ∨ v 85
  c1760 : ¬ v 296 ∨ ¬ v 86
  c1761 : ¬ v 296 ∨ ¬ v 80 ∨ v 37
  c1762 : ¬ v 296 ∨ ¬ v 107 ∨ v 38
  c1763 : ¬ v 296 ∨ ¬ v 108 ∨ v 39
  c1765 : ¬ v 296 ∨ ¬ v 110 ∨ v 41
  c1766 : ¬ v 296 ∨ ¬ v 111 ∨ v 42
  c1767 : ¬ v 297 ∨ v 92
  c1768 : ¬ v 297 ∨ ¬ v 93
  c1769 : ¬ v 297 ∨ ¬ v 87 ∨ v 37
  c1770 : ¬ v 297 ∨ ¬ v 113 ∨ v 38
  c1771 : ¬ v 297 ∨ ¬ v 114 ∨ v 39
  c1772 : ¬ v 297 ∨ ¬ v 115 ∨ v 40
  c1773 : ¬ v 297 ∨ ¬ v 116 ∨ v 41
  c1774 : ¬ v 297 ∨ ¬ v 117 ∨ v 42
  c1775 : v 42 ∨ v 294 ∨ v 295 ∨ v 296 ∨ v 297
  c1776 : v 298 ∨ v 299 ∨ v 300 ∨ v 301
  c1778 : v 302 ∨ v 303 ∨ v 304 ∨ v 305
  c1780 : ¬ v 302 ∨ v 78
  c1782 : ¬ v 303 ∨ v 56
  c1783 : ¬ v 304 ∨ v 66
  c1784 : ¬ v 304 ∨ v 86
  c1785 : ¬ v 305 ∨ v 67
  c1786 : ¬ v 305 ∨ v 93
  c1787 : ¬ v 298 ∨ v 78
  c1788 : ¬ v 299 ∨ v 56
  c1789 : ¬ v 300 ∨ v 86
  c1790 : ¬ v 301 ∨ v 93
  c1791 : ¬ v 306 ∨ ¬ v 307 ∨ v 1
  c1792 : ¬ v 306 ∨ ¬ v 308 ∨ v 2
  c1793 : ¬ v 306 ∨ ¬ v 309 ∨ v 5
  c1794 : ¬ v 306 ∨ ¬ v 310 ∨ v 7
  c1795 : ¬ v 306 ∨ ¬ v 311 ∨ v 9
  c1796 : ¬ v 306 ∨ ¬ v 312 ∨ v 11
  c1797 : ¬ v 313 ∨ v 78
  c1798 : ¬ v 313 ∨ ¬ v 61
  c1805 : ¬ v 314 ∨ v 56
  c1813 : ¬ v 315 ∨ v 86
  c1814 : ¬ v 315 ∨ ¬ v 62
  c1815 : ¬ v 315 ∨ ¬ v 80 ∨ v 1
  c1816 : ¬ v 315 ∨ ¬ v 107 ∨ v 2
  c1817 : ¬ v 315 ∨ ¬ v 108 ∨ v 5
  c1818 : ¬ v 315 ∨ ¬ v 109 ∨ v 7
  c1819 : ¬ v 315 ∨ ¬ v 110 ∨ v 9
  c1821 : ¬ v 316 ∨ v 93
  c1822 : ¬ v 316 ∨ ¬ v 63
  c1823 : ¬ v 316 ∨ ¬ v 87 ∨ v 1
  c1824 : ¬ v 316 ∨ ¬ v 113 ∨ v 2
  c1825 : ¬ v 316 ∨ ¬ v 114 ∨ v 5
  c1826 : ¬ v 316 ∨ ¬ v 115 ∨ v 7
  c1827 : ¬ v 316 ∨ ¬ v 116 ∨ v 9
  c1828 : ¬ v 316 ∨ ¬ v 117 ∨ v 11
  c1829 : v 306 ∨ v 313 ∨ v 314 ∨ v 315 ∨ v 316
  c1830 : ¬ v 317 ∨ ¬ v 307 ∨ v 3
  c1831 : ¬ v 317 ∨ ¬ v 308 ∨ v 4
  c1832 : ¬ v 317 ∨ ¬ v 309 ∨ v 6
  c1833 : ¬ v 317 ∨ ¬ v 310 ∨ v 8
  c1834 : ¬ v 317 ∨ ¬ v 311 ∨ v 10
  c1835 : ¬ v 317 ∨ ¬ v 312 ∨ v 12
  c1836 : ¬ v 318 ∨ v 78
  c1837 : ¬ v 318 ∨ ¬ v 73
  c1844 : ¬ v 319 ∨ v 56
  c1852 : ¬ v 320 ∨ v 86
  c1853 : ¬ v 320 ∨ ¬ v 81
  c1854 : ¬ v 320 ∨ ¬ v 80 ∨ v 3

structure Input15 (v : Nat → Prop) : Prop where
  c1855 : ¬ v 320 ∨ ¬ v 107 ∨ v 4
  c1856 : ¬ v 320 ∨ ¬ v 108 ∨ v 6
  c1857 : ¬ v 320 ∨ ¬ v 109 ∨ v 8
  c1858 : ¬ v 320 ∨ ¬ v 110 ∨ v 10
  c1860 : ¬ v 321 ∨ v 93
  c1861 : ¬ v 321 ∨ ¬ v 88
  c1862 : ¬ v 321 ∨ ¬ v 87 ∨ v 3
  c1863 : ¬ v 321 ∨ ¬ v 113 ∨ v 4
  c1864 : ¬ v 321 ∨ ¬ v 114 ∨ v 6
  c1865 : ¬ v 321 ∨ ¬ v 115 ∨ v 8
  c1866 : ¬ v 321 ∨ ¬ v 116 ∨ v 10
  c1867 : ¬ v 321 ∨ ¬ v 117 ∨ v 12
  c1868 : v 317 ∨ v 318 ∨ v 319 ∨ v 320 ∨ v 321
  c1869 : ¬ v 322 ∨ ¬ v 307 ∨ v 13
  c1870 : ¬ v 322 ∨ ¬ v 308 ∨ v 14
  c1871 : ¬ v 322 ∨ ¬ v 309 ∨ v 15
  c1872 : ¬ v 322 ∨ ¬ v 310 ∨ v 16
  c1873 : ¬ v 322 ∨ ¬ v 311 ∨ v 17
  c1874 : ¬ v 322 ∨ ¬ v 312 ∨ v 18
  c1875 : ¬ v 323 ∨ v 78
  c1876 : ¬ v 323 ∨ ¬ v 74
  c1883 : ¬ v 324 ∨ v 56
  c1891 : ¬ v 325 ∨ v 86
  c1892 : ¬ v 325 ∨ ¬ v 82
  c1893 : ¬ v 325 ∨ ¬ v 80 ∨ v 13
  c1894 : ¬ v 325 ∨ ¬ v 107 ∨ v 14
  c1895 : ¬ v 325 ∨ ¬ v 108 ∨ v 15
  c1896 : ¬ v 325 ∨ ¬ v 109 ∨ v 16
  c1897 : ¬ v 325 ∨ ¬ v 110 ∨ v 17
  c1898 : ¬ v 325 ∨ ¬ v 111 ∨ v 18
  c1899 : ¬ v 326 ∨ v 93
  c1900 : ¬ v 326 ∨ ¬ v 89
  c1901 : ¬ v 326 ∨ ¬ v 87 ∨ v 13
  c1902 : ¬ v 326 ∨ ¬ v 113 ∨ v 14
  c1903 : ¬ v 326 ∨ ¬ v 114 ∨ v 15
  c1904 : ¬ v 326 ∨ ¬ v 115 ∨ v 16
  c1905 : ¬ v 326 ∨ ¬ v 116 ∨ v 17
  c1906 : ¬ v 326 ∨ ¬ v 117 ∨ v 18
  c1907 : v 322 ∨ v 323 ∨ v 324 ∨ v 325 ∨ v 326
  c1908 : ¬ v 327 ∨ ¬ v 307 ∨ v 19
  c1909 : ¬ v 327 ∨ ¬ v 308 ∨ v 20
  c1910 : ¬ v 327 ∨ ¬ v 309 ∨ v 21
  c1911 : ¬ v 327 ∨ ¬ v 310 ∨ v 22
  c1912 : ¬ v 327 ∨ ¬ v 311 ∨ v 23
  c1913 : ¬ v 327 ∨ ¬ v 312 ∨ v 24
  c1914 : ¬ v 328 ∨ v 78
  c1915 : ¬ v 328 ∨ ¬ v 75
  c1922 : ¬ v 329 ∨ v 56
  c1930 : ¬ v 330 ∨ v 86
  c1931 : ¬ v 330 ∨ ¬ v 83
  c1932 : ¬ v 330 ∨ ¬ v 80 ∨ v 19
  c1933 : ¬ v 330 ∨ ¬ v 107 ∨ v 20
  c1934 : ¬ v 330 ∨ ¬ v 108 ∨ v 21
  c1935 : ¬ v 330 ∨ ¬ v 109 ∨ v 22
  c1936 : ¬ v 330 ∨ ¬ v 110 ∨ v 23
  c1937 : ¬ v 330 ∨ ¬ v 111 ∨ v 24
  c1938 : ¬ v 331 ∨ v 93
  c1939 : ¬ v 331 ∨ ¬ v 90
  c1940 : ¬ v 331 ∨ ¬ v 87 ∨ v 19
  c1941 : ¬ v 331 ∨ ¬ v 113 ∨ v 20
  c1943 : ¬ v 331 ∨ ¬ v 115 ∨ v 22
  c1944 : ¬ v 331 ∨ ¬ v 116 ∨ v 23
  c1945 : ¬ v 331 ∨ ¬ v 117 ∨ v 24
  c1946 : v 327 ∨ v 328 ∨ v 329 ∨ v 330 ∨ v 331
  c1947 : ¬ v 332 ∨ ¬ v 307 ∨ v 25
  c1948 : ¬ v 332 ∨ ¬ v 308 ∨ v 26
  c1949 : ¬ v 332 ∨ ¬ v 309 ∨ v 27
  c1950 : ¬ v 332 ∨ ¬ v 310 ∨ v 28
  c1951 : ¬ v 332 ∨ ¬ v 311 ∨ v 29
  c1952 : ¬ v 332 ∨ ¬ v 312 ∨ v 30
  c1953 : ¬ v 333 ∨ v 78
  c1954 : ¬ v 333 ∨ ¬ v 76
  c1961 : ¬ v 334 ∨ v 56
  c1969 : ¬ v 335 ∨ v 86
  c1970 : ¬ v 335 ∨ ¬ v 84
  c1971 : ¬ v 335 ∨ ¬ v 80 ∨ v 25
  c1972 : ¬ v 335 ∨ ¬ v 107 ∨ v 26
  c1973 : ¬ v 335 ∨ ¬ v 108 ∨ v 27
  c1974 : ¬ v 335 ∨ ¬ v 109 ∨ v 28
  c1975 : ¬ v 335 ∨ ¬ v 110 ∨ v 29

structure Input16 (v : Nat → Prop) : Prop where
  c1976 : ¬ v 335 ∨ ¬ v 111 ∨ v 30
  c1977 : ¬ v 336 ∨ v 93
  c1978 : ¬ v 336 ∨ ¬ v 91
  c1979 : ¬ v 336 ∨ ¬ v 87 ∨ v 25
  c1980 : ¬ v 336 ∨ ¬ v 113 ∨ v 26
  c1981 : ¬ v 336 ∨ ¬ v 114 ∨ v 27
  c1982 : ¬ v 336 ∨ ¬ v 115 ∨ v 28
  c1983 : ¬ v 336 ∨ ¬ v 116 ∨ v 29
  c1984 : ¬ v 336 ∨ ¬ v 117 ∨ v 30
  c1985 : v 332 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336
  c1986 : ¬ v 337 ∨ ¬ v 307 ∨ v 31
  c1987 : ¬ v 337 ∨ ¬ v 308 ∨ v 32
  c1988 : ¬ v 337 ∨ ¬ v 309 ∨ v 33
  c1989 : ¬ v 337 ∨ ¬ v 310 ∨ v 34
  c1990 : ¬ v 337 ∨ ¬ v 311 ∨ v 35
  c1991 : ¬ v 337 ∨ ¬ v 312 ∨ v 36
  c1992 : ¬ v 338 ∨ v 78
  c1993 : ¬ v 338 ∨ ¬ v 77
  c2000 : ¬ v 339 ∨ v 56
  c2008 : ¬ v 340 ∨ v 86
  c2009 : ¬ v 340 ∨ ¬ v 85
  c2010 : ¬ v 340 ∨ ¬ v 80 ∨ v 31
  c2011 : ¬ v 340 ∨ ¬ v 107 ∨ v 32
  c2012 : ¬ v 340 ∨ ¬ v 108 ∨ v 33
  c2013 : ¬ v 340 ∨ ¬ v 109 ∨ v 34
  c2014 : ¬ v 340 ∨ ¬ v 110 ∨ v 35
  c2015 : ¬ v 340 ∨ ¬ v 111 ∨ v 36
  c2016 : ¬ v 341 ∨ v 93
  c2017 : ¬ v 341 ∨ ¬ v 92
  c2018 : ¬ v 341 ∨ ¬ v 87 ∨ v 31
  c2020 : ¬ v 341 ∨ ¬ v 114 ∨ v 33
  c2021 : ¬ v 341 ∨ ¬ v 115 ∨ v 34
  c2022 : ¬ v 341 ∨ ¬ v 116 ∨ v 35
  c2023 : ¬ v 341 ∨ ¬ v 117 ∨ v 36
  c2024 : v 337 ∨ v 338 ∨ v 339 ∨ v 340 ∨ v 341
  c2037 : ¬ v 66 ∨ ¬ v 80
  c2038 : ¬ v 66 ∨ ¬ v 107
  c2039 : ¬ v 66 ∨ ¬ v 108
  c2040 : ¬ v 66 ∨ ¬ v 109
  c2041 : ¬ v 66 ∨ ¬ v 110
  c2042 : ¬ v 66 ∨ ¬ v 111
  c2043 : ¬ v 67 ∨ ¬ v 87
  c2044 : ¬ v 67 ∨ ¬ v 113
  c2045 : ¬ v 67 ∨ ¬ v 114
  c2046 : ¬ v 67 ∨ ¬ v 115
  c2047 : ¬ v 67 ∨ ¬ v 116
  c2048 : ¬ v 67 ∨ ¬ v 117
  c2049 : ¬ v 72
  c2050 : ¬ v 95
  c2051 : ¬ v 96
  c2052 : ¬ v 97
  c2053 : ¬ v 98
  c2054 : ¬ v 99
  c2055 : v 342 ∨ v 343 ∨ v 344 ∨ v 345 ∨ v 346
  c2057 : v 351 ∨ v 352 ∨ v 353 ∨ v 354
  c2059 : ¬ v 351 ∨ v 72
  c2061 : ¬ v 352 ∨ v 79
  c2062 : ¬ v 353 ∨ v 349
  c2063 : ¬ v 353 ∨ v 80
  c2064 : ¬ v 354 ∨ v 350
  c2065 : ¬ v 354 ∨ v 87
  c2066 : ¬ v 342 ∨ v 72
  c2073 : ¬ v 343 ∨ v 79
  c2075 : ¬ v 343 ∨ ¬ v 101 ∨ v 2
  c2076 : ¬ v 343 ∨ ¬ v 102 ∨ v 5
  c2077 : ¬ v 343 ∨ ¬ v 103 ∨ v 7
  c2078 : ¬ v 343 ∨ ¬ v 104 ∨ v 9
  c2079 : ¬ v 343 ∨ ¬ v 105 ∨ v 11
  c2080 : ¬ v 344 ∨ v 80
  c2081 : ¬ v 344 ∨ ¬ v 62
  c2082 : ¬ v 344 ∨ ¬ v 107 ∨ v 2
  c2083 : ¬ v 344 ∨ ¬ v 108 ∨ v 5
  c2084 : ¬ v 344 ∨ ¬ v 109 ∨ v 7
  c2085 : ¬ v 344 ∨ ¬ v 110 ∨ v 9
  c2086 : ¬ v 344 ∨ ¬ v 111 ∨ v 11
  c2087 : ¬ v 345 ∨ v 87
  c2088 : ¬ v 345 ∨ ¬ v 63
  c2089 : ¬ v 345 ∨ ¬ v 113 ∨ v 2
  c2090 : ¬ v 345 ∨ ¬ v 114 ∨ v 5
  c2091 : ¬ v 345 ∨ ¬ v 115 ∨ v 7

structure Input17 (v : Nat → Prop) : Prop where
  c2092 : ¬ v 345 ∨ ¬ v 116 ∨ v 9
  c2093 : ¬ v 345 ∨ ¬ v 117 ∨ v 11
  c2094 : ¬ v 346 ∨ v 307
  c2096 : ¬ v 346 ∨ ¬ v 308 ∨ v 2
  c2097 : ¬ v 346 ∨ ¬ v 309 ∨ v 5
  c2098 : ¬ v 346 ∨ ¬ v 310 ∨ v 7
  c2099 : ¬ v 346 ∨ ¬ v 311 ∨ v 9
  c2100 : ¬ v 346 ∨ ¬ v 312 ∨ v 11
  c2101 : ¬ v 355 ∨ v 72
  c2110 : ¬ v 356 ∨ v 79
  c2111 : ¬ v 356 ∨ ¬ v 101
  c2119 : ¬ v 357 ∨ v 80
  c2120 : ¬ v 357 ∨ ¬ v 107
  c2121 : ¬ v 357 ∨ ¬ v 62 ∨ v 2
  c2122 : ¬ v 357 ∨ ¬ v 81 ∨ v 4
  c2123 : ¬ v 357 ∨ ¬ v 82 ∨ v 14
  c2124 : ¬ v 357 ∨ ¬ v 83 ∨ v 20
  c2125 : ¬ v 357 ∨ ¬ v 84 ∨ v 26
  c2126 : ¬ v 357 ∨ ¬ v 85 ∨ v 32
  c2127 : ¬ v 357 ∨ ¬ v 86 ∨ v 38
  c2128 : ¬ v 358 ∨ v 87
  c2129 : ¬ v 358 ∨ ¬ v 113
  c2130 : ¬ v 358 ∨ ¬ v 63 ∨ v 2
  c2131 : ¬ v 358 ∨ ¬ v 88 ∨ v 4
  c2132 : ¬ v 358 ∨ ¬ v 89 ∨ v 14
  c2133 : ¬ v 358 ∨ ¬ v 90 ∨ v 20
  c2134 : ¬ v 358 ∨ ¬ v 91 ∨ v 26
  c2135 : ¬ v 358 ∨ ¬ v 92 ∨ v 32
  c2136 : ¬ v 358 ∨ ¬ v 93 ∨ v 38
  c2137 : ¬ v 359 ∨ v 307
  c2138 : ¬ v 359 ∨ ¬ v 308
  c2145 : ¬ v 359 ∨ ¬ v 49 ∨ v 38
  c2146 : v 2 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359
  c2147 : ¬ v 360 ∨ v 72
  c2157 : ¬ v 361 ∨ ¬ v 102
  c2165 : ¬ v 362 ∨ v 80
  c2166 : ¬ v 362 ∨ ¬ v 108
  c2167 : ¬ v 362 ∨ ¬ v 62 ∨ v 5
  c2168 : ¬ v 362 ∨ ¬ v 81 ∨ v 6
  c2169 : ¬ v 362 ∨ ¬ v 82 ∨ v 15
  c2170 : ¬ v 362 ∨ ¬ v 83 ∨ v 21
  c2171 : ¬ v 362 ∨ ¬ v 84 ∨ v 27
  c2173 : ¬ v 362 ∨ ¬ v 86 ∨ v 39
  c2174 : ¬ v 363 ∨ v 87
  c2175 : ¬ v 363 ∨ ¬ v 114
  c2176 : ¬ v 363 ∨ ¬ v 63 ∨ v 5
  c2177 : ¬ v 363 ∨ ¬ v 88 ∨ v 6
  c2178 : ¬ v 363 ∨ ¬ v 89 ∨ v 15
  c2179 : ¬ v 363 ∨ ¬ v 90 ∨ v 21
  c2180 : ¬ v 363 ∨ ¬ v 91 ∨ v 27
  c2181 : ¬ v 363 ∨ ¬ v 92 ∨ v 33
  c2182 : ¬ v 363 ∨ ¬ v 93 ∨ v 39
  c2183 : ¬ v 364 ∨ v 307
  c2184 : ¬ v 364 ∨ ¬ v 309
  c2191 : ¬ v 364 ∨ ¬ v 49 ∨ v 39
  c2192 : v 5 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c2193 : ¬ v 365 ∨ v 72
  c2202 : ¬ v 366 ∨ v 79
  c2203 : ¬ v 366 ∨ ¬ v 103
  c2211 : ¬ v 367 ∨ v 80
  c2212 : ¬ v 367 ∨ ¬ v 109
  c2213 : ¬ v 367 ∨ ¬ v 62 ∨ v 7
  c2214 : ¬ v 367 ∨ ¬ v 81 ∨ v 8
  c2215 : ¬ v 367 ∨ ¬ v 82 ∨ v 16
  c2216 : ¬ v 367 ∨ ¬ v 83 ∨ v 22
  c2217 : ¬ v 367 ∨ ¬ v 84 ∨ v 28
  c2218 : ¬ v 367 ∨ ¬ v 85 ∨ v 34
  c2219 : ¬ v 367 ∨ ¬ v 86 ∨ v 40
  c2220 : ¬ v 368 ∨ v 87
  c2221 : ¬ v 368 ∨ ¬ v 115
  c2222 : ¬ v 368 ∨ ¬ v 63 ∨ v 7
  c2223 : ¬ v 368 ∨ ¬ v 88 ∨ v 8
  c2224 : ¬ v 368 ∨ ¬ v 89 ∨ v 16
  c2225 : ¬ v 368 ∨ ¬ v 90 ∨ v 22
  c2226 : ¬ v 368 ∨ ¬ v 91 ∨ v 28
  c2227 : ¬ v 368 ∨ ¬ v 92 ∨ v 34
  c2228 : ¬ v 368 ∨ ¬ v 93 ∨ v 40
  c2229 : ¬ v 369 ∨ v 307
  c2230 : ¬ v 369 ∨ ¬ v 310
  c2237 : ¬ v 369 ∨ ¬ v 49 ∨ v 40

structure Input18 (v : Nat → Prop) : Prop where
  c2238 : v 7 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369
  c2239 : ¬ v 370 ∨ v 72
  c2248 : ¬ v 371 ∨ v 79
  c2249 : ¬ v 371 ∨ ¬ v 104
  c2257 : ¬ v 372 ∨ v 80
  c2258 : ¬ v 372 ∨ ¬ v 110
  c2259 : ¬ v 372 ∨ ¬ v 62 ∨ v 9
  c2260 : ¬ v 372 ∨ ¬ v 81 ∨ v 10
  c2261 : ¬ v 372 ∨ ¬ v 82 ∨ v 17
  c2262 : ¬ v 372 ∨ ¬ v 83 ∨ v 23
  c2263 : ¬ v 372 ∨ ¬ v 84 ∨ v 29
  c2264 : ¬ v 372 ∨ ¬ v 85 ∨ v 35
  c2265 : ¬ v 372 ∨ ¬ v 86 ∨ v 41
  c2266 : ¬ v 373 ∨ v 87
  c2267 : ¬ v 373 ∨ ¬ v 116
  c2268 : ¬ v 373 ∨ ¬ v 63 ∨ v 9
  c2269 : ¬ v 373 ∨ ¬ v 88 ∨ v 10
  c2270 : ¬ v 373 ∨ ¬ v 89 ∨ v 17
  c2271 : ¬ v 373 ∨ ¬ v 90 ∨ v 23
  c2272 : ¬ v 373 ∨ ¬ v 91 ∨ v 29
  c2273 : ¬ v 373 ∨ ¬ v 92 ∨ v 35
  c2274 : ¬ v 373 ∨ ¬ v 93 ∨ v 41
  c2275 : ¬ v 374 ∨ v 307
  c2276 : ¬ v 374 ∨ ¬ v 311
  c2283 : ¬ v 374 ∨ ¬ v 49 ∨ v 41
  c2284 : v 9 ∨ v 370 ∨ v 371 ∨ v 372 ∨ v 373 ∨ v 374
  c2285 : ¬ v 375 ∨ v 72
  c2295 : ¬ v 376 ∨ ¬ v 105
  c2303 : ¬ v 377 ∨ v 80
  c2304 : ¬ v 377 ∨ ¬ v 111
  c2307 : ¬ v 377 ∨ ¬ v 82 ∨ v 18
  c2308 : ¬ v 377 ∨ ¬ v 83 ∨ v 24
  c2309 : ¬ v 377 ∨ ¬ v 84 ∨ v 30
  c2310 : ¬ v 377 ∨ ¬ v 85 ∨ v 36
  c2311 : ¬ v 377 ∨ ¬ v 86 ∨ v 42
  c2312 : ¬ v 378 ∨ v 87
  c2313 : ¬ v 378 ∨ ¬ v 117
  c2315 : ¬ v 378 ∨ ¬ v 88 ∨ v 12
  c2316 : ¬ v 378 ∨ ¬ v 89 ∨ v 18
  c2317 : ¬ v 378 ∨ ¬ v 90 ∨ v 24
  c2318 : ¬ v 378 ∨ ¬ v 91 ∨ v 30
  c2319 : ¬ v 378 ∨ ¬ v 92 ∨ v 36
  c2320 : ¬ v 378 ∨ ¬ v 93 ∨ v 42
  c2321 : ¬ v 379 ∨ v 307
  c2322 : ¬ v 379 ∨ ¬ v 312
  c2329 : ¬ v 379 ∨ ¬ v 49 ∨ v 42
  c2330 : v 11 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379
  c2331 : v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384
  c2333 : v 385 ∨ v 386 ∨ v 387 ∨ v 388
  c2335 : ¬ v 385 ∨ v 95
  c2337 : ¬ v 386 ∨ v 101
  c2338 : ¬ v 387 ∨ v 349
  c2339 : ¬ v 387 ∨ v 107
  c2340 : ¬ v 388 ∨ v 350
  c2341 : ¬ v 388 ∨ v 113
  c2342 : ¬ v 380 ∨ v 95
  c2349 : ¬ v 381 ∨ v 101
  c2351 : ¬ v 381 ∨ ¬ v 79 ∨ v 3
  c2352 : ¬ v 381 ∨ ¬ v 102 ∨ v 6
  c2353 : ¬ v 381 ∨ ¬ v 103 ∨ v 8
  c2354 : ¬ v 381 ∨ ¬ v 104 ∨ v 10
  c2355 : ¬ v 381 ∨ ¬ v 105 ∨ v 12
  c2356 : ¬ v 382 ∨ v 107
  c2357 : ¬ v 382 ∨ ¬ v 81
  c2358 : ¬ v 382 ∨ ¬ v 80 ∨ v 3
  c2359 : ¬ v 382 ∨ ¬ v 108 ∨ v 6
  c2360 : ¬ v 382 ∨ ¬ v 109 ∨ v 8
  c2361 : ¬ v 382 ∨ ¬ v 110 ∨ v 10
  c2362 : ¬ v 382 ∨ ¬ v 111 ∨ v 12
  c2363 : ¬ v 383 ∨ v 113
  c2364 : ¬ v 383 ∨ ¬ v 88
  c2365 : ¬ v 383 ∨ ¬ v 87 ∨ v 3
  c2366 : ¬ v 383 ∨ ¬ v 114 ∨ v 6
  c2367 : ¬ v 383 ∨ ¬ v 115 ∨ v 8
  c2368 : ¬ v 383 ∨ ¬ v 116 ∨ v 10
  c2369 : ¬ v 383 ∨ ¬ v 117 ∨ v 12
  c2370 : ¬ v 384 ∨ v 308
  c2372 : ¬ v 384 ∨ ¬ v 307 ∨ v 3
  c2373 : ¬ v 384 ∨ ¬ v 309 ∨ v 6
  c2374 : ¬ v 384 ∨ ¬ v 310 ∨ v 8

structure Input19 (v : Nat → Prop) : Prop where
  c2375 : ¬ v 384 ∨ ¬ v 311 ∨ v 10
  c2376 : ¬ v 384 ∨ ¬ v 312 ∨ v 12
  c2377 : ¬ v 389 ∨ v 95
  c2386 : ¬ v 390 ∨ v 101
  c2387 : ¬ v 390 ∨ ¬ v 79
  c2395 : ¬ v 391 ∨ v 107
  c2396 : ¬ v 391 ∨ ¬ v 80
  c2397 : ¬ v 391 ∨ ¬ v 62 ∨ v 1
  c2398 : ¬ v 391 ∨ ¬ v 81 ∨ v 3
  c2399 : ¬ v 391 ∨ ¬ v 82 ∨ v 13
  c2400 : ¬ v 391 ∨ ¬ v 83 ∨ v 19
  c2401 : ¬ v 391 ∨ ¬ v 84 ∨ v 25
  c2402 : ¬ v 391 ∨ ¬ v 85 ∨ v 31
  c2403 : ¬ v 391 ∨ ¬ v 86 ∨ v 37
  c2404 : ¬ v 392 ∨ v 113
  c2405 : ¬ v 392 ∨ ¬ v 87
  c2406 : ¬ v 392 ∨ ¬ v 63 ∨ v 1
  c2407 : ¬ v 392 ∨ ¬ v 88 ∨ v 3
  c2408 : ¬ v 392 ∨ ¬ v 89 ∨ v 13
  c2409 : ¬ v 392 ∨ ¬ v 90 ∨ v 19
  c2410 : ¬ v 392 ∨ ¬ v 91 ∨ v 25
  c2411 : ¬ v 392 ∨ ¬ v 92 ∨ v 31
  c2412 : ¬ v 392 ∨ ¬ v 93 ∨ v 37
  c2413 : ¬ v 393 ∨ v 308
  c2414 : ¬ v 393 ∨ ¬ v 307
  c2421 : ¬ v 393 ∨ ¬ v 49 ∨ v 37
  c2422 : v 3 ∨ v 389 ∨ v 390 ∨ v 391 ∨ v 392 ∨ v 393
  c2423 : ¬ v 394 ∨ v 95
  c2432 : ¬ v 395 ∨ v 101
  c2433 : ¬ v 395 ∨ ¬ v 102
  c2441 : ¬ v 396 ∨ v 107
  c2442 : ¬ v 396 ∨ ¬ v 108
  c2443 : ¬ v 396 ∨ ¬ v 62 ∨ v 5
  c2444 : ¬ v 396 ∨ ¬ v 81 ∨ v 6
  c2445 : ¬ v 396 ∨ ¬ v 82 ∨ v 15
  c2446 : ¬ v 396 ∨ ¬ v 83 ∨ v 21
  c2447 : ¬ v 396 ∨ ¬ v 84 ∨ v 27
  c2448 : ¬ v 396 ∨ ¬ v 85 ∨ v 33
  c2449 : ¬ v 396 ∨ ¬ v 86 ∨ v 39
  c2450 : ¬ v 397 ∨ v 113
  c2451 : ¬ v 397 ∨ ¬ v 114
  c2452 : ¬ v 397 ∨ ¬ v 63 ∨ v 5
  c2453 : ¬ v 397 ∨ ¬ v 88 ∨ v 6
  c2454 : ¬ v 397 ∨ ¬ v 89 ∨ v 15
  c2455 : ¬ v 397 ∨ ¬ v 90 ∨ v 21
  c2458 : ¬ v 397 ∨ ¬ v 93 ∨ v 39
  c2459 : ¬ v 398 ∨ v 308
  c2460 : ¬ v 398 ∨ ¬ v 309
  c2467 : ¬ v 398 ∨ ¬ v 49 ∨ v 39
  c2468 : v 6 ∨ v 394 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398
  c2469 : ¬ v 399 ∨ v 95
  c2478 : ¬ v 400 ∨ v 101
  c2479 : ¬ v 400 ∨ ¬ v 103
  c2487 : ¬ v 401 ∨ v 107
  c2488 : ¬ v 401 ∨ ¬ v 109
  c2489 : ¬ v 401 ∨ ¬ v 62 ∨ v 7
  c2490 : ¬ v 401 ∨ ¬ v 81 ∨ v 8
  c2491 : ¬ v 401 ∨ ¬ v 82 ∨ v 16
  c2492 : ¬ v 401 ∨ ¬ v 83 ∨ v 22
  c2493 : ¬ v 401 ∨ ¬ v 84 ∨ v 28
  c2494 : ¬ v 401 ∨ ¬ v 85 ∨ v 34
  c2495 : ¬ v 401 ∨ ¬ v 86 ∨ v 40
  c2496 : ¬ v 402 ∨ v 113
  c2497 : ¬ v 402 ∨ ¬ v 115
  c2498 : ¬ v 402 ∨ ¬ v 63 ∨ v 7
  c2499 : ¬ v 402 ∨ ¬ v 88 ∨ v 8
  c2500 : ¬ v 402 ∨ ¬ v 89 ∨ v 16
  c2501 : ¬ v 402 ∨ ¬ v 90 ∨ v 22
  c2502 : ¬ v 402 ∨ ¬ v 91 ∨ v 28
  c2503 : ¬ v 402 ∨ ¬ v 92 ∨ v 34
  c2504 : ¬ v 402 ∨ ¬ v 93 ∨ v 40
  c2505 : ¬ v 403 ∨ v 308
  c2506 : ¬ v 403 ∨ ¬ v 310
  c2513 : ¬ v 403 ∨ ¬ v 49 ∨ v 40
  c2514 : v 8 ∨ v 399 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403
  c2515 : ¬ v 404 ∨ v 95
  c2525 : ¬ v 405 ∨ ¬ v 104
  c2533 : ¬ v 406 ∨ v 107
  c2534 : ¬ v 406 ∨ ¬ v 110
  c2535 : ¬ v 406 ∨ ¬ v 62 ∨ v 9

structure Input20 (v : Nat → Prop) : Prop where
  c2536 : ¬ v 406 ∨ ¬ v 81 ∨ v 10
  c2537 : ¬ v 406 ∨ ¬ v 82 ∨ v 17
  c2538 : ¬ v 406 ∨ ¬ v 83 ∨ v 23
  c2539 : ¬ v 406 ∨ ¬ v 84 ∨ v 29
  c2540 : ¬ v 406 ∨ ¬ v 85 ∨ v 35
  c2541 : ¬ v 406 ∨ ¬ v 86 ∨ v 41
  c2542 : ¬ v 407 ∨ v 113
  c2543 : ¬ v 407 ∨ ¬ v 116
  c2544 : ¬ v 407 ∨ ¬ v 63 ∨ v 9
  c2545 : ¬ v 407 ∨ ¬ v 88 ∨ v 10
  c2546 : ¬ v 407 ∨ ¬ v 89 ∨ v 17
  c2547 : ¬ v 407 ∨ ¬ v 90 ∨ v 23
  c2548 : ¬ v 407 ∨ ¬ v 91 ∨ v 29
  c2549 : ¬ v 407 ∨ ¬ v 92 ∨ v 35
  c2550 : ¬ v 407 ∨ ¬ v 93 ∨ v 41
  c2551 : ¬ v 408 ∨ v 308
  c2552 : ¬ v 408 ∨ ¬ v 311
  c2559 : ¬ v 408 ∨ ¬ v 49 ∨ v 41
  c2560 : v 10 ∨ v 404 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408
  c2561 : ¬ v 409 ∨ v 95
  c2571 : ¬ v 410 ∨ ¬ v 105
  c2579 : ¬ v 411 ∨ v 107
  c2580 : ¬ v 411 ∨ ¬ v 111
  c2581 : ¬ v 411 ∨ ¬ v 62 ∨ v 11
  c2582 : ¬ v 411 ∨ ¬ v 81 ∨ v 12
  c2583 : ¬ v 411 ∨ ¬ v 82 ∨ v 18
  c2584 : ¬ v 411 ∨ ¬ v 83 ∨ v 24
  c2586 : ¬ v 411 ∨ ¬ v 85 ∨ v 36
  c2588 : ¬ v 412 ∨ v 113
  c2589 : ¬ v 412 ∨ ¬ v 117
  c2590 : ¬ v 412 ∨ ¬ v 63 ∨ v 11
  c2591 : ¬ v 412 ∨ ¬ v 88 ∨ v 12
  c2593 : ¬ v 412 ∨ ¬ v 90 ∨ v 24
  c2594 : ¬ v 412 ∨ ¬ v 91 ∨ v 30
  c2595 : ¬ v 412 ∨ ¬ v 92 ∨ v 36
  c2596 : ¬ v 412 ∨ ¬ v 93 ∨ v 42
  c2597 : ¬ v 413 ∨ v 308
  c2598 : ¬ v 413 ∨ ¬ v 312
  c2605 : ¬ v 413 ∨ ¬ v 49 ∨ v 42
  c2606 : v 12 ∨ v 409 ∨ v 410 ∨ v 411 ∨ v 412 ∨ v 413
  c2607 : v 414 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418
  c2609 : v 419 ∨ v 420 ∨ v 421 ∨ v 422
  c2611 : ¬ v 419 ∨ v 96
  c2613 : ¬ v 420 ∨ v 102
  c2614 : ¬ v 421 ∨ v 349
  c2615 : ¬ v 421 ∨ v 108
  c2616 : ¬ v 422 ∨ v 350
  c2617 : ¬ v 422 ∨ v 114
  c2618 : ¬ v 414 ∨ v 96
  c2625 : ¬ v 415 ∨ v 102
  c2627 : ¬ v 415 ∨ ¬ v 79 ∨ v 13
  c2628 : ¬ v 415 ∨ ¬ v 101 ∨ v 14
  c2629 : ¬ v 415 ∨ ¬ v 103 ∨ v 16
  c2630 : ¬ v 415 ∨ ¬ v 104 ∨ v 17
  c2631 : ¬ v 415 ∨ ¬ v 105 ∨ v 18
  c2632 : ¬ v 416 ∨ v 108
  c2633 : ¬ v 416 ∨ ¬ v 82
  c2634 : ¬ v 416 ∨ ¬ v 80 ∨ v 13
  c2635 : ¬ v 416 ∨ ¬ v 107 ∨ v 14
  c2636 : ¬ v 416 ∨ ¬ v 109 ∨ v 16
  c2637 : ¬ v 416 ∨ ¬ v 110 ∨ v 17
  c2638 : ¬ v 416 ∨ ¬ v 111 ∨ v 18
  c2639 : ¬ v 417 ∨ v 114
  c2640 : ¬ v 417 ∨ ¬ v 89
  c2641 : ¬ v 417 ∨ ¬ v 87 ∨ v 13
  c2642 : ¬ v 417 ∨ ¬ v 113 ∨ v 14
  c2643 : ¬ v 417 ∨ ¬ v 115 ∨ v 16
  c2644 : ¬ v 417 ∨ ¬ v 116 ∨ v 17
  c2645 : ¬ v 417 ∨ ¬ v 117 ∨ v 18
  c2646 : ¬ v 418 ∨ v 309
  c2648 : ¬ v 418 ∨ ¬ v 307 ∨ v 13
  c2649 : ¬ v 418 ∨ ¬ v 308 ∨ v 14
  c2650 : ¬ v 418 ∨ ¬ v 310 ∨ v 16
  c2651 : ¬ v 418 ∨ ¬ v 311 ∨ v 17
  c2652 : ¬ v 418 ∨ ¬ v 312 ∨ v 18
  c2653 : ¬ v 423 ∨ v 96
  c2662 : ¬ v 424 ∨ v 102
  c2663 : ¬ v 424 ∨ ¬ v 79
  c2671 : ¬ v 425 ∨ v 108
  c2672 : ¬ v 425 ∨ ¬ v 80

structure Input21 (v : Nat → Prop) : Prop where
  c2673 : ¬ v 425 ∨ ¬ v 62 ∨ v 1
  c2674 : ¬ v 425 ∨ ¬ v 81 ∨ v 3
  c2675 : ¬ v 425 ∨ ¬ v 82 ∨ v 13
  c2676 : ¬ v 425 ∨ ¬ v 83 ∨ v 19
  c2677 : ¬ v 425 ∨ ¬ v 84 ∨ v 25
  c2678 : ¬ v 425 ∨ ¬ v 85 ∨ v 31
  c2679 : ¬ v 425 ∨ ¬ v 86 ∨ v 37
  c2680 : ¬ v 426 ∨ v 114
  c2681 : ¬ v 426 ∨ ¬ v 87
  c2682 : ¬ v 426 ∨ ¬ v 63 ∨ v 1
  c2683 : ¬ v 426 ∨ ¬ v 88 ∨ v 3
  c2684 : ¬ v 426 ∨ ¬ v 89 ∨ v 13
  c2685 : ¬ v 426 ∨ ¬ v 90 ∨ v 19
  c2686 : ¬ v 426 ∨ ¬ v 91 ∨ v 25
  c2687 : ¬ v 426 ∨ ¬ v 92 ∨ v 31
  c2688 : ¬ v 426 ∨ ¬ v 93 ∨ v 37
  c2689 : ¬ v 427 ∨ v 309
  c2690 : ¬ v 427 ∨ ¬ v 307
  c2697 : ¬ v 427 ∨ ¬ v 49 ∨ v 37
  c2698 : v 13 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426 ∨ v 427
  c2699 : ¬ v 428 ∨ v 96
  c2708 : ¬ v 429 ∨ v 102
  c2709 : ¬ v 429 ∨ ¬ v 101
  c2717 : ¬ v 430 ∨ v 108
  c2718 : ¬ v 430 ∨ ¬ v 107
  c2719 : ¬ v 430 ∨ ¬ v 62 ∨ v 2
  c2720 : ¬ v 430 ∨ ¬ v 81 ∨ v 4
  c2721 : ¬ v 430 ∨ ¬ v 82 ∨ v 14
  c2722 : ¬ v 430 ∨ ¬ v 83 ∨ v 20
  c2723 : ¬ v 430 ∨ ¬ v 84 ∨ v 26
  c2724 : ¬ v 430 ∨ ¬ v 85 ∨ v 32
  c2725 : ¬ v 430 ∨ ¬ v 86 ∨ v 38
  c2726 : ¬ v 431 ∨ v 114
  c2727 : ¬ v 431 ∨ ¬ v 113
  c2728 : ¬ v 431 ∨ ¬ v 63 ∨ v 2
  c2729 : ¬ v 431 ∨ ¬ v 88 ∨ v 4
  c2730 : ¬ v 431 ∨ ¬ v 89 ∨ v 14
  c2731 : ¬ v 431 ∨ ¬ v 90 ∨ v 20
  c2732 : ¬ v 431 ∨ ¬ v 91 ∨ v 26
  c2733 : ¬ v 431 ∨ ¬ v 92 ∨ v 32
  c2734 : ¬ v 431 ∨ ¬ v 93 ∨ v 38
  c2735 : ¬ v 432 ∨ v 309
  c2736 : ¬ v 432 ∨ ¬ v 308
  c2743 : ¬ v 432 ∨ ¬ v 49 ∨ v 38
  c2744 : v 14 ∨ v 428 ∨ v 429 ∨ v 430 ∨ v 431 ∨ v 432
  c2745 : ¬ v 433 ∨ v 96
  c2754 : ¬ v 434 ∨ v 102
  c2755 : ¬ v 434 ∨ ¬ v 103
  c2763 : ¬ v 435 ∨ v 108
  c2764 : ¬ v 435 ∨ ¬ v 109
  c2765 : ¬ v 435 ∨ ¬ v 62 ∨ v 7
  c2766 : ¬ v 435 ∨ ¬ v 81 ∨ v 8
  c2767 : ¬ v 435 ∨ ¬ v 82 ∨ v 16
  c2768 : ¬ v 435 ∨ ¬ v 83 ∨ v 22
  c2769 : ¬ v 435 ∨ ¬ v 84 ∨ v 28
  c2770 : ¬ v 435 ∨ ¬ v 85 ∨ v 34
  c2771 : ¬ v 435 ∨ ¬ v 86 ∨ v 40
  c2772 : ¬ v 436 ∨ v 114
  c2773 : ¬ v 436 ∨ ¬ v 115
  c2774 : ¬ v 436 ∨ ¬ v 63 ∨ v 7
  c2775 : ¬ v 436 ∨ ¬ v 88 ∨ v 8
  c2776 : ¬ v 436 ∨ ¬ v 89 ∨ v 16
  c2777 : ¬ v 436 ∨ ¬ v 90 ∨ v 22
  c2778 : ¬ v 436 ∨ ¬ v 91 ∨ v 28
  c2779 : ¬ v 436 ∨ ¬ v 92 ∨ v 34
  c2780 : ¬ v 436 ∨ ¬ v 93 ∨ v 40
  c2781 : ¬ v 437 ∨ v 309
  c2782 : ¬ v 437 ∨ ¬ v 310
  c2789 : ¬ v 437 ∨ ¬ v 49 ∨ v 40
  c2790 : v 16 ∨ v 433 ∨ v 434 ∨ v 435 ∨ v 436 ∨ v 437
  c2791 : ¬ v 438 ∨ v 96
  c2801 : ¬ v 439 ∨ ¬ v 104
  c2809 : ¬ v 440 ∨ v 108
  c2810 : ¬ v 440 ∨ ¬ v 110
  c2811 : ¬ v 440 ∨ ¬ v 62 ∨ v 9
  c2812 : ¬ v 440 ∨ ¬ v 81 ∨ v 10
  c2813 : ¬ v 440 ∨ ¬ v 82 ∨ v 17
  c2814 : ¬ v 440 ∨ ¬ v 83 ∨ v 23
  c2815 : ¬ v 440 ∨ ¬ v 84 ∨ v 29
  c2816 : ¬ v 440 ∨ ¬ v 85 ∨ v 35

structure Input22 (v : Nat → Prop) : Prop where
  c2817 : ¬ v 440 ∨ ¬ v 86 ∨ v 41
  c2818 : ¬ v 441 ∨ v 114
  c2819 : ¬ v 441 ∨ ¬ v 116
  c2820 : ¬ v 441 ∨ ¬ v 63 ∨ v 9
  c2821 : ¬ v 441 ∨ ¬ v 88 ∨ v 10
  c2822 : ¬ v 441 ∨ ¬ v 89 ∨ v 17
  c2823 : ¬ v 441 ∨ ¬ v 90 ∨ v 23
  c2824 : ¬ v 441 ∨ ¬ v 91 ∨ v 29
  c2825 : ¬ v 441 ∨ ¬ v 92 ∨ v 35
  c2826 : ¬ v 441 ∨ ¬ v 93 ∨ v 41
  c2827 : ¬ v 442 ∨ v 309
  c2828 : ¬ v 442 ∨ ¬ v 311
  c2835 : ¬ v 442 ∨ ¬ v 49 ∨ v 41
  c2836 : v 17 ∨ v 438 ∨ v 439 ∨ v 440 ∨ v 441 ∨ v 442
  c2837 : ¬ v 443 ∨ v 96
  c2846 : ¬ v 444 ∨ v 102
  c2847 : ¬ v 444 ∨ ¬ v 105
  c2855 : ¬ v 445 ∨ v 108
  c2856 : ¬ v 445 ∨ ¬ v 111
  c2857 : ¬ v 445 ∨ ¬ v 62 ∨ v 11
  c2858 : ¬ v 445 ∨ ¬ v 81 ∨ v 12
  c2859 : ¬ v 445 ∨ ¬ v 82 ∨ v 18
  c2860 : ¬ v 445 ∨ ¬ v 83 ∨ v 24
  c2861 : ¬ v 445 ∨ ¬ v 84 ∨ v 30
  c2862 : ¬ v 445 ∨ ¬ v 85 ∨ v 36
  c2863 : ¬ v 445 ∨ ¬ v 86 ∨ v 42
  c2864 : ¬ v 446 ∨ v 114
  c2865 : ¬ v 446 ∨ ¬ v 117
  c2866 : ¬ v 446 ∨ ¬ v 63 ∨ v 11
  c2867 : ¬ v 446 ∨ ¬ v 88 ∨ v 12
  c2868 : ¬ v 446 ∨ ¬ v 89 ∨ v 18
  c2870 : ¬ v 446 ∨ ¬ v 91 ∨ v 30
  c2871 : ¬ v 446 ∨ ¬ v 92 ∨ v 36
  c2872 : ¬ v 446 ∨ ¬ v 93 ∨ v 42
  c2873 : ¬ v 447 ∨ v 309
  c2874 : ¬ v 447 ∨ ¬ v 312
  c2881 : ¬ v 447 ∨ ¬ v 49 ∨ v 42
  c2882 : v 18 ∨ v 443 ∨ v 444 ∨ v 445 ∨ v 446 ∨ v 447
  c2883 : v 448 ∨ v 449 ∨ v 450 ∨ v 451 ∨ v 452
  c2885 : v 453 ∨ v 454 ∨ v 455 ∨ v 456
  c2887 : ¬ v 453 ∨ v 97
  c2889 : ¬ v 454 ∨ v 103
  c2890 : ¬ v 455 ∨ v 349
  c2891 : ¬ v 455 ∨ v 109
  c2892 : ¬ v 456 ∨ v 350
  c2893 : ¬ v 456 ∨ v 115
  c2894 : ¬ v 448 ∨ v 97
  c2901 : ¬ v 449 ∨ v 103
  c2903 : ¬ v 449 ∨ ¬ v 79 ∨ v 19
  c2904 : ¬ v 449 ∨ ¬ v 101 ∨ v 20
  c2905 : ¬ v 449 ∨ ¬ v 102 ∨ v 21
  c2906 : ¬ v 449 ∨ ¬ v 104 ∨ v 23
  c2907 : ¬ v 449 ∨ ¬ v 105 ∨ v 24
  c2908 : ¬ v 450 ∨ v 109
  c2909 : ¬ v 450 ∨ ¬ v 83
  c2910 : ¬ v 450 ∨ ¬ v 80 ∨ v 19
  c2911 : ¬ v 450 ∨ ¬ v 107 ∨ v 20
  c2912 : ¬ v 450 ∨ ¬ v 108 ∨ v 21
  c2913 : ¬ v 450 ∨ ¬ v 110 ∨ v 23
  c2914 : ¬ v 450 ∨ ¬ v 111 ∨ v 24
  c2915 : ¬ v 451 ∨ v 115
  c2916 : ¬ v 451 ∨ ¬ v 90
  c2917 : ¬ v 451 ∨ ¬ v 87 ∨ v 19
  c2918 : ¬ v 451 ∨ ¬ v 113 ∨ v 20
  c2919 : ¬ v 451 ∨ ¬ v 114 ∨ v 21
  c2920 : ¬ v 451 ∨ ¬ v 116 ∨ v 23
  c2921 : ¬ v 451 ∨ ¬ v 117 ∨ v 24
  c2922 : ¬ v 452 ∨ v 310
  c2924 : ¬ v 452 ∨ ¬ v 307 ∨ v 19
  c2925 : ¬ v 452 ∨ ¬ v 308 ∨ v 20
  c2926 : ¬ v 452 ∨ ¬ v 309 ∨ v 21
  c2927 : ¬ v 452 ∨ ¬ v 311 ∨ v 23
  c2928 : ¬ v 452 ∨ ¬ v 312 ∨ v 24
  c2929 : ¬ v 457 ∨ v 97
  c2938 : ¬ v 458 ∨ v 103
  c2939 : ¬ v 458 ∨ ¬ v 79
  c2947 : ¬ v 459 ∨ v 109
  c2948 : ¬ v 459 ∨ ¬ v 80
  c2949 : ¬ v 459 ∨ ¬ v 62 ∨ v 1
  c2950 : ¬ v 459 ∨ ¬ v 81 ∨ v 3

structure Input23 (v : Nat → Prop) : Prop where
  c2951 : ¬ v 459 ∨ ¬ v 82 ∨ v 13
  c2952 : ¬ v 459 ∨ ¬ v 83 ∨ v 19
  c2953 : ¬ v 459 ∨ ¬ v 84 ∨ v 25
  c2954 : ¬ v 459 ∨ ¬ v 85 ∨ v 31
  c2955 : ¬ v 459 ∨ ¬ v 86 ∨ v 37
  c2956 : ¬ v 460 ∨ v 115
  c2957 : ¬ v 460 ∨ ¬ v 87
  c2958 : ¬ v 460 ∨ ¬ v 63 ∨ v 1
  c2959 : ¬ v 460 ∨ ¬ v 88 ∨ v 3
  c2960 : ¬ v 460 ∨ ¬ v 89 ∨ v 13
  c2961 : ¬ v 460 ∨ ¬ v 90 ∨ v 19
  c2962 : ¬ v 460 ∨ ¬ v 91 ∨ v 25
  c2963 : ¬ v 460 ∨ ¬ v 92 ∨ v 31
  c2964 : ¬ v 460 ∨ ¬ v 93 ∨ v 37
  c2965 : ¬ v 461 ∨ v 310
  c2966 : ¬ v 461 ∨ ¬ v 307
  c2973 : ¬ v 461 ∨ ¬ v 49 ∨ v 37
  c2974 : v 19 ∨ v 457 ∨ v 458 ∨ v 459 ∨ v 460 ∨ v 461
  c2975 : ¬ v 462 ∨ v 97
  c2985 : ¬ v 463 ∨ ¬ v 101
  c2993 : ¬ v 464 ∨ v 109
  c2994 : ¬ v 464 ∨ ¬ v 107
  c2995 : ¬ v 464 ∨ ¬ v 62 ∨ v 2
  c2996 : ¬ v 464 ∨ ¬ v 81 ∨ v 4
  c2997 : ¬ v 464 ∨ ¬ v 82 ∨ v 14
  c2998 : ¬ v 464 ∨ ¬ v 83 ∨ v 20
  c2999 : ¬ v 464 ∨ ¬ v 84 ∨ v 26
  c3000 : ¬ v 464 ∨ ¬ v 85 ∨ v 32
  c3001 : ¬ v 464 ∨ ¬ v 86 ∨ v 38
  c3002 : ¬ v 465 ∨ v 115
  c3003 : ¬ v 465 ∨ ¬ v 113
  c3004 : ¬ v 465 ∨ ¬ v 63 ∨ v 2
  c3005 : ¬ v 465 ∨ ¬ v 88 ∨ v 4
  c3006 : ¬ v 465 ∨ ¬ v 89 ∨ v 14
  c3007 : ¬ v 465 ∨ ¬ v 90 ∨ v 20
  c3008 : ¬ v 465 ∨ ¬ v 91 ∨ v 26
  c3009 : ¬ v 465 ∨ ¬ v 92 ∨ v 32
  c3010 : ¬ v 465 ∨ ¬ v 93 ∨ v 38
  c3011 : ¬ v 466 ∨ v 310
  c3012 : ¬ v 466 ∨ ¬ v 308
  c3019 : ¬ v 466 ∨ ¬ v 49 ∨ v 38
  c3020 : v 20 ∨ v 462 ∨ v 463 ∨ v 464 ∨ v 465 ∨ v 466
  c3021 : ¬ v 467 ∨ v 97
  c3030 : ¬ v 468 ∨ v 103
  c3031 : ¬ v 468 ∨ ¬ v 102
  c3039 : ¬ v 469 ∨ v 109
  c3040 : ¬ v 469 ∨ ¬ v 108
  c3041 : ¬ v 469 ∨ ¬ v 62 ∨ v 5
  c3042 : ¬ v 469 ∨ ¬ v 81 ∨ v 6
  c3043 : ¬ v 469 ∨ ¬ v 82 ∨ v 15
  c3044 : ¬ v 469 ∨ ¬ v 83 ∨ v 21
  c3045 : ¬ v 469 ∨ ¬ v 84 ∨ v 27
  c3046 : ¬ v 469 ∨ ¬ v 85 ∨ v 33
  c3047 : ¬ v 469 ∨ ¬ v 86 ∨ v 39
  c3048 : ¬ v 470 ∨ v 115
  c3049 : ¬ v 470 ∨ ¬ v 114
  c3050 : ¬ v 470 ∨ ¬ v 63 ∨ v 5
  c3051 : ¬ v 470 ∨ ¬ v 88 ∨ v 6
  c3052 : ¬ v 470 ∨ ¬ v 89 ∨ v 15
  c3053 : ¬ v 470 ∨ ¬ v 90 ∨ v 21
  c3054 : ¬ v 470 ∨ ¬ v 91 ∨ v 27
  c3055 : ¬ v 470 ∨ ¬ v 92 ∨ v 33
  c3056 : ¬ v 470 ∨ ¬ v 93 ∨ v 39
  c3057 : ¬ v 471 ∨ v 310
  c3058 : ¬ v 471 ∨ ¬ v 309
  c3065 : ¬ v 471 ∨ ¬ v 49 ∨ v 39
  c3066 : v 21 ∨ v 467 ∨ v 468 ∨ v 469 ∨ v 470 ∨ v 471
  c3067 : ¬ v 472 ∨ v 97
  c3076 : ¬ v 473 ∨ v 103
  c3077 : ¬ v 473 ∨ ¬ v 104
  c3085 : ¬ v 474 ∨ v 109
  c3086 : ¬ v 474 ∨ ¬ v 110
  c3087 : ¬ v 474 ∨ ¬ v 62 ∨ v 9
  c3088 : ¬ v 474 ∨ ¬ v 81 ∨ v 10
  c3089 : ¬ v 474 ∨ ¬ v 82 ∨ v 17
  c3090 : ¬ v 474 ∨ ¬ v 83 ∨ v 23
  c3091 : ¬ v 474 ∨ ¬ v 84 ∨ v 29
  c3092 : ¬ v 474 ∨ ¬ v 85 ∨ v 35
  c3093 : ¬ v 474 ∨ ¬ v 86 ∨ v 41
  c3094 : ¬ v 475 ∨ v 115

structure Input24 (v : Nat → Prop) : Prop where
  c3095 : ¬ v 475 ∨ ¬ v 116
  c3096 : ¬ v 475 ∨ ¬ v 63 ∨ v 9
  c3097 : ¬ v 475 ∨ ¬ v 88 ∨ v 10
  c3098 : ¬ v 475 ∨ ¬ v 89 ∨ v 17
  c3099 : ¬ v 475 ∨ ¬ v 90 ∨ v 23
  c3100 : ¬ v 475 ∨ ¬ v 91 ∨ v 29
  c3101 : ¬ v 475 ∨ ¬ v 92 ∨ v 35
  c3102 : ¬ v 475 ∨ ¬ v 93 ∨ v 41
  c3103 : ¬ v 476 ∨ v 310
  c3104 : ¬ v 476 ∨ ¬ v 311
  c3111 : ¬ v 476 ∨ ¬ v 49 ∨ v 41
  c3112 : v 23 ∨ v 472 ∨ v 473 ∨ v 474 ∨ v 475 ∨ v 476
  c3113 : ¬ v 477 ∨ v 97
  c3123 : ¬ v 478 ∨ ¬ v 105
  c3131 : ¬ v 479 ∨ v 109
  c3132 : ¬ v 479 ∨ ¬ v 111
  c3135 : ¬ v 479 ∨ ¬ v 82 ∨ v 18
  c3136 : ¬ v 479 ∨ ¬ v 83 ∨ v 24
  c3137 : ¬ v 479 ∨ ¬ v 84 ∨ v 30
  c3138 : ¬ v 479 ∨ ¬ v 85 ∨ v 36
  c3139 : ¬ v 479 ∨ ¬ v 86 ∨ v 42
  c3140 : ¬ v 480 ∨ v 115
  c3141 : ¬ v 480 ∨ ¬ v 117
  c3142 : ¬ v 480 ∨ ¬ v 63 ∨ v 11
  c3143 : ¬ v 480 ∨ ¬ v 88 ∨ v 12
  c3144 : ¬ v 480 ∨ ¬ v 89 ∨ v 18
  c3145 : ¬ v 480 ∨ ¬ v 90 ∨ v 24
  c3146 : ¬ v 480 ∨ ¬ v 91 ∨ v 30
  c3147 : ¬ v 480 ∨ ¬ v 92 ∨ v 36
  c3148 : ¬ v 480 ∨ ¬ v 93 ∨ v 42
  c3149 : ¬ v 481 ∨ v 310
  c3150 : ¬ v 481 ∨ ¬ v 312
  c3157 : ¬ v 481 ∨ ¬ v 49 ∨ v 42
  c3158 : v 24 ∨ v 477 ∨ v 478 ∨ v 479 ∨ v 480 ∨ v 481
  c3159 : v 482 ∨ v 483 ∨ v 484 ∨ v 485 ∨ v 486
  c3161 : v 487 ∨ v 488 ∨ v 489 ∨ v 490
  c3163 : ¬ v 487 ∨ v 98
  c3165 : ¬ v 488 ∨ v 104
  c3166 : ¬ v 489 ∨ v 349
  c3167 : ¬ v 489 ∨ v 110
  c3168 : ¬ v 490 ∨ v 350
  c3169 : ¬ v 490 ∨ v 116
  c3170 : ¬ v 482 ∨ v 98
  c3177 : ¬ v 483 ∨ v 104
  c3179 : ¬ v 483 ∨ ¬ v 79 ∨ v 25
  c3180 : ¬ v 483 ∨ ¬ v 101 ∨ v 26
  c3181 : ¬ v 483 ∨ ¬ v 102 ∨ v 27
  c3182 : ¬ v 483 ∨ ¬ v 103 ∨ v 28
  c3183 : ¬ v 483 ∨ ¬ v 105 ∨ v 30
  c3184 : ¬ v 484 ∨ v 110
  c3185 : ¬ v 484 ∨ ¬ v 84
  c3186 : ¬ v 484 ∨ ¬ v 80 ∨ v 25
  c3187 : ¬ v 484 ∨ ¬ v 107 ∨ v 26
  c3188 : ¬ v 484 ∨ ¬ v 108 ∨ v 27
  c3189 : ¬ v 484 ∨ ¬ v 109 ∨ v 28
  c3190 : ¬ v 484 ∨ ¬ v 111 ∨ v 30
  c3191 : ¬ v 485 ∨ v 116
  c3192 : ¬ v 485 ∨ ¬ v 91
  c3193 : ¬ v 485 ∨ ¬ v 87 ∨ v 25
  c3194 : ¬ v 485 ∨ ¬ v 113 ∨ v 26
  c3195 : ¬ v 485 ∨ ¬ v 114 ∨ v 27
  c3196 : ¬ v 485 ∨ ¬ v 115 ∨ v 28
  c3197 : ¬ v 485 ∨ ¬ v 117 ∨ v 30
  c3198 : ¬ v 486 ∨ v 311
  c3200 : ¬ v 486 ∨ ¬ v 307 ∨ v 25
  c3201 : ¬ v 486 ∨ ¬ v 308 ∨ v 26
  c3202 : ¬ v 486 ∨ ¬ v 309 ∨ v 27
  c3203 : ¬ v 486 ∨ ¬ v 310 ∨ v 28
  c3204 : ¬ v 486 ∨ ¬ v 312 ∨ v 30
  c3205 : ¬ v 491 ∨ v 98
  c3214 : ¬ v 492 ∨ v 104
  c3215 : ¬ v 492 ∨ ¬ v 79
  c3223 : ¬ v 493 ∨ v 110
  c3224 : ¬ v 493 ∨ ¬ v 80
  c3225 : ¬ v 493 ∨ ¬ v 62 ∨ v 1
  c3226 : ¬ v 493 ∨ ¬ v 81 ∨ v 3
  c3227 : ¬ v 493 ∨ ¬ v 82 ∨ v 13
  c3228 : ¬ v 493 ∨ ¬ v 83 ∨ v 19
  c3229 : ¬ v 493 ∨ ¬ v 84 ∨ v 25
  c3230 : ¬ v 493 ∨ ¬ v 85 ∨ v 31

structure Input25 (v : Nat → Prop) : Prop where
  c3231 : ¬ v 493 ∨ ¬ v 86 ∨ v 37
  c3232 : ¬ v 494 ∨ v 116
  c3233 : ¬ v 494 ∨ ¬ v 87
  c3234 : ¬ v 494 ∨ ¬ v 63 ∨ v 1
  c3235 : ¬ v 494 ∨ ¬ v 88 ∨ v 3
  c3236 : ¬ v 494 ∨ ¬ v 89 ∨ v 13
  c3237 : ¬ v 494 ∨ ¬ v 90 ∨ v 19
  c3238 : ¬ v 494 ∨ ¬ v 91 ∨ v 25
  c3239 : ¬ v 494 ∨ ¬ v 92 ∨ v 31
  c3240 : ¬ v 494 ∨ ¬ v 93 ∨ v 37
  c3241 : ¬ v 495 ∨ v 311
  c3242 : ¬ v 495 ∨ ¬ v 307
  c3249 : ¬ v 495 ∨ ¬ v 49 ∨ v 37
  c3250 : v 25 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494 ∨ v 495
  c3251 : ¬ v 496 ∨ v 98
  c3260 : ¬ v 497 ∨ v 104
  c3261 : ¬ v 497 ∨ ¬ v 101
  c3269 : ¬ v 498 ∨ v 110
  c3270 : ¬ v 498 ∨ ¬ v 107
  c3271 : ¬ v 498 ∨ ¬ v 62 ∨ v 2
  c3272 : ¬ v 498 ∨ ¬ v 81 ∨ v 4
  c3274 : ¬ v 498 ∨ ¬ v 83 ∨ v 20
  c3275 : ¬ v 498 ∨ ¬ v 84 ∨ v 26
  c3276 : ¬ v 498 ∨ ¬ v 85 ∨ v 32
  c3277 : ¬ v 498 ∨ ¬ v 86 ∨ v 38
  c3278 : ¬ v 499 ∨ v 116
  c3279 : ¬ v 499 ∨ ¬ v 113
  c3280 : ¬ v 499 ∨ ¬ v 63 ∨ v 2
  c3281 : ¬ v 499 ∨ ¬ v 88 ∨ v 4
  c3282 : ¬ v 499 ∨ ¬ v 89 ∨ v 14
  c3283 : ¬ v 499 ∨ ¬ v 90 ∨ v 20
  c3284 : ¬ v 499 ∨ ¬ v 91 ∨ v 26
  c3285 : ¬ v 499 ∨ ¬ v 92 ∨ v 32
  c3286 : ¬ v 499 ∨ ¬ v 93 ∨ v 38
  c3287 : ¬ v 500 ∨ v 311
  c3288 : ¬ v 500 ∨ ¬ v 308
  c3295 : ¬ v 500 ∨ ¬ v 49 ∨ v 38
  c3296 : v 26 ∨ v 496 ∨ v 497 ∨ v 498 ∨ v 499 ∨ v 500
  c3297 : ¬ v 501 ∨ v 98
  c3307 : ¬ v 502 ∨ ¬ v 102
  c3315 : ¬ v 503 ∨ v 110
  c3316 : ¬ v 503 ∨ ¬ v 108
  c3317 : ¬ v 503 ∨ ¬ v 62 ∨ v 5
  c3319 : ¬ v 503 ∨ ¬ v 82 ∨ v 15
  c3320 : ¬ v 503 ∨ ¬ v 83 ∨ v 21
  c3321 : ¬ v 503 ∨ ¬ v 84 ∨ v 27
  c3323 : ¬ v 503 ∨ ¬ v 86 ∨ v 39
  c3324 : ¬ v 504 ∨ v 116
  c3325 : ¬ v 504 ∨ ¬ v 114
  c3326 : ¬ v 504 ∨ ¬ v 63 ∨ v 5
  c3328 : ¬ v 504 ∨ ¬ v 89 ∨ v 15
  c3329 : ¬ v 504 ∨ ¬ v 90 ∨ v 21
  c3330 : ¬ v 504 ∨ ¬ v 91 ∨ v 27
  c3331 : ¬ v 504 ∨ ¬ v 92 ∨ v 33
  c3332 : ¬ v 504 ∨ ¬ v 93 ∨ v 39
  c3333 : ¬ v 505 ∨ v 311
  c3334 : ¬ v 505 ∨ ¬ v 309
  c3341 : ¬ v 505 ∨ ¬ v 49 ∨ v 39
  c3342 : v 27 ∨ v 501 ∨ v 502 ∨ v 503 ∨ v 504 ∨ v 505
  c3343 : ¬ v 506 ∨ v 98
  c3352 : ¬ v 507 ∨ v 104
  c3353 : ¬ v 507 ∨ ¬ v 103
  c3361 : ¬ v 508 ∨ v 110
  c3362 : ¬ v 508 ∨ ¬ v 109
  c3363 : ¬ v 508 ∨ ¬ v 62 ∨ v 7
  c3364 : ¬ v 508 ∨ ¬ v 81 ∨ v 8
  c3365 : ¬ v 508 ∨ ¬ v 82 ∨ v 16
  c3366 : ¬ v 508 ∨ ¬ v 83 ∨ v 22
  c3367 : ¬ v 508 ∨ ¬ v 84 ∨ v 28
  c3368 : ¬ v 508 ∨ ¬ v 85 ∨ v 34
  c3369 : ¬ v 508 ∨ ¬ v 86 ∨ v 40
  c3370 : ¬ v 509 ∨ v 116
  c3371 : ¬ v 509 ∨ ¬ v 115
  c3372 : ¬ v 509 ∨ ¬ v 63 ∨ v 7
  c3373 : ¬ v 509 ∨ ¬ v 88 ∨ v 8
  c3375 : ¬ v 509 ∨ ¬ v 90 ∨ v 22
  c3376 : ¬ v 509 ∨ ¬ v 91 ∨ v 28
  c3377 : ¬ v 509 ∨ ¬ v 92 ∨ v 34
  c3378 : ¬ v 509 ∨ ¬ v 93 ∨ v 40
  c3379 : ¬ v 510 ∨ v 311

structure Input26 (v : Nat → Prop) : Prop where
  c3380 : ¬ v 510 ∨ ¬ v 310
  c3387 : ¬ v 510 ∨ ¬ v 49 ∨ v 40
  c3388 : v 28 ∨ v 506 ∨ v 507 ∨ v 508 ∨ v 509 ∨ v 510
  c3389 : ¬ v 511 ∨ v 98
  c3398 : ¬ v 512 ∨ v 104
  c3399 : ¬ v 512 ∨ ¬ v 105
  c3407 : ¬ v 513 ∨ v 110
  c3408 : ¬ v 513 ∨ ¬ v 111
  c3411 : ¬ v 513 ∨ ¬ v 82 ∨ v 18
  c3412 : ¬ v 513 ∨ ¬ v 83 ∨ v 24
  c3413 : ¬ v 513 ∨ ¬ v 84 ∨ v 30
  c3414 : ¬ v 513 ∨ ¬ v 85 ∨ v 36
  c3415 : ¬ v 513 ∨ ¬ v 86 ∨ v 42
  c3416 : ¬ v 514 ∨ v 116
  c3417 : ¬ v 514 ∨ ¬ v 117
  c3420 : ¬ v 514 ∨ ¬ v 89 ∨ v 18
  c3421 : ¬ v 514 ∨ ¬ v 90 ∨ v 24
  c3423 : ¬ v 514 ∨ ¬ v 92 ∨ v 36
  c3424 : ¬ v 514 ∨ ¬ v 93 ∨ v 42
  c3425 : ¬ v 515 ∨ v 311
  c3426 : ¬ v 515 ∨ ¬ v 312
  c3433 : ¬ v 515 ∨ ¬ v 49 ∨ v 42
  c3434 : v 30 ∨ v 511 ∨ v 512 ∨ v 513 ∨ v 514 ∨ v 515
  c3435 : v 516 ∨ v 517 ∨ v 518 ∨ v 519 ∨ v 520
  c3437 : v 521 ∨ v 522 ∨ v 523 ∨ v 524
  c3439 : ¬ v 521 ∨ v 99
  c3441 : ¬ v 522 ∨ v 105
  c3442 : ¬ v 523 ∨ v 349
  c3443 : ¬ v 523 ∨ v 111
  c3444 : ¬ v 524 ∨ v 350
  c3445 : ¬ v 524 ∨ v 117
  c3446 : ¬ v 516 ∨ v 99
  c3453 : ¬ v 517 ∨ v 105
  c3455 : ¬ v 517 ∨ ¬ v 79 ∨ v 31
  c3456 : ¬ v 517 ∨ ¬ v 101 ∨ v 32
  c3457 : ¬ v 517 ∨ ¬ v 102 ∨ v 33
  c3458 : ¬ v 517 ∨ ¬ v 103 ∨ v 34
  c3459 : ¬ v 517 ∨ ¬ v 104 ∨ v 35
  c3460 : ¬ v 518 ∨ v 111
  c3461 : ¬ v 518 ∨ ¬ v 85
  c3462 : ¬ v 518 ∨ ¬ v 80 ∨ v 31
  c3463 : ¬ v 518 ∨ ¬ v 107 ∨ v 32
  c3464 : ¬ v 518 ∨ ¬ v 108 ∨ v 33
  c3465 : ¬ v 518 ∨ ¬ v 109 ∨ v 34
  c3466 : ¬ v 518 ∨ ¬ v 110 ∨ v 35
  c3467 : ¬ v 519 ∨ v 117
  c3468 : ¬ v 519 ∨ ¬ v 92
  c3469 : ¬ v 519 ∨ ¬ v 87 ∨ v 31
  c3470 : ¬ v 519 ∨ ¬ v 113 ∨ v 32
  c3471 : ¬ v 519 ∨ ¬ v 114 ∨ v 33
  c3472 : ¬ v 519 ∨ ¬ v 115 ∨ v 34
  c3473 : ¬ v 519 ∨ ¬ v 116 ∨ v 35
  c3474 : ¬ v 520 ∨ v 312
  c3476 : ¬ v 520 ∨ ¬ v 307 ∨ v 31
  c3477 : ¬ v 520 ∨ ¬ v 308 ∨ v 32
  c3478 : ¬ v 520 ∨ ¬ v 309 ∨ v 33
  c3479 : ¬ v 520 ∨ ¬ v 310 ∨ v 34
  c3480 : ¬ v 520 ∨ ¬ v 311 ∨ v 35
  c3481 : ¬ v 525 ∨ v 99
  c3490 : ¬ v 526 ∨ v 105
  c3491 : ¬ v 526 ∨ ¬ v 79
  c3499 : ¬ v 527 ∨ v 111
  c3500 : ¬ v 527 ∨ ¬ v 80
  c3501 : ¬ v 527 ∨ ¬ v 62 ∨ v 1
  c3502 : ¬ v 527 ∨ ¬ v 81 ∨ v 3
  c3503 : ¬ v 527 ∨ ¬ v 82 ∨ v 13
  c3504 : ¬ v 527 ∨ ¬ v 83 ∨ v 19
  c3505 : ¬ v 527 ∨ ¬ v 84 ∨ v 25
  c3506 : ¬ v 527 ∨ ¬ v 85 ∨ v 31
  c3507 : ¬ v 527 ∨ ¬ v 86 ∨ v 37
  c3508 : ¬ v 528 ∨ v 117
  c3509 : ¬ v 528 ∨ ¬ v 87
  c3510 : ¬ v 528 ∨ ¬ v 63 ∨ v 1
  c3511 : ¬ v 528 ∨ ¬ v 88 ∨ v 3
  c3512 : ¬ v 528 ∨ ¬ v 89 ∨ v 13
  c3513 : ¬ v 528 ∨ ¬ v 90 ∨ v 19
  c3514 : ¬ v 528 ∨ ¬ v 91 ∨ v 25
  c3515 : ¬ v 528 ∨ ¬ v 92 ∨ v 31
  c3516 : ¬ v 528 ∨ ¬ v 93 ∨ v 37
  c3517 : ¬ v 529 ∨ v 312

structure Input27 (v : Nat → Prop) : Prop where
  c3518 : ¬ v 529 ∨ ¬ v 307
  c3525 : ¬ v 529 ∨ ¬ v 49 ∨ v 37
  c3526 : v 31 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 528 ∨ v 529
  c3527 : ¬ v 530 ∨ v 99
  c3537 : ¬ v 531 ∨ ¬ v 101
  c3545 : ¬ v 532 ∨ v 111
  c3546 : ¬ v 532 ∨ ¬ v 107
  c3547 : ¬ v 532 ∨ ¬ v 62 ∨ v 2
  c3548 : ¬ v 532 ∨ ¬ v 81 ∨ v 4
  c3549 : ¬ v 532 ∨ ¬ v 82 ∨ v 14
  c3550 : ¬ v 532 ∨ ¬ v 83 ∨ v 20
  c3552 : ¬ v 532 ∨ ¬ v 85 ∨ v 32
  c3553 : ¬ v 532 ∨ ¬ v 86 ∨ v 38
  c3554 : ¬ v 533 ∨ v 117
  c3555 : ¬ v 533 ∨ ¬ v 113
  c3556 : ¬ v 533 ∨ ¬ v 63 ∨ v 2
  c3557 : ¬ v 533 ∨ ¬ v 88 ∨ v 4
  c3558 : ¬ v 533 ∨ ¬ v 89 ∨ v 14
  c3559 : ¬ v 533 ∨ ¬ v 90 ∨ v 20
  c3560 : ¬ v 533 ∨ ¬ v 91 ∨ v 26
  c3561 : ¬ v 533 ∨ ¬ v 92 ∨ v 32
  c3562 : ¬ v 533 ∨ ¬ v 93 ∨ v 38
  c3563 : ¬ v 534 ∨ v 312
  c3564 : ¬ v 534 ∨ ¬ v 308
  c3571 : ¬ v 534 ∨ ¬ v 49 ∨ v 38
  c3572 : v 32 ∨ v 530 ∨ v 531 ∨ v 532 ∨ v 533 ∨ v 534
  c3573 : ¬ v 535 ∨ v 99
  c3582 : ¬ v 536 ∨ v 105
  c3583 : ¬ v 536 ∨ ¬ v 102
  c3591 : ¬ v 537 ∨ v 111
  c3592 : ¬ v 537 ∨ ¬ v 108
  c3593 : ¬ v 537 ∨ ¬ v 62 ∨ v 5
  c3594 : ¬ v 537 ∨ ¬ v 81 ∨ v 6
  c3595 : ¬ v 537 ∨ ¬ v 82 ∨ v 15
  c3596 : ¬ v 537 ∨ ¬ v 83 ∨ v 21
  c3598 : ¬ v 537 ∨ ¬ v 85 ∨ v 33
  c3599 : ¬ v 537 ∨ ¬ v 86 ∨ v 39
  c3600 : ¬ v 538 ∨ v 117
  c3601 : ¬ v 538 ∨ ¬ v 114
  c3602 : ¬ v 538 ∨ ¬ v 63 ∨ v 5
  c3603 : ¬ v 538 ∨ ¬ v 88 ∨ v 6
  c3604 : ¬ v 538 ∨ ¬ v 89 ∨ v 15
  c3606 : ¬ v 538 ∨ ¬ v 91 ∨ v 27
  c3607 : ¬ v 538 ∨ ¬ v 92 ∨ v 33
  c3608 : ¬ v 538 ∨ ¬ v 93 ∨ v 39
  c3609 : ¬ v 539 ∨ v 312
  c3610 : ¬ v 539 ∨ ¬ v 309
  c3617 : ¬ v 539 ∨ ¬ v 49 ∨ v 39
  c3618 : v 33 ∨ v 535 ∨ v 536 ∨ v 537 ∨ v 538 ∨ v 539
  c3619 : ¬ v 540 ∨ v 99
  c3628 : ¬ v 541 ∨ v 105
  c3629 : ¬ v 541 ∨ ¬ v 103
  c3637 : ¬ v 542 ∨ v 111
  c3638 : ¬ v 542 ∨ ¬ v 109
  c3639 : ¬ v 542 ∨ ¬ v 62 ∨ v 7
  c3642 : ¬ v 542 ∨ ¬ v 83 ∨ v 22
  c3643 : ¬ v 542 ∨ ¬ v 84 ∨ v 28
  c3644 : ¬ v 542 ∨ ¬ v 85 ∨ v 34
  c3645 : ¬ v 542 ∨ ¬ v 86 ∨ v 40
  c3646 : ¬ v 543 ∨ v 117
  c3647 : ¬ v 543 ∨ ¬ v 115
  c3648 : ¬ v 543 ∨ ¬ v 63 ∨ v 7
  c3649 : ¬ v 543 ∨ ¬ v 88 ∨ v 8
  c3650 : ¬ v 543 ∨ ¬ v 89 ∨ v 16
  c3651 : ¬ v 543 ∨ ¬ v 90 ∨ v 22
  c3652 : ¬ v 543 ∨ ¬ v 91 ∨ v 28
  c3653 : ¬ v 543 ∨ ¬ v 92 ∨ v 34
  c3654 : ¬ v 543 ∨ ¬ v 93 ∨ v 40
  c3655 : ¬ v 544 ∨ v 312
  c3656 : ¬ v 544 ∨ ¬ v 310
  c3663 : ¬ v 544 ∨ ¬ v 49 ∨ v 40
  c3664 : v 34 ∨ v 540 ∨ v 541 ∨ v 542 ∨ v 543 ∨ v 544
  c3665 : ¬ v 545 ∨ v 99
  c3675 : ¬ v 546 ∨ ¬ v 104
  c3683 : ¬ v 547 ∨ v 111
  c3684 : ¬ v 547 ∨ ¬ v 110
  c3685 : ¬ v 547 ∨ ¬ v 62 ∨ v 9
  c3686 : ¬ v 547 ∨ ¬ v 81 ∨ v 10
  c3687 : ¬ v 547 ∨ ¬ v 82 ∨ v 17
  c3688 : ¬ v 547 ∨ ¬ v 83 ∨ v 23

structure Input28 (v : Nat → Prop) : Prop where
  c3689 : ¬ v 547 ∨ ¬ v 84 ∨ v 29
  c3690 : ¬ v 547 ∨ ¬ v 85 ∨ v 35
  c3691 : ¬ v 547 ∨ ¬ v 86 ∨ v 41
  c3692 : ¬ v 548 ∨ v 117
  c3693 : ¬ v 548 ∨ ¬ v 116
  c3694 : ¬ v 548 ∨ ¬ v 63 ∨ v 9
  c3695 : ¬ v 548 ∨ ¬ v 88 ∨ v 10
  c3696 : ¬ v 548 ∨ ¬ v 89 ∨ v 17
  c3697 : ¬ v 548 ∨ ¬ v 90 ∨ v 23
  c3698 : ¬ v 548 ∨ ¬ v 91 ∨ v 29
  c3699 : ¬ v 548 ∨ ¬ v 92 ∨ v 35
  c3700 : ¬ v 548 ∨ ¬ v 93 ∨ v 41
  c3701 : ¬ v 549 ∨ v 312
  c3702 : ¬ v 549 ∨ ¬ v 311
  c3709 : ¬ v 549 ∨ ¬ v 49 ∨ v 41
  c3710 : v 35 ∨ v 545 ∨ v 546 ∨ v 547 ∨ v 548 ∨ v 549
  c3725 : ¬ v 349 ∨ ¬ v 62
  c3726 : ¬ v 349 ∨ ¬ v 81
  c3727 : ¬ v 349 ∨ ¬ v 82
  c3728 : ¬ v 349 ∨ ¬ v 83
  c3729 : ¬ v 349 ∨ ¬ v 84
  c3730 : ¬ v 349 ∨ ¬ v 85
  c3731 : ¬ v 349 ∨ ¬ v 86
  c3732 : ¬ v 350 ∨ ¬ v 63
  c3733 : ¬ v 350 ∨ ¬ v 88
  c3734 : ¬ v 350 ∨ ¬ v 89
  c3735 : ¬ v 350 ∨ ¬ v 90
  c3736 : ¬ v 350 ∨ ¬ v 91
  c3737 : ¬ v 350 ∨ ¬ v 92
  c3738 : ¬ v 350 ∨ ¬ v 93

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

theorem neg1x0 {p0 : Prop} (h : ¬ (p0)) : ¬ p0 := fun z => h z
theorem neg2x0 {p0 p1 : Prop} (h : ¬ (p0 ∨ p1)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg2x1 {p0 p1 : Prop} (h : ¬ (p0 ∨ p1)) : ¬ p1 := fun z => h (Or.inr z)
theorem neg3x0 {p0 p1 p2 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg3x1 {p0 p1 p2 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg3x2 {p0 p1 p2 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2)) : ¬ p2 := fun z => h (Or.inr (Or.inr z))
theorem neg4x0 {p0 p1 p2 p3 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg4x1 {p0 p1 p2 p3 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg4x2 {p0 p1 p2 p3 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg4x3 {p0 p1 p2 p3 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr z)))
theorem neg5x0 {p0 p1 p2 p3 p4 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg5x1 {p0 p1 p2 p3 p4 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg5x2 {p0 p1 p2 p3 p4 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg5x3 {p0 p1 p2 p3 p4 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg5x4 {p0 p1 p2 p3 p4 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr z))))
theorem neg6x0 {p0 p1 p2 p3 p4 p5 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg6x1 {p0 p1 p2 p3 p4 p5 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg6x2 {p0 p1 p2 p3 p4 p5 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg6x3 {p0 p1 p2 p3 p4 p5 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg6x4 {p0 p1 p2 p3 p4 p5 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg6x5 {p0 p1 p2 p3 p4 p5 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))
theorem neg7x0 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg7x1 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg7x2 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg7x3 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg7x4 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg7x5 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg7x6 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))
theorem neg8x0 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg8x1 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg8x2 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg8x3 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg8x4 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg8x5 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg8x6 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg8x7 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))
theorem neg9x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg9x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg9x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg9x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg9x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg9x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg9x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg9x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg9x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))
theorem neg10x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg10x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg10x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg10x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg10x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg10x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg10x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg10x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg10x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg10x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))
theorem neg11x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg11x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg11x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg11x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg11x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg11x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg11x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg11x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg11x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg11x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg11x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))
theorem neg12x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg12x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg12x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg12x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg12x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg12x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg12x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg12x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg12x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg12x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg12x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))
theorem neg13x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg13x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg13x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg13x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg13x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg13x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg13x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg13x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg13x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg13x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg13x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg13x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg13x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))
theorem neg14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg14x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg14x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg14x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg14x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg14x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg14x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg14x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg14x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg14x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg14x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg14x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg14x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg14x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))
theorem neg15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg15x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg15x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg15x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg15x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg15x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg15x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg15x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg15x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg15x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg15x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg15x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg15x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg15x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))
theorem neg16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg16x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg16x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg16x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg16x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg16x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg16x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg16x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg16x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg16x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg16x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg16x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg16x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg16x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))
theorem neg17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg17x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg17x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg17x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg17x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg17x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg17x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg17x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg17x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg17x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg17x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg17x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg17x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg17x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg17x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg17x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))
theorem neg18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg18x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg18x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg18x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg18x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg18x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg18x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg18x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg18x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg18x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg18x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg18x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg18x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg18x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg18x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg18x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg18x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))
theorem neg19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg19x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg19x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg19x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg19x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg19x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg19x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg19x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg19x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg19x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg19x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg19x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg19x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg19x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg19x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg19x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg19x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg19x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg19x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))
theorem neg20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg20x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg20x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg20x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg20x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg20x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg20x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg20x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg20x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg20x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg20x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg20x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg20x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg20x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg20x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg20x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg20x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg20x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg20x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))
theorem neg21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg21x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg21x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg21x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg21x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg21x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg21x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg21x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg21x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg21x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg21x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg21x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg21x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg21x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg21x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg21x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg21x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg21x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg21x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg21x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))
theorem neg22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg22x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg22x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg22x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg22x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg22x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg22x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg22x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg22x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg22x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg22x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg22x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg22x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg22x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg22x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg22x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg22x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg22x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg22x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg22x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg22x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))
theorem neg23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg23x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg23x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg23x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg23x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg23x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg23x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg23x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg23x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg23x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg23x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg23x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg23x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg23x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg23x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg23x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg23x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg23x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg23x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg23x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg23x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg23x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg23x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))
theorem neg24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg24x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg24x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg24x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg24x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg24x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg24x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg24x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg24x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg24x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg24x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg24x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg24x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg24x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg24x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg24x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg24x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg24x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg24x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg24x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg24x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg24x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg24x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))
theorem neg25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg25x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg25x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg25x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg25x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg25x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg25x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg25x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg25x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg25x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg25x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg25x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg25x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg25x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg25x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg25x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg25x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg25x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg25x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg25x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg25x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg25x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg25x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg25x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg25x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))
theorem neg26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg26x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg26x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg26x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg26x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg26x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg26x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg26x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg26x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg26x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg26x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg26x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg26x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg26x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg26x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg26x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg26x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg26x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg26x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg26x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg26x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg26x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg26x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg26x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg26x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg26x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))
theorem neg27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg27x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg27x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg27x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg27x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg27x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg27x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg27x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg27x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg27x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg27x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg27x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg27x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg27x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg27x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg27x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg27x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg27x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg27x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg27x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg27x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg27x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg27x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg27x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg27x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg27x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))
theorem neg28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg28x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg28x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg28x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg28x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg28x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg28x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg28x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg28x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg28x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg28x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg28x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg28x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg28x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg28x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg28x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg28x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg28x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg28x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg28x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg28x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg28x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg28x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg28x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg28x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg28x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg28x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg28x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))
theorem neg29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg29x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg29x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg29x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg29x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg29x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg29x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg29x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg29x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg29x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg29x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg29x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg29x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg29x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg29x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg29x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg29x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg29x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg29x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg29x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg29x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg29x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg29x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg29x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg29x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg29x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg29x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg29x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg29x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))
theorem neg30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg30x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg30x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg30x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg30x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg30x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg30x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg30x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg30x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg30x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg30x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg30x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg30x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg30x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg30x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg30x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg30x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg30x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg30x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg30x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg30x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg30x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg30x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg30x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg30x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg30x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg30x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg30x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg30x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg30x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))
theorem neg31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg31x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg31x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg31x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg31x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg31x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg31x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg31x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg31x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg31x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg31x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg31x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg31x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg31x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg31x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg31x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg31x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg31x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg31x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg31x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg31x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg31x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg31x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg31x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg31x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg31x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg31x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg31x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg31x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg31x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg31x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))
theorem neg32x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg32x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg32x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg32x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg32x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg32x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg32x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg32x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg32x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg32x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg32x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg32x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg32x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg32x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg32x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg32x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg32x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg32x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg32x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg32x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg32x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg32x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg32x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg32x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg32x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg32x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg32x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg32x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg32x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg32x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg32x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg32x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))
theorem neg33x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg33x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg33x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg33x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg33x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg33x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg33x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg33x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg33x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg33x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg33x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg33x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg33x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg33x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg33x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg33x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg33x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg33x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg33x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg33x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg33x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg33x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg33x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg33x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg33x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg33x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg33x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg33x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg33x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg33x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg33x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg33x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg33x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))
theorem neg34x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg34x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg34x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg34x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg34x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg34x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg34x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg34x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg34x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg34x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg34x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg34x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg34x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg34x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg34x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg34x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg34x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg34x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg34x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg34x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg34x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg34x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg34x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg34x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg34x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg34x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg34x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg34x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg34x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg34x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg34x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg34x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg34x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg34x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))
theorem neg35x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg35x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg35x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg35x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg35x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg35x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg35x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg35x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg35x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg35x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg35x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg35x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg35x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg35x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg35x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg35x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg35x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg35x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg35x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg35x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg35x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg35x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg35x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg35x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg35x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg35x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg35x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg35x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg35x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg35x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg35x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg35x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg35x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg35x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg35x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))))
theorem neg42x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg42x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg42x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg42x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg42x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg42x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg42x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg42x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg42x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg42x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg42x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg42x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg42x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg42x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg42x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg42x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg42x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg42x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg42x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg42x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg42x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg42x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg42x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg42x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg42x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg42x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg42x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg42x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg42x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg42x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg42x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg42x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg42x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg42x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg42x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg42x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
theorem neg42x36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p36 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
theorem neg42x37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p37 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))
theorem neg42x38 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p38 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))
theorem neg42x39 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p39 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))
theorem neg42x40 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p40 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))
theorem neg42x41 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41)) : ¬ p41 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))))))))
theorem i1 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4 := h.g0.c1
theorem i2 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 := h.g0.c2
theorem i3 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8 := h.g0.c3
theorem i4 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10 := h.g0.c4
theorem i5 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12 := h.g0.c5
theorem i6 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6 := h.g0.c6
theorem i7 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8 := h.g0.c7
theorem i8 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10 := h.g0.c8
theorem i9 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12 := h.g0.c9
theorem i10 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8 := h.g0.c10
theorem i11 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10 := h.g0.c11
theorem i12 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12 := h.g0.c12
theorem i13 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10 := h.g0.c13
theorem i14 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12 := h.g0.c14
theorem i15 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12 := h.g0.c15
theorem i16 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c16
theorem i17 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c17
theorem i18 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c18
theorem i19 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17 := h.g0.c19
theorem i20 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 18 := h.g0.c20
theorem i21 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c21
theorem i22 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c22
theorem i23 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 17 := h.g0.c23
theorem i24 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 18 := h.g0.c24
theorem i25 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c25
theorem i26 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17 := h.g0.c26
theorem i27 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 18 := h.g0.c27
theorem i28 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 17 := h.g0.c28
theorem i29 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 18 := h.g0.c29
theorem i30 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 18 := h.g0.c30
theorem i31 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 20 := h.g0.c31
theorem i32 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 21 := h.g0.c32
theorem i33 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 19 ∨ ¬ v 22 := h.g0.c33
theorem i34 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 19 ∨ ¬ v 23 := h.g0.c34
theorem i35 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 24 := h.g0.c35
theorem i36 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c36
theorem i37 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 22 := h.g0.c37
theorem i38 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 23 := h.g0.c38
theorem i39 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 20 ∨ ¬ v 24 := h.g0.c39
theorem i40 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c40
theorem i41 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 23 := h.g0.c41
theorem i42 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 21 ∨ ¬ v 24 := h.g0.c42
theorem i43 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 23 := h.g0.c43
theorem i44 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 24 := h.g0.c44
theorem i45 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 24 := h.g0.c45
theorem i46 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 25 ∨ ¬ v 26 := h.g0.c46
theorem i47 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 25 ∨ ¬ v 27 := h.g0.c47
theorem i48 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 25 ∨ ¬ v 28 := h.g0.c48
theorem i49 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 29 := h.g0.c49
theorem i50 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 30 := h.g0.c50
theorem i51 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 27 := h.g0.c51
theorem i52 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 28 := h.g0.c52
theorem i53 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 26 ∨ ¬ v 29 := h.g0.c53
theorem i54 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 30 := h.g0.c54
theorem i55 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 27 ∨ ¬ v 28 := h.g0.c55
theorem i56 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 27 ∨ ¬ v 29 := h.g0.c56
theorem i57 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 30 := h.g0.c57
theorem i58 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 28 ∨ ¬ v 29 := h.g0.c58
theorem i59 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 28 ∨ ¬ v 30 := h.g0.c59
theorem i60 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c60
theorem i61 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 31 ∨ ¬ v 32 := h.g0.c61
theorem i62 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 31 ∨ ¬ v 33 := h.g0.c62
theorem i63 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 34 := h.g0.c63
theorem i64 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 35 := h.g0.c64
theorem i65 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 36 := h.g0.c65
theorem i66 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 32 ∨ ¬ v 33 := h.g0.c66
theorem i67 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 34 := h.g0.c67
theorem i68 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 35 := h.g0.c68
theorem i69 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 36 := h.g0.c69
theorem i70 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 34 := h.g0.c70
theorem i71 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 35 := h.g0.c71
theorem i72 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 36 := h.g0.c72
theorem i73 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 35 := h.g0.c73
theorem i74 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 34 ∨ ¬ v 36 := h.g0.c74
theorem i75 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 36 := h.g0.c75
theorem i76 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 38 := h.g0.c76
theorem i77 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 39 := h.g0.c77
theorem i78 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 40 := h.g0.c78
theorem i79 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 41 := h.g0.c79
theorem i80 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 42 := h.g0.c80
theorem i81 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 39 := h.g1.c81
theorem i82 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 40 := h.g1.c82
theorem i83 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 41 := h.g1.c83
theorem i84 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 42 := h.g1.c84
theorem i85 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 39 ∨ ¬ v 40 := h.g1.c85
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 41 := h.g1.c86
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 42 := h.g1.c87
theorem i88 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 41 := h.g1.c88
theorem i89 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 42 := h.g1.c89
theorem i90 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 42 := h.g1.c90
theorem i91 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 14 := h.g1.c91
theorem i92 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 15 := h.g1.c92
theorem i93 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 16 := h.g1.c93
theorem i94 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 17 := h.g1.c94
theorem i95 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 18 := h.g1.c95
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 15 := h.g1.c96
theorem i97 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 16 := h.g1.c97
theorem i98 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 17 := h.g1.c98
theorem i99 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 18 := h.g1.c99
theorem i100 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 16 := h.g1.c100
theorem i101 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 17 := h.g1.c101
theorem i102 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 18 := h.g1.c102
theorem i103 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 17 := h.g1.c103
theorem i104 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 18 := h.g1.c104
theorem i105 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 18 := h.g1.c105
theorem i106 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20 := h.g1.c106
theorem i107 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21 := h.g1.c107
theorem i108 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 22 := h.g1.c108
theorem i109 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23 := h.g1.c109
theorem i110 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 24 := h.g1.c110
theorem i111 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21 := h.g1.c111
theorem i112 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 22 := h.g1.c112
theorem i113 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23 := h.g1.c113
theorem i114 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 24 := h.g1.c114
theorem i115 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 22 := h.g1.c115
theorem i116 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23 := h.g1.c116
theorem i117 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 24 := h.g1.c117
theorem i118 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 23 := h.g1.c118
theorem i119 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 24 := h.g1.c119
theorem i120 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 24 := h.g1.c120
theorem i121 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26 := h.g1.c121
theorem i122 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27 := h.g1.c122
theorem i123 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28 := h.g1.c123
theorem i124 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29 := h.g1.c124
theorem i125 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 25 ∨ ¬ v 30 := h.g1.c125
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27 := h.g1.c126
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28 := h.g1.c127
theorem i128 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29 := h.g1.c128
theorem i129 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 30 := h.g1.c129
theorem i130 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28 := h.g1.c130
theorem i131 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 29 := h.g1.c131
theorem i132 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30 := h.g1.c132
theorem i133 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29 := h.g1.c133
theorem i134 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30 := h.g1.c134
theorem i135 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 := h.g1.c135
theorem i136 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 31 ∨ ¬ v 32 := h.g1.c136
theorem i137 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 33 := h.g1.c137
theorem i138 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 34 := h.g1.c138
theorem i139 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 35 := h.g1.c139
theorem i140 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 36 := h.g1.c140
theorem i141 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 33 := h.g1.c141
theorem i142 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 32 ∨ ¬ v 34 := h.g1.c142
theorem i143 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 35 := h.g1.c143
theorem i144 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 36 := h.g1.c144
theorem i145 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 34 := h.g1.c145
theorem i146 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 35 := h.g1.c146
theorem i147 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36 := h.g1.c147
theorem i148 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c148
theorem i149 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 34 ∨ ¬ v 36 := h.g1.c149
theorem i150 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 36 := h.g1.c150
theorem i151 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 37 ∨ ¬ v 38 := h.g1.c151
theorem i152 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 39 := h.g1.c152
theorem i153 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40 := h.g1.c153
theorem i154 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 41 := h.g1.c154
theorem i155 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 42 := h.g1.c155
theorem i156 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 39 := h.g1.c156
theorem i157 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 40 := h.g1.c157
theorem i158 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 41 := h.g1.c158
theorem i159 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 38 ∨ ¬ v 42 := h.g1.c159
theorem i160 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 40 := h.g1.c160
theorem i161 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 41 := h.g2.c161
theorem i162 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 39 ∨ ¬ v 42 := h.g2.c162
theorem i163 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 41 := h.g2.c163
theorem i164 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c164
theorem i165 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 42 := h.g2.c165
theorem i166 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 20 := h.g2.c166
theorem i167 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 21 := h.g2.c167
theorem i168 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 22 := h.g2.c168
theorem i169 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 23 := h.g2.c169
theorem i170 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 24 := h.g2.c170
theorem i171 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 21 := h.g2.c171
theorem i172 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 22 := h.g2.c172
theorem i173 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 23 := h.g2.c173
theorem i174 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 24 := h.g2.c174
theorem i175 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 22 := h.g2.c175
theorem i176 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 23 := h.g2.c176
theorem i177 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 24 := h.g2.c177
theorem i178 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 23 := h.g2.c178
theorem i179 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 24 := h.g2.c179
theorem i180 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 24 := h.g2.c180
theorem i181 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 26 := h.g2.c181
theorem i182 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 27 := h.g2.c182
theorem i183 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 28 := h.g2.c183
theorem i184 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 29 := h.g2.c184
theorem i185 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 30 := h.g2.c185
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 27 := h.g2.c186
theorem i187 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 28 := h.g2.c187
theorem i188 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 29 := h.g2.c188
theorem i189 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 30 := h.g2.c189
theorem i190 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 28 := h.g2.c190
theorem i191 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 27 ∨ ¬ v 29 := h.g2.c191
theorem i192 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 27 ∨ ¬ v 30 := h.g2.c192
theorem i193 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 28 ∨ ¬ v 29 := h.g2.c193
theorem i194 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 30 := h.g2.c194
theorem i195 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c195
theorem i196 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c196
theorem i197 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 33 := h.g2.c197
theorem i198 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 34 := h.g2.c198
theorem i199 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 35 := h.g2.c199
theorem i200 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36 := h.g2.c200
theorem i201 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 33 := h.g2.c201
theorem i202 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 34 := h.g2.c202
theorem i203 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 35 := h.g2.c203
theorem i205 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c205
theorem i206 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 35 := h.g2.c206
theorem i207 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 36 := h.g2.c207
theorem i208 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c208
theorem i209 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36 := h.g2.c209
theorem i210 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 36 := h.g2.c210
theorem i211 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 38 := h.g2.c211
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 37 ∨ ¬ v 39 := h.g2.c212
theorem i213 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 40 := h.g2.c213
theorem i214 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 37 ∨ ¬ v 41 := h.g2.c214
theorem i215 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 42 := h.g2.c215
theorem i216 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c216
theorem i217 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40 := h.g2.c217
theorem i218 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 41 := h.g2.c218
theorem i219 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 42 := h.g2.c219
theorem i220 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 40 := h.g2.c220
theorem i221 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 39 ∨ ¬ v 41 := h.g2.c221
theorem i222 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 42 := h.g2.c222
theorem i223 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 40 ∨ ¬ v 41 := h.g2.c223
theorem i224 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c224
theorem i225 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42 := h.g2.c225
theorem i226 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 26 := h.g2.c226
theorem i227 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 27 := h.g2.c227
theorem i228 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 28 := h.g2.c228
theorem i229 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 29 := h.g2.c229
theorem i230 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 30 := h.g2.c230
theorem i231 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 27 := h.g2.c231
theorem i232 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 28 := h.g2.c232
theorem i233 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 29 := h.g2.c233
theorem i234 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 30 := h.g2.c234
theorem i235 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 28 := h.g2.c235
theorem i236 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 29 := h.g2.c236
theorem i237 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 30 := h.g2.c237
theorem i238 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 29 := h.g2.c238
theorem i239 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 30 := h.g2.c239
theorem i240 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c240
theorem i241 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c241
theorem i242 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 33 := h.g3.c242
theorem i243 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 31 ∨ ¬ v 34 := h.g3.c243
theorem i244 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 35 := h.g3.c244
theorem i245 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 36 := h.g3.c245
theorem i246 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 33 := h.g3.c246
theorem i247 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 32 ∨ ¬ v 34 := h.g3.c247
theorem i248 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 32 ∨ ¬ v 35 := h.g3.c248
theorem i249 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 36 := h.g3.c249
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 34 := h.g3.c250
theorem i251 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 35 := h.g3.c251
theorem i252 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 36 := h.g3.c252
theorem i253 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 34 ∨ ¬ v 35 := h.g3.c253
theorem i254 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 36 := h.g3.c254
theorem i255 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 36 := h.g3.c255
theorem i256 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 38 := h.g3.c256
theorem i257 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 39 := h.g3.c257
theorem i258 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 37 ∨ ¬ v 40 := h.g3.c258
theorem i259 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 41 := h.g3.c259
theorem i260 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 42 := h.g3.c260
theorem i261 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 39 := h.g3.c261
theorem i262 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 40 := h.g3.c262
theorem i263 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 41 := h.g3.c263
theorem i264 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 42 := h.g3.c264
theorem i265 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 40 := h.g3.c265
theorem i266 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 41 := h.g3.c266
theorem i267 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 42 := h.g3.c267
theorem i268 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 40 ∨ ¬ v 41 := h.g3.c268
theorem i269 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 42 := h.g3.c269
theorem i270 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 42 := h.g3.c270
theorem i271 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 32 := h.g3.c271
theorem i272 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 33 := h.g3.c272
theorem i273 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 34 := h.g3.c273
theorem i274 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 35 := h.g3.c274
theorem i275 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 36 := h.g3.c275
theorem i276 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 33 := h.g3.c276
theorem i277 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 34 := h.g3.c277
theorem i278 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 35 := h.g3.c278
theorem i279 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 36 := h.g3.c279
theorem i280 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 34 := h.g3.c280
theorem i281 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 35 := h.g3.c281
theorem i282 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 36 := h.g3.c282
theorem i283 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 35 := h.g3.c283
theorem i285 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 36 := h.g3.c285
theorem i286 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 38 := h.g3.c286
theorem i287 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 39 := h.g3.c287
theorem i288 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 37 ∨ ¬ v 40 := h.g3.c288
theorem i289 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 37 ∨ ¬ v 41 := h.g3.c289
theorem i290 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 42 := h.g3.c290
theorem i291 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 39 := h.g3.c291
theorem i292 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 40 := h.g3.c292
theorem i293 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 38 ∨ ¬ v 41 := h.g3.c293
theorem i294 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 42 := h.g3.c294
theorem i295 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 39 ∨ ¬ v 40 := h.g3.c295
theorem i296 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 39 ∨ ¬ v 41 := h.g3.c296
theorem i297 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 39 ∨ ¬ v 42 := h.g3.c297
theorem i298 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 40 ∨ ¬ v 41 := h.g3.c298
theorem i299 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 40 ∨ ¬ v 42 := h.g3.c299
theorem i300 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 41 ∨ ¬ v 42 := h.g3.c300
theorem i301 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 38 := h.g3.c301
theorem i302 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 39 := h.g3.c302
theorem i303 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 40 := h.g3.c303
theorem i304 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 41 := h.g3.c304
theorem i305 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 42 := h.g3.c305
theorem i306 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 39 := h.g3.c306
theorem i307 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 40 := h.g3.c307
theorem i308 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 41 := h.g3.c308
theorem i309 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 42 := h.g3.c309
theorem i310 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 40 := h.g3.c310
theorem i311 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 41 := h.g3.c311
theorem i312 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 42 := h.g3.c312
theorem i313 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 41 := h.g3.c313
theorem i314 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 42 := h.g3.c314
theorem i315 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 42 := h.g3.c315
theorem i322 (v : Nat → Prop) (h : Inputs v) : v 49 := h.g3.c322
theorem i323 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 := h.g3.c323
theorem i324 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 := h.g3.c324
theorem i325 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 := h.g3.c325
theorem i326 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 := h.g3.c326
theorem i327 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 := h.g3.c327
theorem i328 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 := h.g3.c328
theorem i329 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 := h.g4.c329
theorem i330 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 58 ∨ v 59 ∨ v 60 := h.g4.c330
theorem i332 (v : Nat → Prop) (h : Inputs v) : v 68 ∨ v 69 ∨ v 70 ∨ v 71 := h.g4.c332
theorem i334 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 61 := h.g4.c334
theorem i336 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 50 := h.g4.c336
theorem i337 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 66 := h.g4.c337
theorem i338 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 62 := h.g4.c338
theorem i339 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 67 := h.g4.c339
theorem i340 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 63 := h.g4.c340
theorem i341 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ v 61 := h.g4.c341
theorem i343 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 73 ∨ v 3 := h.g4.c343
theorem i344 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 74 ∨ v 13 := h.g4.c344
theorem i345 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 75 ∨ v 19 := h.g4.c345
theorem i346 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 76 ∨ v 25 := h.g4.c346
theorem i347 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 77 ∨ v 31 := h.g4.c347
theorem i348 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 78 ∨ v 37 := h.g4.c348
theorem i349 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 50 := h.g4.c349
theorem i357 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 62 := h.g4.c357
theorem i358 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 80 := h.g4.c358
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 81 ∨ v 3 := h.g4.c359
theorem i360 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 82 ∨ v 13 := h.g4.c360
theorem i361 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 83 ∨ v 19 := h.g4.c361
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 84 ∨ v 25 := h.g4.c362
theorem i363 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 85 ∨ v 31 := h.g4.c363
theorem i364 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 86 ∨ v 37 := h.g4.c364
theorem i365 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 63 := h.g4.c365
theorem i366 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 87 := h.g4.c366
theorem i367 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 88 ∨ v 3 := h.g4.c367
theorem i368 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 89 ∨ v 13 := h.g4.c368
theorem i369 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 90 ∨ v 19 := h.g4.c369
theorem i370 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 91 ∨ v 25 := h.g4.c370
theorem i371 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 92 ∨ v 31 := h.g4.c371
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 93 ∨ v 37 := h.g4.c372
theorem i373 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 61 := h.g4.c373
theorem i374 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 73 := h.g4.c374
theorem i381 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 50 := h.g4.c381
theorem i389 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 62 := h.g4.c389
theorem i390 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 81 := h.g4.c390
theorem i391 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 80 ∨ v 3 := h.g4.c391
theorem i392 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 107 ∨ v 4 := h.g4.c392
theorem i393 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 108 ∨ v 6 := h.g4.c393
theorem i394 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 109 ∨ v 8 := h.g4.c394
theorem i395 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 110 ∨ v 10 := h.g4.c395
theorem i396 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 111 ∨ v 12 := h.g4.c396
theorem i397 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 63 := h.g4.c397
theorem i398 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 88 := h.g4.c398
theorem i399 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 87 ∨ v 3 := h.g4.c399
theorem i400 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 113 ∨ v 4 := h.g4.c400
theorem i401 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 114 ∨ v 6 := h.g4.c401
theorem i402 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 115 ∨ v 8 := h.g4.c402
theorem i403 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 116 ∨ v 10 := h.g4.c403
theorem i405 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 94 ∨ v 100 ∨ v 106 ∨ v 112 := h.g4.c405
theorem i406 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 61 := h.g4.c406
theorem i407 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 74 := h.g4.c407
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ v 50 := h.g4.c414
theorem i422 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 62 := h.g4.c422
theorem i423 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 82 := h.g4.c423
theorem i424 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 80 ∨ v 13 := h.g4.c424
theorem i425 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 107 ∨ v 14 := h.g4.c425
theorem i426 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 108 ∨ v 15 := h.g4.c426
theorem i430 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ v 63 := h.g4.c430
theorem i431 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 89 := h.g4.c431
theorem i432 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 87 ∨ v 13 := h.g4.c432
theorem i433 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 113 ∨ v 14 := h.g4.c433
theorem i434 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 114 ∨ v 15 := h.g4.c434
theorem i435 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 115 ∨ v 16 := h.g4.c435
theorem i436 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 116 ∨ v 17 := h.g4.c436
theorem i437 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 117 ∨ v 18 := h.g4.c437
theorem i438 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 118 ∨ v 119 ∨ v 120 ∨ v 121 := h.g4.c438
theorem i439 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 61 := h.g4.c439
theorem i440 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 75 := h.g4.c440
theorem i447 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 50 := h.g4.c447
theorem i455 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ v 62 := h.g4.c455
theorem i456 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 83 := h.g4.c456
theorem i457 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 80 ∨ v 19 := h.g4.c457
theorem i460 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 109 ∨ v 22 := h.g4.c460
theorem i461 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 110 ∨ v 23 := h.g4.c461
theorem i462 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 111 ∨ v 24 := h.g4.c462
theorem i463 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 63 := h.g4.c463
theorem i464 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 90 := h.g4.c464
theorem i465 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 87 ∨ v 19 := h.g5.c465
theorem i466 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 113 ∨ v 20 := h.g5.c466
theorem i467 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 114 ∨ v 21 := h.g5.c467
theorem i468 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 115 ∨ v 22 := h.g5.c468
theorem i471 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 122 ∨ v 123 ∨ v 124 ∨ v 125 := h.g5.c471
theorem i472 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 61 := h.g5.c472
theorem i473 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 76 := h.g5.c473
theorem i480 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 50 := h.g5.c480
theorem i488 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ v 62 := h.g5.c488
theorem i489 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 84 := h.g5.c489
theorem i490 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 80 ∨ v 25 := h.g5.c490
theorem i492 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 108 ∨ v 27 := h.g5.c492
theorem i493 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 109 ∨ v 28 := h.g5.c493
theorem i494 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 110 ∨ v 29 := h.g5.c494
theorem i496 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ v 63 := h.g5.c496
theorem i497 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 91 := h.g5.c497
theorem i499 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 113 ∨ v 26 := h.g5.c499
theorem i501 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 115 ∨ v 28 := h.g5.c501
theorem i502 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 116 ∨ v 29 := h.g5.c502
theorem i504 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 126 ∨ v 127 ∨ v 128 ∨ v 129 := h.g5.c504
theorem i505 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ v 61 := h.g5.c505
theorem i506 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 77 := h.g5.c506
theorem i513 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ v 50 := h.g5.c513
theorem i521 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 62 := h.g5.c521
theorem i522 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 85 := h.g5.c522
theorem i525 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 108 ∨ v 33 := h.g5.c525
theorem i527 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 110 ∨ v 35 := h.g5.c527
theorem i529 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ v 63 := h.g5.c529
theorem i530 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 92 := h.g5.c530
theorem i534 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 115 ∨ v 34 := h.g5.c534
theorem i535 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 116 ∨ v 35 := h.g5.c535
theorem i537 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 130 ∨ v 131 ∨ v 132 ∨ v 133 := h.g5.c537
theorem i538 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ v 61 := h.g5.c538
theorem i539 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 78 := h.g5.c539
theorem i546 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 50 := h.g5.c546
theorem i554 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 62 := h.g5.c554
theorem i555 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 86 := h.g5.c555
theorem i556 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 80 ∨ v 37 := h.g5.c556
theorem i557 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 107 ∨ v 38 := h.g5.c557
theorem i558 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 108 ∨ v 39 := h.g5.c558
theorem i559 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 109 ∨ v 40 := h.g5.c559
theorem i562 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 63 := h.g5.c562
theorem i563 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 93 := h.g5.c563
theorem i564 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 87 ∨ v 37 := h.g5.c564
theorem i565 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 113 ∨ v 38 := h.g5.c565
theorem i566 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 114 ∨ v 39 := h.g5.c566
theorem i567 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 115 ∨ v 40 := h.g5.c567
theorem i568 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 116 ∨ v 41 := h.g5.c568
theorem i570 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 134 ∨ v 135 ∨ v 136 ∨ v 137 := h.g5.c570
theorem i571 (v : Nat → Prop) (h : Inputs v) : v 138 ∨ v 139 ∨ v 140 ∨ v 141 := h.g5.c571
theorem i573 (v : Nat → Prop) (h : Inputs v) : v 142 ∨ v 143 ∨ v 144 ∨ v 145 := h.g5.c573
theorem i575 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 73 := h.g5.c575
theorem i577 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 51 := h.g5.c577
theorem i578 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 66 := h.g5.c578
theorem i579 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 81 := h.g5.c579
theorem i580 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 67 := h.g5.c580
theorem i581 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 88 := h.g5.c581
theorem i582 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 73 := h.g5.c582
theorem i584 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 61 ∨ v 2 := h.g5.c584
theorem i585 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 74 ∨ v 14 := h.g5.c585
theorem i586 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 75 ∨ v 20 := h.g5.c586
theorem i587 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 76 ∨ v 26 := h.g5.c587
theorem i588 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 77 ∨ v 32 := h.g5.c588
theorem i589 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 78 ∨ v 38 := h.g5.c589
theorem i590 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ v 51 := h.g5.c590
theorem i598 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 81 := h.g5.c598
theorem i599 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 107 := h.g5.c599
theorem i600 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 62 ∨ v 2 := h.g5.c600
theorem i601 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 82 ∨ v 14 := h.g5.c601
theorem i602 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 83 ∨ v 20 := h.g5.c602
theorem i603 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 84 ∨ v 26 := h.g5.c603
theorem i604 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 85 ∨ v 32 := h.g5.c604
theorem i605 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 86 ∨ v 38 := h.g5.c605
theorem i606 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 88 := h.g5.c606
theorem i607 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 113 := h.g5.c607
theorem i608 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 63 ∨ v 2 := h.g5.c608
theorem i609 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 89 ∨ v 14 := h.g5.c609
theorem i610 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 90 ∨ v 20 := h.g5.c610
theorem i611 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 91 ∨ v 26 := h.g5.c611
theorem i612 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 92 ∨ v 32 := h.g5.c612
theorem i613 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 93 ∨ v 38 := h.g6.c613
theorem i614 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 73 := h.g6.c614
theorem i615 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 61 := h.g6.c615
theorem i622 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ v 51 := h.g6.c622
theorem i630 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 81 := h.g6.c630
theorem i631 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 62 := h.g6.c631
theorem i632 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 80 ∨ v 1 := h.g6.c632
theorem i633 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 107 ∨ v 2 := h.g6.c633
theorem i634 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 108 ∨ v 5 := h.g6.c634
theorem i635 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 109 ∨ v 7 := h.g6.c635
theorem i638 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 88 := h.g6.c638
theorem i639 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 63 := h.g6.c639
theorem i640 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 87 ∨ v 1 := h.g6.c640
theorem i641 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 113 ∨ v 2 := h.g6.c641
theorem i642 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 114 ∨ v 5 := h.g6.c642
theorem i643 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 115 ∨ v 7 := h.g6.c643
theorem i644 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 116 ∨ v 9 := h.g6.c644
theorem i646 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149 := h.g6.c646
theorem i647 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 73 := h.g6.c647
theorem i648 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 74 := h.g6.c648
theorem i655 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 51 := h.g6.c655
theorem i663 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 81 := h.g6.c663
theorem i664 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 82 := h.g6.c664
theorem i665 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 80 ∨ v 13 := h.g6.c665
theorem i666 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 107 ∨ v 14 := h.g6.c666
theorem i667 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 108 ∨ v 15 := h.g6.c667
theorem i668 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 109 ∨ v 16 := h.g6.c668
theorem i669 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 110 ∨ v 17 := h.g6.c669
theorem i670 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 111 ∨ v 18 := h.g6.c670
theorem i671 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 88 := h.g6.c671
theorem i672 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 89 := h.g6.c672
theorem i673 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 87 ∨ v 13 := h.g6.c673
theorem i674 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 113 ∨ v 14 := h.g6.c674
theorem i675 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 114 ∨ v 15 := h.g6.c675
theorem i676 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 115 ∨ v 16 := h.g6.c676
theorem i677 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 116 ∨ v 17 := h.g6.c677
theorem i678 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 117 ∨ v 18 := h.g6.c678
theorem i679 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 := h.g6.c679
theorem i680 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 73 := h.g6.c680
theorem i681 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 75 := h.g6.c681
theorem i688 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 51 := h.g6.c688
theorem i696 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 81 := h.g6.c696
theorem i697 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 83 := h.g6.c697
theorem i698 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 80 ∨ v 19 := h.g6.c698
theorem i699 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 107 ∨ v 20 := h.g6.c699
theorem i700 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 108 ∨ v 21 := h.g6.c700
theorem i701 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 109 ∨ v 22 := h.g6.c701
theorem i702 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 110 ∨ v 23 := h.g6.c702
theorem i704 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 88 := h.g6.c704
theorem i705 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 90 := h.g6.c705
theorem i706 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 87 ∨ v 19 := h.g6.c706
theorem i707 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 113 ∨ v 20 := h.g6.c707
theorem i709 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 115 ∨ v 22 := h.g6.c709
theorem i710 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 116 ∨ v 23 := h.g6.c710
theorem i712 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157 := h.g6.c712
theorem i713 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 73 := h.g6.c713
theorem i714 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 76 := h.g6.c714
theorem i721 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 51 := h.g6.c721
theorem i729 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 81 := h.g6.c729
theorem i730 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 84 := h.g6.c730
theorem i731 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 80 ∨ v 25 := h.g6.c731
theorem i734 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 109 ∨ v 28 := h.g6.c734
theorem i735 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 110 ∨ v 29 := h.g6.c735
theorem i737 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 88 := h.g6.c737
theorem i738 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 91 := h.g6.c738
theorem i739 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 87 ∨ v 25 := h.g6.c739
theorem i742 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 115 ∨ v 28 := h.g6.c742
theorem i743 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 116 ∨ v 29 := h.g6.c743
theorem i744 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 117 ∨ v 30 := h.g6.c744
theorem i745 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 158 ∨ v 159 ∨ v 160 ∨ v 161 := h.g6.c745
theorem i746 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 73 := h.g6.c746
theorem i747 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 77 := h.g6.c747
theorem i754 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 51 := h.g6.c754
theorem i762 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ v 81 := h.g6.c762
theorem i763 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 85 := h.g6.c763
theorem i764 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 80 ∨ v 31 := h.g6.c764
theorem i766 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 108 ∨ v 33 := h.g6.c766
theorem i769 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 111 ∨ v 36 := h.g6.c769
theorem i770 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 88 := h.g6.c770
theorem i771 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 92 := h.g6.c771
theorem i772 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 87 ∨ v 31 := h.g7.c772
theorem i774 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 114 ∨ v 33 := h.g7.c774
theorem i775 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 115 ∨ v 34 := h.g7.c775
theorem i776 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 116 ∨ v 35 := h.g7.c776
theorem i778 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 162 ∨ v 163 ∨ v 164 ∨ v 165 := h.g7.c778
theorem i779 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 73 := h.g7.c779
theorem i780 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ ¬ v 78 := h.g7.c780
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 51 := h.g7.c787
theorem i795 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 81 := h.g7.c795
theorem i796 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 86 := h.g7.c796
theorem i797 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 80 ∨ v 37 := h.g7.c797
theorem i798 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 107 ∨ v 38 := h.g7.c798
theorem i799 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 108 ∨ v 39 := h.g7.c799
theorem i800 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 109 ∨ v 40 := h.g7.c800
theorem i801 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 110 ∨ v 41 := h.g7.c801
theorem i802 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 111 ∨ v 42 := h.g7.c802
theorem i803 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 88 := h.g7.c803
theorem i804 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 93 := h.g7.c804
theorem i805 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 87 ∨ v 37 := h.g7.c805
theorem i806 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 113 ∨ v 38 := h.g7.c806
theorem i807 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 114 ∨ v 39 := h.g7.c807
theorem i808 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 115 ∨ v 40 := h.g7.c808
theorem i809 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 116 ∨ v 41 := h.g7.c809
theorem i811 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169 := h.g7.c811
theorem i812 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 171 ∨ v 172 ∨ v 173 := h.g7.c812
theorem i814 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ v 175 ∨ v 176 ∨ v 177 := h.g7.c814
theorem i816 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 74 := h.g7.c816
theorem i818 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 52 := h.g7.c818
theorem i819 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 66 := h.g7.c819
theorem i820 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 82 := h.g7.c820
theorem i821 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 67 := h.g7.c821
theorem i822 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 89 := h.g7.c822
theorem i823 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 74 := h.g7.c823
theorem i825 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 61 ∨ v 5 := h.g7.c825
theorem i826 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 73 ∨ v 6 := h.g7.c826
theorem i827 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 75 ∨ v 21 := h.g7.c827
theorem i828 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 76 ∨ v 27 := h.g7.c828
theorem i829 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 77 ∨ v 33 := h.g7.c829
theorem i830 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 78 ∨ v 39 := h.g7.c830
theorem i831 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 52 := h.g7.c831
theorem i839 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 82 := h.g7.c839
theorem i840 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 108 := h.g7.c840
theorem i841 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 62 ∨ v 5 := h.g7.c841
theorem i842 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 81 ∨ v 6 := h.g7.c842
theorem i843 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 83 ∨ v 21 := h.g7.c843
theorem i844 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 84 ∨ v 27 := h.g7.c844
theorem i845 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 85 ∨ v 33 := h.g7.c845
theorem i846 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 86 ∨ v 39 := h.g7.c846
theorem i847 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 89 := h.g7.c847
theorem i848 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 114 := h.g7.c848
theorem i849 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 63 ∨ v 5 := h.g7.c849
theorem i850 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 88 ∨ v 6 := h.g7.c850
theorem i851 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 90 ∨ v 21 := h.g7.c851
theorem i852 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 91 ∨ v 27 := h.g7.c852
theorem i853 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 92 ∨ v 33 := h.g7.c853
theorem i854 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 93 ∨ v 39 := h.g7.c854
theorem i855 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 74 := h.g7.c855
theorem i856 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 61 := h.g7.c856
theorem i863 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 52 := h.g7.c863
theorem i871 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 82 := h.g7.c871
theorem i872 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 62 := h.g7.c872
theorem i873 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 80 ∨ v 1 := h.g7.c873
theorem i874 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 107 ∨ v 2 := h.g7.c874
theorem i875 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 108 ∨ v 5 := h.g7.c875
theorem i876 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 109 ∨ v 7 := h.g7.c876
theorem i877 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 110 ∨ v 9 := h.g7.c877
theorem i878 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 111 ∨ v 11 := h.g7.c878
theorem i879 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 89 := h.g7.c879
theorem i880 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 63 := h.g7.c880
theorem i881 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 87 ∨ v 1 := h.g7.c881
theorem i882 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 113 ∨ v 2 := h.g7.c882
theorem i883 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 114 ∨ v 5 := h.g7.c883
theorem i884 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 115 ∨ v 7 := h.g7.c884
theorem i885 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 116 ∨ v 9 := h.g7.c885
theorem i886 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 117 ∨ v 11 := h.g7.c886
theorem i887 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 178 ∨ v 179 ∨ v 180 ∨ v 181 := h.g7.c887
theorem i888 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 74 := h.g7.c888
theorem i889 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 73 := h.g7.c889
theorem i896 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 52 := h.g7.c896
theorem i904 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 82 := h.g7.c904
theorem i905 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 81 := h.g8.c905
theorem i906 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 80 ∨ v 3 := h.g8.c906
theorem i907 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 107 ∨ v 4 := h.g8.c907
theorem i908 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 108 ∨ v 6 := h.g8.c908
theorem i909 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 109 ∨ v 8 := h.g8.c909
theorem i910 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 110 ∨ v 10 := h.g8.c910
theorem i912 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 89 := h.g8.c912
theorem i913 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 88 := h.g8.c913
theorem i914 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 87 ∨ v 3 := h.g8.c914
theorem i915 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 113 ∨ v 4 := h.g8.c915
theorem i916 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 114 ∨ v 6 := h.g8.c916
theorem i917 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 115 ∨ v 8 := h.g8.c917
theorem i918 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 116 ∨ v 10 := h.g8.c918
theorem i919 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 117 ∨ v 12 := h.g8.c919
theorem i920 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 182 ∨ v 183 ∨ v 184 ∨ v 185 := h.g8.c920
theorem i921 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 74 := h.g8.c921
theorem i922 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 75 := h.g8.c922
theorem i929 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 52 := h.g8.c929
theorem i937 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 82 := h.g8.c937
theorem i938 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 83 := h.g8.c938
theorem i939 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 80 ∨ v 19 := h.g8.c939
theorem i940 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 107 ∨ v 20 := h.g8.c940
theorem i941 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 108 ∨ v 21 := h.g8.c941
theorem i942 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 109 ∨ v 22 := h.g8.c942
theorem i943 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 110 ∨ v 23 := h.g8.c943
theorem i944 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 111 ∨ v 24 := h.g8.c944
theorem i945 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 89 := h.g8.c945
theorem i946 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 90 := h.g8.c946
theorem i947 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 87 ∨ v 19 := h.g8.c947
theorem i948 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 113 ∨ v 20 := h.g8.c948
theorem i950 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 115 ∨ v 22 := h.g8.c950
theorem i951 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 116 ∨ v 23 := h.g8.c951
theorem i952 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 117 ∨ v 24 := h.g8.c952
theorem i953 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189 := h.g8.c953
theorem i954 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 74 := h.g8.c954
theorem i955 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 76 := h.g8.c955
theorem i962 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 52 := h.g8.c962
theorem i970 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 82 := h.g8.c970
theorem i971 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 84 := h.g8.c971
theorem i972 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 80 ∨ v 25 := h.g8.c972
theorem i974 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 108 ∨ v 27 := h.g8.c974
theorem i975 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 109 ∨ v 28 := h.g8.c975
theorem i976 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 110 ∨ v 29 := h.g8.c976
theorem i977 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 111 ∨ v 30 := h.g8.c977
theorem i978 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 89 := h.g8.c978
theorem i979 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 91 := h.g8.c979
theorem i980 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 87 ∨ v 25 := h.g8.c980
theorem i981 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 113 ∨ v 26 := h.g8.c981
theorem i983 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 115 ∨ v 28 := h.g8.c983
theorem i984 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 116 ∨ v 29 := h.g8.c984
theorem i986 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 := h.g8.c986
theorem i987 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 74 := h.g8.c987
theorem i988 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 77 := h.g8.c988
theorem i995 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 52 := h.g8.c995
theorem i1003 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 82 := h.g8.c1003
theorem i1004 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 85 := h.g8.c1004
theorem i1006 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 107 ∨ v 32 := h.g8.c1006
theorem i1007 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 108 ∨ v 33 := h.g8.c1007
theorem i1009 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 110 ∨ v 35 := h.g8.c1009
theorem i1010 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 111 ∨ v 36 := h.g8.c1010
theorem i1011 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 89 := h.g8.c1011
theorem i1012 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 92 := h.g8.c1012
theorem i1014 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 113 ∨ v 32 := h.g8.c1014
theorem i1016 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 115 ∨ v 34 := h.g8.c1016
theorem i1017 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 116 ∨ v 35 := h.g8.c1017
theorem i1018 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 117 ∨ v 36 := h.g8.c1018
theorem i1019 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 := h.g8.c1019
theorem i1020 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 74 := h.g8.c1020
theorem i1021 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 78 := h.g8.c1021
theorem i1028 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 52 := h.g8.c1028
theorem i1036 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 82 := h.g8.c1036
theorem i1037 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 86 := h.g8.c1037
theorem i1038 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 80 ∨ v 37 := h.g8.c1038
theorem i1039 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 107 ∨ v 38 := h.g8.c1039
theorem i1040 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 108 ∨ v 39 := h.g8.c1040
theorem i1041 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 109 ∨ v 40 := h.g8.c1041
theorem i1042 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 110 ∨ v 41 := h.g8.c1042
theorem i1043 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 111 ∨ v 42 := h.g8.c1043
theorem i1044 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 89 := h.g8.c1044
theorem i1045 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 93 := h.g8.c1045
theorem i1046 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 87 ∨ v 37 := h.g9.c1046
theorem i1047 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 113 ∨ v 38 := h.g9.c1047
theorem i1048 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 114 ∨ v 39 := h.g9.c1048
theorem i1049 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 115 ∨ v 40 := h.g9.c1049
theorem i1050 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 116 ∨ v 41 := h.g9.c1050
theorem i1052 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 198 ∨ v 199 ∨ v 200 ∨ v 201 := h.g9.c1052
theorem i1053 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ v 203 ∨ v 204 ∨ v 205 := h.g9.c1053
theorem i1055 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ v 207 ∨ v 208 ∨ v 209 := h.g9.c1055
theorem i1057 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 75 := h.g9.c1057
theorem i1059 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 53 := h.g9.c1059
theorem i1060 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 66 := h.g9.c1060
theorem i1061 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 83 := h.g9.c1061
theorem i1062 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 67 := h.g9.c1062
theorem i1063 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 90 := h.g9.c1063
theorem i1064 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 75 := h.g9.c1064
theorem i1066 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 61 ∨ v 7 := h.g9.c1066
theorem i1067 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 73 ∨ v 8 := h.g9.c1067
theorem i1068 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 74 ∨ v 16 := h.g9.c1068
theorem i1069 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 76 ∨ v 28 := h.g9.c1069
theorem i1070 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 77 ∨ v 34 := h.g9.c1070
theorem i1071 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 78 ∨ v 40 := h.g9.c1071
theorem i1072 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 53 := h.g9.c1072
theorem i1080 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 83 := h.g9.c1080
theorem i1081 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 109 := h.g9.c1081
theorem i1082 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 62 ∨ v 7 := h.g9.c1082
theorem i1083 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 81 ∨ v 8 := h.g9.c1083
theorem i1084 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 82 ∨ v 16 := h.g9.c1084
theorem i1085 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 84 ∨ v 28 := h.g9.c1085
theorem i1086 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 85 ∨ v 34 := h.g9.c1086
theorem i1087 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 86 ∨ v 40 := h.g9.c1087
theorem i1088 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 90 := h.g9.c1088
theorem i1089 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 115 := h.g9.c1089
theorem i1090 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 63 ∨ v 7 := h.g9.c1090
theorem i1091 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 88 ∨ v 8 := h.g9.c1091
theorem i1092 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 89 ∨ v 16 := h.g9.c1092
theorem i1093 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 91 ∨ v 28 := h.g9.c1093
theorem i1094 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 92 ∨ v 34 := h.g9.c1094
theorem i1095 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 93 ∨ v 40 := h.g9.c1095
theorem i1096 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 75 := h.g9.c1096
theorem i1097 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 61 := h.g9.c1097
theorem i1104 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 53 := h.g9.c1104
theorem i1112 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 83 := h.g9.c1112
theorem i1113 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 62 := h.g9.c1113
theorem i1114 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 80 ∨ v 1 := h.g9.c1114
theorem i1115 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 107 ∨ v 2 := h.g9.c1115
theorem i1116 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 108 ∨ v 5 := h.g9.c1116
theorem i1117 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 109 ∨ v 7 := h.g9.c1117
theorem i1118 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 110 ∨ v 9 := h.g9.c1118
theorem i1119 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 111 ∨ v 11 := h.g9.c1119
theorem i1120 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 90 := h.g9.c1120
theorem i1121 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 63 := h.g9.c1121
theorem i1122 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 87 ∨ v 1 := h.g9.c1122
theorem i1123 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 113 ∨ v 2 := h.g9.c1123
theorem i1124 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 114 ∨ v 5 := h.g9.c1124
theorem i1125 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 115 ∨ v 7 := h.g9.c1125
theorem i1127 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 117 ∨ v 11 := h.g9.c1127
theorem i1128 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213 := h.g9.c1128
theorem i1129 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 75 := h.g9.c1129
theorem i1130 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ ¬ v 73 := h.g9.c1130
theorem i1137 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 53 := h.g9.c1137
theorem i1145 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 83 := h.g9.c1145
theorem i1146 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 81 := h.g9.c1146
theorem i1147 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 80 ∨ v 3 := h.g9.c1147
theorem i1148 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 107 ∨ v 4 := h.g9.c1148
theorem i1149 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 108 ∨ v 6 := h.g9.c1149
theorem i1150 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 109 ∨ v 8 := h.g9.c1150
theorem i1151 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 110 ∨ v 10 := h.g9.c1151
theorem i1153 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 90 := h.g9.c1153
theorem i1154 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 88 := h.g9.c1154
theorem i1155 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 87 ∨ v 3 := h.g9.c1155
theorem i1156 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 113 ∨ v 4 := h.g9.c1156
theorem i1157 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 114 ∨ v 6 := h.g9.c1157
theorem i1158 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 115 ∨ v 8 := h.g9.c1158
theorem i1159 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 116 ∨ v 10 := h.g9.c1159
theorem i1161 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 214 ∨ v 215 ∨ v 216 ∨ v 217 := h.g9.c1161
theorem i1162 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 75 := h.g9.c1162
theorem i1163 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 74 := h.g9.c1163
theorem i1170 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 53 := h.g9.c1170
theorem i1178 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 83 := h.g9.c1178
theorem i1179 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 82 := h.g9.c1179
theorem i1180 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 80 ∨ v 13 := h.g10.c1180
theorem i1181 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 107 ∨ v 14 := h.g10.c1181
theorem i1182 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 108 ∨ v 15 := h.g10.c1182
theorem i1183 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 109 ∨ v 16 := h.g10.c1183
theorem i1184 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 110 ∨ v 17 := h.g10.c1184
theorem i1185 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 111 ∨ v 18 := h.g10.c1185
theorem i1186 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 90 := h.g10.c1186
theorem i1187 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 89 := h.g10.c1187
theorem i1188 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 87 ∨ v 13 := h.g10.c1188
theorem i1189 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 113 ∨ v 14 := h.g10.c1189
theorem i1190 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 114 ∨ v 15 := h.g10.c1190
theorem i1191 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 115 ∨ v 16 := h.g10.c1191
theorem i1192 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 116 ∨ v 17 := h.g10.c1192
theorem i1193 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 117 ∨ v 18 := h.g10.c1193
theorem i1194 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221 := h.g10.c1194
theorem i1195 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 75 := h.g10.c1195
theorem i1196 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 76 := h.g10.c1196
theorem i1203 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 53 := h.g10.c1203
theorem i1211 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 83 := h.g10.c1211
theorem i1212 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 84 := h.g10.c1212
theorem i1213 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 80 ∨ v 25 := h.g10.c1213
theorem i1215 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 108 ∨ v 27 := h.g10.c1215
theorem i1216 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 109 ∨ v 28 := h.g10.c1216
theorem i1217 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 110 ∨ v 29 := h.g10.c1217
theorem i1219 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 90 := h.g10.c1219
theorem i1220 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 91 := h.g10.c1220
theorem i1221 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 87 ∨ v 25 := h.g10.c1221
theorem i1222 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 113 ∨ v 26 := h.g10.c1222
theorem i1223 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 114 ∨ v 27 := h.g10.c1223
theorem i1224 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 115 ∨ v 28 := h.g10.c1224
theorem i1225 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 116 ∨ v 29 := h.g10.c1225
theorem i1226 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 117 ∨ v 30 := h.g10.c1226
theorem i1227 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 222 ∨ v 223 ∨ v 224 ∨ v 225 := h.g10.c1227
theorem i1228 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 75 := h.g10.c1228
theorem i1229 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 77 := h.g10.c1229
theorem i1236 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 53 := h.g10.c1236
theorem i1244 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 83 := h.g10.c1244
theorem i1245 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 85 := h.g10.c1245
theorem i1247 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 107 ∨ v 32 := h.g10.c1247
theorem i1248 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 108 ∨ v 33 := h.g10.c1248
theorem i1249 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 109 ∨ v 34 := h.g10.c1249
theorem i1250 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 110 ∨ v 35 := h.g10.c1250
theorem i1251 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 111 ∨ v 36 := h.g10.c1251
theorem i1252 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 90 := h.g10.c1252
theorem i1253 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 92 := h.g10.c1253
theorem i1254 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 87 ∨ v 31 := h.g10.c1254
theorem i1255 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 113 ∨ v 32 := h.g10.c1255
theorem i1258 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 116 ∨ v 35 := h.g10.c1258
theorem i1259 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 117 ∨ v 36 := h.g10.c1259
theorem i1260 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229 := h.g10.c1260
theorem i1261 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 75 := h.g10.c1261
theorem i1262 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 78 := h.g10.c1262
theorem i1269 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 53 := h.g10.c1269
theorem i1277 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 83 := h.g10.c1277
theorem i1278 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 86 := h.g10.c1278
theorem i1279 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 80 ∨ v 37 := h.g10.c1279
theorem i1280 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 107 ∨ v 38 := h.g10.c1280
theorem i1281 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 108 ∨ v 39 := h.g10.c1281
theorem i1282 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 109 ∨ v 40 := h.g10.c1282
theorem i1283 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 110 ∨ v 41 := h.g10.c1283
theorem i1284 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 111 ∨ v 42 := h.g10.c1284
theorem i1285 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 90 := h.g10.c1285
theorem i1286 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 93 := h.g10.c1286
theorem i1287 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 87 ∨ v 37 := h.g10.c1287
theorem i1288 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 113 ∨ v 38 := h.g10.c1288
theorem i1289 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 114 ∨ v 39 := h.g10.c1289
theorem i1290 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 115 ∨ v 40 := h.g10.c1290
theorem i1291 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 116 ∨ v 41 := h.g10.c1291
theorem i1292 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 117 ∨ v 42 := h.g10.c1292
theorem i1293 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 := h.g10.c1293
theorem i1294 (v : Nat → Prop) (h : Inputs v) : v 234 ∨ v 235 ∨ v 236 ∨ v 237 := h.g10.c1294
theorem i1296 (v : Nat → Prop) (h : Inputs v) : v 238 ∨ v 239 ∨ v 240 ∨ v 241 := h.g10.c1296
theorem i1298 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 76 := h.g10.c1298
theorem i1300 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 54 := h.g10.c1300
theorem i1301 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 66 := h.g10.c1301
theorem i1302 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 84 := h.g10.c1302
theorem i1303 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 67 := h.g10.c1303
theorem i1304 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 91 := h.g10.c1304
theorem i1305 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 76 := h.g10.c1305
theorem i1307 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 61 ∨ v 9 := h.g10.c1307
theorem i1308 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 73 ∨ v 10 := h.g11.c1308
theorem i1309 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 74 ∨ v 17 := h.g11.c1309
theorem i1310 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 75 ∨ v 23 := h.g11.c1310
theorem i1311 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 77 ∨ v 35 := h.g11.c1311
theorem i1312 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 78 ∨ v 41 := h.g11.c1312
theorem i1313 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 54 := h.g11.c1313
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 84 := h.g11.c1321
theorem i1322 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 110 := h.g11.c1322
theorem i1323 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 62 ∨ v 9 := h.g11.c1323
theorem i1324 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 81 ∨ v 10 := h.g11.c1324
theorem i1325 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 82 ∨ v 17 := h.g11.c1325
theorem i1326 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 83 ∨ v 23 := h.g11.c1326
theorem i1327 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 85 ∨ v 35 := h.g11.c1327
theorem i1328 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 86 ∨ v 41 := h.g11.c1328
theorem i1329 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 91 := h.g11.c1329
theorem i1330 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 116 := h.g11.c1330
theorem i1331 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 63 ∨ v 9 := h.g11.c1331
theorem i1332 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 88 ∨ v 10 := h.g11.c1332
theorem i1333 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 89 ∨ v 17 := h.g11.c1333
theorem i1334 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 90 ∨ v 23 := h.g11.c1334
theorem i1335 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 92 ∨ v 35 := h.g11.c1335
theorem i1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 93 ∨ v 41 := h.g11.c1336
theorem i1337 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 76 := h.g11.c1337
theorem i1338 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 61 := h.g11.c1338
theorem i1345 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 54 := h.g11.c1345
theorem i1353 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 84 := h.g11.c1353
theorem i1354 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 62 := h.g11.c1354
theorem i1355 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 80 ∨ v 1 := h.g11.c1355
theorem i1356 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 107 ∨ v 2 := h.g11.c1356
theorem i1357 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 108 ∨ v 5 := h.g11.c1357
theorem i1359 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 110 ∨ v 9 := h.g11.c1359
theorem i1361 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 91 := h.g11.c1361
theorem i1362 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 63 := h.g11.c1362
theorem i1363 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 87 ∨ v 1 := h.g11.c1363
theorem i1364 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 113 ∨ v 2 := h.g11.c1364
theorem i1365 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 114 ∨ v 5 := h.g11.c1365
theorem i1366 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 115 ∨ v 7 := h.g11.c1366
theorem i1367 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 116 ∨ v 9 := h.g11.c1367
theorem i1368 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 117 ∨ v 11 := h.g11.c1368
theorem i1369 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 242 ∨ v 243 ∨ v 244 ∨ v 245 := h.g11.c1369
theorem i1370 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 76 := h.g11.c1370
theorem i1371 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ ¬ v 73 := h.g11.c1371
theorem i1378 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 54 := h.g11.c1378
theorem i1386 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 84 := h.g11.c1386
theorem i1387 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 81 := h.g11.c1387
theorem i1388 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 80 ∨ v 3 := h.g11.c1388
theorem i1389 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 107 ∨ v 4 := h.g11.c1389
theorem i1390 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 108 ∨ v 6 := h.g11.c1390
theorem i1391 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 109 ∨ v 8 := h.g11.c1391
theorem i1392 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 110 ∨ v 10 := h.g11.c1392
theorem i1393 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 111 ∨ v 12 := h.g11.c1393
theorem i1394 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 91 := h.g11.c1394
theorem i1395 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 88 := h.g11.c1395
theorem i1396 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 87 ∨ v 3 := h.g11.c1396
theorem i1397 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 113 ∨ v 4 := h.g11.c1397
theorem i1398 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 114 ∨ v 6 := h.g11.c1398
theorem i1399 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 115 ∨ v 8 := h.g11.c1399
theorem i1400 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 116 ∨ v 10 := h.g11.c1400
theorem i1402 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249 := h.g11.c1402
theorem i1403 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 76 := h.g11.c1403
theorem i1404 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 74 := h.g11.c1404
theorem i1411 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 54 := h.g11.c1411
theorem i1419 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 84 := h.g11.c1419
theorem i1420 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 82 := h.g11.c1420
theorem i1421 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 80 ∨ v 13 := h.g11.c1421
theorem i1423 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 108 ∨ v 15 := h.g11.c1423
theorem i1424 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 109 ∨ v 16 := h.g11.c1424
theorem i1425 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 110 ∨ v 17 := h.g11.c1425
theorem i1426 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 111 ∨ v 18 := h.g11.c1426
theorem i1427 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 91 := h.g11.c1427
theorem i1428 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 89 := h.g11.c1428
theorem i1431 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 114 ∨ v 15 := h.g11.c1431
theorem i1432 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 115 ∨ v 16 := h.g11.c1432
theorem i1433 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 116 ∨ v 17 := h.g11.c1433
theorem i1435 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253 := h.g11.c1435
theorem i1436 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 76 := h.g11.c1436
theorem i1437 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ ¬ v 75 := h.g11.c1437
theorem i1444 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 54 := h.g11.c1444
theorem i1452 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 84 := h.g11.c1452
theorem i1453 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 83 := h.g11.c1453
theorem i1454 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 80 ∨ v 19 := h.g12.c1454
theorem i1455 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 107 ∨ v 20 := h.g12.c1455
theorem i1457 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 109 ∨ v 22 := h.g12.c1457
theorem i1458 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 110 ∨ v 23 := h.g12.c1458
theorem i1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 111 ∨ v 24 := h.g12.c1459
theorem i1460 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 91 := h.g12.c1460
theorem i1461 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 90 := h.g12.c1461
theorem i1462 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 87 ∨ v 19 := h.g12.c1462
theorem i1463 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 113 ∨ v 20 := h.g12.c1463
theorem i1464 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 114 ∨ v 21 := h.g12.c1464
theorem i1465 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 115 ∨ v 22 := h.g12.c1465
theorem i1466 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 116 ∨ v 23 := h.g12.c1466
theorem i1467 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 117 ∨ v 24 := h.g12.c1467
theorem i1468 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257 := h.g12.c1468
theorem i1469 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 76 := h.g12.c1469
theorem i1470 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 77 := h.g12.c1470
theorem i1477 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 54 := h.g12.c1477
theorem i1485 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 84 := h.g12.c1485
theorem i1486 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 85 := h.g12.c1486
theorem i1487 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 80 ∨ v 31 := h.g12.c1487
theorem i1489 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 108 ∨ v 33 := h.g12.c1489
theorem i1491 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 110 ∨ v 35 := h.g12.c1491
theorem i1492 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 111 ∨ v 36 := h.g12.c1492
theorem i1493 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 91 := h.g12.c1493
theorem i1494 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 92 := h.g12.c1494
theorem i1499 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 116 ∨ v 35 := h.g12.c1499
theorem i1500 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 117 ∨ v 36 := h.g12.c1500
theorem i1501 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 258 ∨ v 259 ∨ v 260 ∨ v 261 := h.g12.c1501
theorem i1502 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 76 := h.g12.c1502
theorem i1503 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 78 := h.g12.c1503
theorem i1510 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 54 := h.g12.c1510
theorem i1518 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 84 := h.g12.c1518
theorem i1519 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 86 := h.g12.c1519
theorem i1520 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 80 ∨ v 37 := h.g12.c1520
theorem i1521 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 107 ∨ v 38 := h.g12.c1521
theorem i1522 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 108 ∨ v 39 := h.g12.c1522
theorem i1523 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 109 ∨ v 40 := h.g12.c1523
theorem i1524 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 110 ∨ v 41 := h.g12.c1524
theorem i1525 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 111 ∨ v 42 := h.g12.c1525
theorem i1526 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 91 := h.g12.c1526
theorem i1527 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 93 := h.g12.c1527
theorem i1528 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 87 ∨ v 37 := h.g12.c1528
theorem i1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 113 ∨ v 38 := h.g12.c1529
theorem i1530 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 114 ∨ v 39 := h.g12.c1530
theorem i1531 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 115 ∨ v 40 := h.g12.c1531
theorem i1532 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 116 ∨ v 41 := h.g12.c1532
theorem i1533 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 117 ∨ v 42 := h.g12.c1533
theorem i1534 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 262 ∨ v 263 ∨ v 264 ∨ v 265 := h.g12.c1534
theorem i1535 (v : Nat → Prop) (h : Inputs v) : v 266 ∨ v 267 ∨ v 268 ∨ v 269 := h.g12.c1535
theorem i1537 (v : Nat → Prop) (h : Inputs v) : v 270 ∨ v 271 ∨ v 272 ∨ v 273 := h.g12.c1537
theorem i1539 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 77 := h.g12.c1539
theorem i1541 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 55 := h.g12.c1541
theorem i1542 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 66 := h.g12.c1542
theorem i1543 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 85 := h.g12.c1543
theorem i1544 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 67 := h.g12.c1544
theorem i1545 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 92 := h.g12.c1545
theorem i1546 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 77 := h.g12.c1546
theorem i1548 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 61 ∨ v 11 := h.g12.c1548
theorem i1549 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 73 ∨ v 12 := h.g12.c1549
theorem i1550 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 74 ∨ v 18 := h.g12.c1550
theorem i1551 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 75 ∨ v 24 := h.g12.c1551
theorem i1552 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 76 ∨ v 30 := h.g12.c1552
theorem i1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 78 ∨ v 42 := h.g12.c1553
theorem i1554 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 55 := h.g12.c1554
theorem i1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 85 := h.g12.c1562
theorem i1563 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 111 := h.g12.c1563
theorem i1564 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 62 ∨ v 11 := h.g12.c1564
theorem i1565 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 81 ∨ v 12 := h.g12.c1565
theorem i1566 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 82 ∨ v 18 := h.g12.c1566
theorem i1567 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 83 ∨ v 24 := h.g12.c1567
theorem i1568 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 84 ∨ v 30 := h.g12.c1568
theorem i1569 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 86 ∨ v 42 := h.g12.c1569
theorem i1570 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 92 := h.g12.c1570
theorem i1571 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 117 := h.g12.c1571
theorem i1572 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 63 ∨ v 11 := h.g12.c1572
theorem i1573 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 88 ∨ v 12 := h.g12.c1573
theorem i1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 89 ∨ v 18 := h.g12.c1574
theorem i1575 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 90 ∨ v 24 := h.g12.c1575
theorem i1576 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 91 ∨ v 30 := h.g12.c1576
theorem i1577 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 93 ∨ v 42 := h.g12.c1577
theorem i1578 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 77 := h.g13.c1578
theorem i1579 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 61 := h.g13.c1579
theorem i1586 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 55 := h.g13.c1586
theorem i1594 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 85 := h.g13.c1594
theorem i1595 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 62 := h.g13.c1595
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 80 ∨ v 1 := h.g13.c1596
theorem i1597 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 107 ∨ v 2 := h.g13.c1597
theorem i1598 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 108 ∨ v 5 := h.g13.c1598
theorem i1599 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 109 ∨ v 7 := h.g13.c1599
theorem i1600 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 110 ∨ v 9 := h.g13.c1600
theorem i1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 111 ∨ v 11 := h.g13.c1601
theorem i1602 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 92 := h.g13.c1602
theorem i1603 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 63 := h.g13.c1603
theorem i1604 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 87 ∨ v 1 := h.g13.c1604
theorem i1605 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 113 ∨ v 2 := h.g13.c1605
theorem i1606 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 114 ∨ v 5 := h.g13.c1606
theorem i1607 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 115 ∨ v 7 := h.g13.c1607
theorem i1609 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 117 ∨ v 11 := h.g13.c1609
theorem i1610 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 274 ∨ v 275 ∨ v 276 ∨ v 277 := h.g13.c1610
theorem i1611 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 77 := h.g13.c1611
theorem i1612 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 73 := h.g13.c1612
theorem i1619 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 55 := h.g13.c1619
theorem i1627 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 85 := h.g13.c1627
theorem i1628 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 81 := h.g13.c1628
theorem i1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 80 ∨ v 3 := h.g13.c1629
theorem i1630 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 107 ∨ v 4 := h.g13.c1630
theorem i1631 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 108 ∨ v 6 := h.g13.c1631
theorem i1632 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 109 ∨ v 8 := h.g13.c1632
theorem i1635 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 92 := h.g13.c1635
theorem i1636 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 88 := h.g13.c1636
theorem i1637 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 87 ∨ v 3 := h.g13.c1637
theorem i1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 113 ∨ v 4 := h.g13.c1638
theorem i1639 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 114 ∨ v 6 := h.g13.c1639
theorem i1640 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 115 ∨ v 8 := h.g13.c1640
theorem i1641 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 116 ∨ v 10 := h.g13.c1641
theorem i1642 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 117 ∨ v 12 := h.g13.c1642
theorem i1643 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 278 ∨ v 279 ∨ v 280 ∨ v 281 := h.g13.c1643
theorem i1644 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 77 := h.g13.c1644
theorem i1645 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ ¬ v 74 := h.g13.c1645
theorem i1652 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 55 := h.g13.c1652
theorem i1660 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 85 := h.g13.c1660
theorem i1661 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 82 := h.g13.c1661
theorem i1662 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 80 ∨ v 13 := h.g13.c1662
theorem i1663 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 107 ∨ v 14 := h.g13.c1663
theorem i1664 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 108 ∨ v 15 := h.g13.c1664
theorem i1665 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 109 ∨ v 16 := h.g13.c1665
theorem i1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 110 ∨ v 17 := h.g13.c1666
theorem i1667 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 111 ∨ v 18 := h.g13.c1667
theorem i1668 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 92 := h.g13.c1668
theorem i1669 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 89 := h.g13.c1669
theorem i1670 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 87 ∨ v 13 := h.g13.c1670
theorem i1671 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 113 ∨ v 14 := h.g13.c1671
theorem i1672 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 114 ∨ v 15 := h.g13.c1672
theorem i1673 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 115 ∨ v 16 := h.g13.c1673
theorem i1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 116 ∨ v 17 := h.g13.c1674
theorem i1676 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 282 ∨ v 283 ∨ v 284 ∨ v 285 := h.g13.c1676
theorem i1677 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 77 := h.g13.c1677
theorem i1678 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 75 := h.g13.c1678
theorem i1685 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 55 := h.g13.c1685
theorem i1693 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 85 := h.g13.c1693
theorem i1694 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 83 := h.g13.c1694
theorem i1695 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 80 ∨ v 19 := h.g13.c1695
theorem i1696 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 107 ∨ v 20 := h.g13.c1696
theorem i1697 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 108 ∨ v 21 := h.g13.c1697
theorem i1698 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 109 ∨ v 22 := h.g13.c1698
theorem i1699 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 110 ∨ v 23 := h.g13.c1699
theorem i1701 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 92 := h.g13.c1701
theorem i1702 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 90 := h.g13.c1702
theorem i1703 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 87 ∨ v 19 := h.g13.c1703
theorem i1704 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 113 ∨ v 20 := h.g13.c1704
theorem i1705 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 114 ∨ v 21 := h.g13.c1705
theorem i1706 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 115 ∨ v 22 := h.g13.c1706
theorem i1707 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 116 ∨ v 23 := h.g13.c1707
theorem i1708 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 117 ∨ v 24 := h.g13.c1708
theorem i1709 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 286 ∨ v 287 ∨ v 288 ∨ v 289 := h.g13.c1709
theorem i1710 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 77 := h.g13.c1710
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 76 := h.g13.c1711
theorem i1718 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 55 := h.g13.c1718
theorem i1726 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 85 := h.g13.c1726
theorem i1727 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 84 := h.g13.c1727
theorem i1728 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 80 ∨ v 25 := h.g14.c1728
theorem i1731 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 109 ∨ v 28 := h.g14.c1731
theorem i1732 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 110 ∨ v 29 := h.g14.c1732
theorem i1734 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 92 := h.g14.c1734
theorem i1735 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 91 := h.g14.c1735
theorem i1736 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 87 ∨ v 25 := h.g14.c1736
theorem i1737 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 113 ∨ v 26 := h.g14.c1737
theorem i1738 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 114 ∨ v 27 := h.g14.c1738
theorem i1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 115 ∨ v 28 := h.g14.c1739
theorem i1740 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 116 ∨ v 29 := h.g14.c1740
theorem i1741 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 117 ∨ v 30 := h.g14.c1741
theorem i1742 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293 := h.g14.c1742
theorem i1743 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 77 := h.g14.c1743
theorem i1744 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 78 := h.g14.c1744
theorem i1751 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 55 := h.g14.c1751
theorem i1759 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 85 := h.g14.c1759
theorem i1760 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 86 := h.g14.c1760
theorem i1761 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 80 ∨ v 37 := h.g14.c1761
theorem i1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 107 ∨ v 38 := h.g14.c1762
theorem i1763 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 108 ∨ v 39 := h.g14.c1763
theorem i1765 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 110 ∨ v 41 := h.g14.c1765
theorem i1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 111 ∨ v 42 := h.g14.c1766
theorem i1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 92 := h.g14.c1767
theorem i1768 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 93 := h.g14.c1768
theorem i1769 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 87 ∨ v 37 := h.g14.c1769
theorem i1770 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 113 ∨ v 38 := h.g14.c1770
theorem i1771 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 114 ∨ v 39 := h.g14.c1771
theorem i1772 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 115 ∨ v 40 := h.g14.c1772
theorem i1773 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 116 ∨ v 41 := h.g14.c1773
theorem i1774 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 117 ∨ v 42 := h.g14.c1774
theorem i1775 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 294 ∨ v 295 ∨ v 296 ∨ v 297 := h.g14.c1775
theorem i1776 (v : Nat → Prop) (h : Inputs v) : v 298 ∨ v 299 ∨ v 300 ∨ v 301 := h.g14.c1776
theorem i1778 (v : Nat → Prop) (h : Inputs v) : v 302 ∨ v 303 ∨ v 304 ∨ v 305 := h.g14.c1778
theorem i1780 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 78 := h.g14.c1780
theorem i1782 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 56 := h.g14.c1782
theorem i1783 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 66 := h.g14.c1783
theorem i1784 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 86 := h.g14.c1784
theorem i1785 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 67 := h.g14.c1785
theorem i1786 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 93 := h.g14.c1786
theorem i1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 78 := h.g14.c1787
theorem i1788 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 56 := h.g14.c1788
theorem i1789 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 86 := h.g14.c1789
theorem i1790 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 93 := h.g14.c1790
theorem i1791 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 307 ∨ v 1 := h.g14.c1791
theorem i1792 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 308 ∨ v 2 := h.g14.c1792
theorem i1793 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 309 ∨ v 5 := h.g14.c1793
theorem i1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 310 ∨ v 7 := h.g14.c1794
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 311 ∨ v 9 := h.g14.c1795
theorem i1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 312 ∨ v 11 := h.g14.c1796
theorem i1797 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 78 := h.g14.c1797
theorem i1798 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 61 := h.g14.c1798
theorem i1805 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 56 := h.g14.c1805
theorem i1813 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 86 := h.g14.c1813
theorem i1814 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 62 := h.g14.c1814
theorem i1815 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 80 ∨ v 1 := h.g14.c1815
theorem i1816 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 107 ∨ v 2 := h.g14.c1816
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 108 ∨ v 5 := h.g14.c1817
theorem i1818 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 109 ∨ v 7 := h.g14.c1818
theorem i1819 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 110 ∨ v 9 := h.g14.c1819
theorem i1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 93 := h.g14.c1821
theorem i1822 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 63 := h.g14.c1822
theorem i1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 87 ∨ v 1 := h.g14.c1823
theorem i1824 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 113 ∨ v 2 := h.g14.c1824
theorem i1825 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 114 ∨ v 5 := h.g14.c1825
theorem i1826 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 115 ∨ v 7 := h.g14.c1826
theorem i1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 116 ∨ v 9 := h.g14.c1827
theorem i1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 117 ∨ v 11 := h.g14.c1828
theorem i1829 (v : Nat → Prop) (h : Inputs v) : v 306 ∨ v 313 ∨ v 314 ∨ v 315 ∨ v 316 := h.g14.c1829
theorem i1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 307 ∨ v 3 := h.g14.c1830
theorem i1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 308 ∨ v 4 := h.g14.c1831
theorem i1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 309 ∨ v 6 := h.g14.c1832
theorem i1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 310 ∨ v 8 := h.g14.c1833
theorem i1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 311 ∨ v 10 := h.g14.c1834
theorem i1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 312 ∨ v 12 := h.g14.c1835
theorem i1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 78 := h.g14.c1836
theorem i1837 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ ¬ v 73 := h.g14.c1837
theorem i1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 56 := h.g14.c1844
theorem i1852 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 86 := h.g14.c1852
theorem i1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 81 := h.g14.c1853
theorem i1854 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 80 ∨ v 3 := h.g14.c1854
theorem i1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 107 ∨ v 4 := h.g15.c1855
theorem i1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 108 ∨ v 6 := h.g15.c1856
theorem i1857 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 109 ∨ v 8 := h.g15.c1857
theorem i1858 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 110 ∨ v 10 := h.g15.c1858
theorem i1860 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 93 := h.g15.c1860
theorem i1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 88 := h.g15.c1861
theorem i1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 87 ∨ v 3 := h.g15.c1862
theorem i1863 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 113 ∨ v 4 := h.g15.c1863
theorem i1864 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 114 ∨ v 6 := h.g15.c1864
theorem i1865 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 115 ∨ v 8 := h.g15.c1865
theorem i1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 116 ∨ v 10 := h.g15.c1866
theorem i1867 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 117 ∨ v 12 := h.g15.c1867
theorem i1868 (v : Nat → Prop) (h : Inputs v) : v 317 ∨ v 318 ∨ v 319 ∨ v 320 ∨ v 321 := h.g15.c1868
theorem i1869 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 307 ∨ v 13 := h.g15.c1869
theorem i1870 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 308 ∨ v 14 := h.g15.c1870
theorem i1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 309 ∨ v 15 := h.g15.c1871
theorem i1872 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 310 ∨ v 16 := h.g15.c1872
theorem i1873 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 311 ∨ v 17 := h.g15.c1873
theorem i1874 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 312 ∨ v 18 := h.g15.c1874
theorem i1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 78 := h.g15.c1875
theorem i1876 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 74 := h.g15.c1876
theorem i1883 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 56 := h.g15.c1883
theorem i1891 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 86 := h.g15.c1891
theorem i1892 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 82 := h.g15.c1892
theorem i1893 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 80 ∨ v 13 := h.g15.c1893
theorem i1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 107 ∨ v 14 := h.g15.c1894
theorem i1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 108 ∨ v 15 := h.g15.c1895
theorem i1896 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 109 ∨ v 16 := h.g15.c1896
theorem i1897 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 110 ∨ v 17 := h.g15.c1897
theorem i1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 111 ∨ v 18 := h.g15.c1898
theorem i1899 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 93 := h.g15.c1899
theorem i1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 89 := h.g15.c1900
theorem i1901 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 87 ∨ v 13 := h.g15.c1901
theorem i1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 113 ∨ v 14 := h.g15.c1902
theorem i1903 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 114 ∨ v 15 := h.g15.c1903
theorem i1904 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 115 ∨ v 16 := h.g15.c1904
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 116 ∨ v 17 := h.g15.c1905
theorem i1906 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 117 ∨ v 18 := h.g15.c1906
theorem i1907 (v : Nat → Prop) (h : Inputs v) : v 322 ∨ v 323 ∨ v 324 ∨ v 325 ∨ v 326 := h.g15.c1907
theorem i1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 307 ∨ v 19 := h.g15.c1908
theorem i1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 308 ∨ v 20 := h.g15.c1909
theorem i1910 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 309 ∨ v 21 := h.g15.c1910
theorem i1911 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 310 ∨ v 22 := h.g15.c1911
theorem i1912 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 311 ∨ v 23 := h.g15.c1912
theorem i1913 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 312 ∨ v 24 := h.g15.c1913
theorem i1914 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 78 := h.g15.c1914
theorem i1915 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 75 := h.g15.c1915
theorem i1922 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 56 := h.g15.c1922
theorem i1930 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 86 := h.g15.c1930
theorem i1931 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 83 := h.g15.c1931
theorem i1932 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 80 ∨ v 19 := h.g15.c1932
theorem i1933 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 107 ∨ v 20 := h.g15.c1933
theorem i1934 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 108 ∨ v 21 := h.g15.c1934
theorem i1935 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 109 ∨ v 22 := h.g15.c1935
theorem i1936 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 110 ∨ v 23 := h.g15.c1936
theorem i1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 111 ∨ v 24 := h.g15.c1937
theorem i1938 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 93 := h.g15.c1938
theorem i1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 90 := h.g15.c1939
theorem i1940 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 87 ∨ v 19 := h.g15.c1940
theorem i1941 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 113 ∨ v 20 := h.g15.c1941
theorem i1943 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 115 ∨ v 22 := h.g15.c1943
theorem i1944 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 116 ∨ v 23 := h.g15.c1944
theorem i1945 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 117 ∨ v 24 := h.g15.c1945
theorem i1946 (v : Nat → Prop) (h : Inputs v) : v 327 ∨ v 328 ∨ v 329 ∨ v 330 ∨ v 331 := h.g15.c1946
theorem i1947 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 307 ∨ v 25 := h.g15.c1947
theorem i1948 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 308 ∨ v 26 := h.g15.c1948
theorem i1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 309 ∨ v 27 := h.g15.c1949
theorem i1950 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 310 ∨ v 28 := h.g15.c1950
theorem i1951 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 311 ∨ v 29 := h.g15.c1951
theorem i1952 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 312 ∨ v 30 := h.g15.c1952
theorem i1953 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 78 := h.g15.c1953
theorem i1954 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 76 := h.g15.c1954
theorem i1961 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 56 := h.g15.c1961
theorem i1969 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 86 := h.g15.c1969
theorem i1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 84 := h.g15.c1970
theorem i1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 80 ∨ v 25 := h.g15.c1971
theorem i1972 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 107 ∨ v 26 := h.g15.c1972
theorem i1973 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 108 ∨ v 27 := h.g15.c1973
theorem i1974 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 109 ∨ v 28 := h.g15.c1974
theorem i1975 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 110 ∨ v 29 := h.g15.c1975
theorem i1976 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 111 ∨ v 30 := h.g16.c1976
theorem i1977 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 93 := h.g16.c1977
theorem i1978 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 91 := h.g16.c1978
theorem i1979 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 87 ∨ v 25 := h.g16.c1979
theorem i1980 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 113 ∨ v 26 := h.g16.c1980
theorem i1981 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 114 ∨ v 27 := h.g16.c1981
theorem i1982 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 115 ∨ v 28 := h.g16.c1982
theorem i1983 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 116 ∨ v 29 := h.g16.c1983
theorem i1984 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 117 ∨ v 30 := h.g16.c1984
theorem i1985 (v : Nat → Prop) (h : Inputs v) : v 332 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336 := h.g16.c1985
theorem i1986 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 307 ∨ v 31 := h.g16.c1986
theorem i1987 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 308 ∨ v 32 := h.g16.c1987
theorem i1988 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 309 ∨ v 33 := h.g16.c1988
theorem i1989 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 310 ∨ v 34 := h.g16.c1989
theorem i1990 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 311 ∨ v 35 := h.g16.c1990
theorem i1991 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 312 ∨ v 36 := h.g16.c1991
theorem i1992 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 78 := h.g16.c1992
theorem i1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 77 := h.g16.c1993
theorem i2000 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 56 := h.g16.c2000
theorem i2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 86 := h.g16.c2008
theorem i2009 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 85 := h.g16.c2009
theorem i2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 80 ∨ v 31 := h.g16.c2010
theorem i2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 107 ∨ v 32 := h.g16.c2011
theorem i2012 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 108 ∨ v 33 := h.g16.c2012
theorem i2013 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 109 ∨ v 34 := h.g16.c2013
theorem i2014 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 110 ∨ v 35 := h.g16.c2014
theorem i2015 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 111 ∨ v 36 := h.g16.c2015
theorem i2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 93 := h.g16.c2016
theorem i2017 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 92 := h.g16.c2017
theorem i2018 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 87 ∨ v 31 := h.g16.c2018
theorem i2020 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 114 ∨ v 33 := h.g16.c2020
theorem i2021 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 115 ∨ v 34 := h.g16.c2021
theorem i2022 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 116 ∨ v 35 := h.g16.c2022
theorem i2023 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 117 ∨ v 36 := h.g16.c2023
theorem i2024 (v : Nat → Prop) (h : Inputs v) : v 337 ∨ v 338 ∨ v 339 ∨ v 340 ∨ v 341 := h.g16.c2024
theorem i2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 80 := h.g16.c2037
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 107 := h.g16.c2038
theorem i2039 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 108 := h.g16.c2039
theorem i2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 109 := h.g16.c2040
theorem i2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 110 := h.g16.c2041
theorem i2042 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 111 := h.g16.c2042
theorem i2043 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 87 := h.g16.c2043
theorem i2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 113 := h.g16.c2044
theorem i2045 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 114 := h.g16.c2045
theorem i2046 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 115 := h.g16.c2046
theorem i2047 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 116 := h.g16.c2047
theorem i2048 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 117 := h.g16.c2048
theorem i2049 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 := h.g16.c2049
theorem i2050 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 := h.g16.c2050
theorem i2051 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 := h.g16.c2051
theorem i2052 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 := h.g16.c2052
theorem i2053 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 := h.g16.c2053
theorem i2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 := h.g16.c2054
theorem i2055 (v : Nat → Prop) (h : Inputs v) : v 342 ∨ v 343 ∨ v 344 ∨ v 345 ∨ v 346 := h.g16.c2055
theorem i2057 (v : Nat → Prop) (h : Inputs v) : v 351 ∨ v 352 ∨ v 353 ∨ v 354 := h.g16.c2057
theorem i2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 72 := h.g16.c2059
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 79 := h.g16.c2061
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 349 := h.g16.c2062
theorem i2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 80 := h.g16.c2063
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 350 := h.g16.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 87 := h.g16.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 72 := h.g16.c2066
theorem i2073 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 79 := h.g16.c2073
theorem i2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 101 ∨ v 2 := h.g16.c2075
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 102 ∨ v 5 := h.g16.c2076
theorem i2077 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 103 ∨ v 7 := h.g16.c2077
theorem i2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 104 ∨ v 9 := h.g16.c2078
theorem i2079 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 105 ∨ v 11 := h.g16.c2079
theorem i2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 80 := h.g16.c2080
theorem i2081 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 62 := h.g16.c2081
theorem i2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 107 ∨ v 2 := h.g16.c2082
theorem i2083 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 108 ∨ v 5 := h.g16.c2083
theorem i2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 109 ∨ v 7 := h.g16.c2084
theorem i2085 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 110 ∨ v 9 := h.g16.c2085
theorem i2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 111 ∨ v 11 := h.g16.c2086
theorem i2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 87 := h.g16.c2087
theorem i2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 63 := h.g16.c2088
theorem i2089 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 113 ∨ v 2 := h.g16.c2089
theorem i2090 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 114 ∨ v 5 := h.g16.c2090
theorem i2091 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 115 ∨ v 7 := h.g16.c2091
theorem i2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 116 ∨ v 9 := h.g17.c2092
theorem i2093 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 117 ∨ v 11 := h.g17.c2093
theorem i2094 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 307 := h.g17.c2094
theorem i2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 308 ∨ v 2 := h.g17.c2096
theorem i2097 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 309 ∨ v 5 := h.g17.c2097
theorem i2098 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 310 ∨ v 7 := h.g17.c2098
theorem i2099 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 311 ∨ v 9 := h.g17.c2099
theorem i2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 312 ∨ v 11 := h.g17.c2100
theorem i2101 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 72 := h.g17.c2101
theorem i2110 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 79 := h.g17.c2110
theorem i2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 101 := h.g17.c2111
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 80 := h.g17.c2119
theorem i2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 107 := h.g17.c2120
theorem i2121 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 62 ∨ v 2 := h.g17.c2121
theorem i2122 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 81 ∨ v 4 := h.g17.c2122
theorem i2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 82 ∨ v 14 := h.g17.c2123
theorem i2124 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 83 ∨ v 20 := h.g17.c2124
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 84 ∨ v 26 := h.g17.c2125
theorem i2126 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 85 ∨ v 32 := h.g17.c2126
theorem i2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 86 ∨ v 38 := h.g17.c2127
theorem i2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 87 := h.g17.c2128
theorem i2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 113 := h.g17.c2129
theorem i2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 63 ∨ v 2 := h.g17.c2130
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 88 ∨ v 4 := h.g17.c2131
theorem i2132 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 89 ∨ v 14 := h.g17.c2132
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 90 ∨ v 20 := h.g17.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 91 ∨ v 26 := h.g17.c2134
theorem i2135 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 92 ∨ v 32 := h.g17.c2135
theorem i2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 93 ∨ v 38 := h.g17.c2136
theorem i2137 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 307 := h.g17.c2137
theorem i2138 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 308 := h.g17.c2138
theorem i2145 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 49 ∨ v 38 := h.g17.c2145
theorem i2146 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 := h.g17.c2146
theorem i2147 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 72 := h.g17.c2147
theorem i2157 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 102 := h.g17.c2157
theorem i2165 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 80 := h.g17.c2165
theorem i2166 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 108 := h.g17.c2166
theorem i2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 62 ∨ v 5 := h.g17.c2167
theorem i2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 81 ∨ v 6 := h.g17.c2168
theorem i2169 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 82 ∨ v 15 := h.g17.c2169
theorem i2170 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 83 ∨ v 21 := h.g17.c2170
theorem i2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 84 ∨ v 27 := h.g17.c2171
theorem i2173 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 86 ∨ v 39 := h.g17.c2173
theorem i2174 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 87 := h.g17.c2174
theorem i2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 114 := h.g17.c2175
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 63 ∨ v 5 := h.g17.c2176
theorem i2177 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 88 ∨ v 6 := h.g17.c2177
theorem i2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 89 ∨ v 15 := h.g17.c2178
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 90 ∨ v 21 := h.g17.c2179
theorem i2180 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 91 ∨ v 27 := h.g17.c2180
theorem i2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 92 ∨ v 33 := h.g17.c2181
theorem i2182 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 93 ∨ v 39 := h.g17.c2182
theorem i2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 307 := h.g17.c2183
theorem i2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 309 := h.g17.c2184
theorem i2191 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 49 ∨ v 39 := h.g17.c2191
theorem i2192 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 := h.g17.c2192
theorem i2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 72 := h.g17.c2193
theorem i2202 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 79 := h.g17.c2202
theorem i2203 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 103 := h.g17.c2203
theorem i2211 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 80 := h.g17.c2211
theorem i2212 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 109 := h.g17.c2212
theorem i2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 62 ∨ v 7 := h.g17.c2213
theorem i2214 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 81 ∨ v 8 := h.g17.c2214
theorem i2215 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 82 ∨ v 16 := h.g17.c2215
theorem i2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 83 ∨ v 22 := h.g17.c2216
theorem i2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 84 ∨ v 28 := h.g17.c2217
theorem i2218 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 85 ∨ v 34 := h.g17.c2218
theorem i2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 86 ∨ v 40 := h.g17.c2219
theorem i2220 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 87 := h.g17.c2220
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 115 := h.g17.c2221
theorem i2222 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 63 ∨ v 7 := h.g17.c2222
theorem i2223 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 88 ∨ v 8 := h.g17.c2223
theorem i2224 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 89 ∨ v 16 := h.g17.c2224
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 90 ∨ v 22 := h.g17.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 91 ∨ v 28 := h.g17.c2226
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 92 ∨ v 34 := h.g17.c2227
theorem i2228 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 93 ∨ v 40 := h.g17.c2228
theorem i2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 307 := h.g17.c2229
theorem i2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 310 := h.g17.c2230
theorem i2237 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 49 ∨ v 40 := h.g17.c2237
theorem i2238 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369 := h.g18.c2238
theorem i2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 72 := h.g18.c2239
theorem i2248 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 79 := h.g18.c2248
theorem i2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 104 := h.g18.c2249
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 80 := h.g18.c2257
theorem i2258 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 110 := h.g18.c2258
theorem i2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 62 ∨ v 9 := h.g18.c2259
theorem i2260 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 81 ∨ v 10 := h.g18.c2260
theorem i2261 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 82 ∨ v 17 := h.g18.c2261
theorem i2262 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 83 ∨ v 23 := h.g18.c2262
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 84 ∨ v 29 := h.g18.c2263
theorem i2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 85 ∨ v 35 := h.g18.c2264
theorem i2265 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 86 ∨ v 41 := h.g18.c2265
theorem i2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 87 := h.g18.c2266
theorem i2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 116 := h.g18.c2267
theorem i2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 63 ∨ v 9 := h.g18.c2268
theorem i2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 88 ∨ v 10 := h.g18.c2269
theorem i2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 89 ∨ v 17 := h.g18.c2270
theorem i2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 90 ∨ v 23 := h.g18.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 91 ∨ v 29 := h.g18.c2272
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 92 ∨ v 35 := h.g18.c2273
theorem i2274 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 93 ∨ v 41 := h.g18.c2274
theorem i2275 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 307 := h.g18.c2275
theorem i2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 311 := h.g18.c2276
theorem i2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 49 ∨ v 41 := h.g18.c2283
theorem i2284 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 370 ∨ v 371 ∨ v 372 ∨ v 373 ∨ v 374 := h.g18.c2284
theorem i2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 72 := h.g18.c2285
theorem i2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 105 := h.g18.c2295
theorem i2303 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 80 := h.g18.c2303
theorem i2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 111 := h.g18.c2304
theorem i2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 82 ∨ v 18 := h.g18.c2307
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 83 ∨ v 24 := h.g18.c2308
theorem i2309 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 84 ∨ v 30 := h.g18.c2309
theorem i2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 85 ∨ v 36 := h.g18.c2310
theorem i2311 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 86 ∨ v 42 := h.g18.c2311
theorem i2312 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 87 := h.g18.c2312
theorem i2313 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 117 := h.g18.c2313
theorem i2315 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 88 ∨ v 12 := h.g18.c2315
theorem i2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 89 ∨ v 18 := h.g18.c2316
theorem i2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 90 ∨ v 24 := h.g18.c2317
theorem i2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 91 ∨ v 30 := h.g18.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 92 ∨ v 36 := h.g18.c2319
theorem i2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 93 ∨ v 42 := h.g18.c2320
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 307 := h.g18.c2321
theorem i2322 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 312 := h.g18.c2322
theorem i2329 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 49 ∨ v 42 := h.g18.c2329
theorem i2330 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379 := h.g18.c2330
theorem i2331 (v : Nat → Prop) (h : Inputs v) : v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384 := h.g18.c2331
theorem i2333 (v : Nat → Prop) (h : Inputs v) : v 385 ∨ v 386 ∨ v 387 ∨ v 388 := h.g18.c2333
theorem i2335 (v : Nat → Prop) (h : Inputs v) : ¬ v 385 ∨ v 95 := h.g18.c2335
theorem i2337 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ v 101 := h.g18.c2337
theorem i2338 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 349 := h.g18.c2338
theorem i2339 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 107 := h.g18.c2339
theorem i2340 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ v 350 := h.g18.c2340
theorem i2341 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ v 113 := h.g18.c2341
theorem i2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 95 := h.g18.c2342
theorem i2349 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 101 := h.g18.c2349
theorem i2351 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 79 ∨ v 3 := h.g18.c2351
theorem i2352 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 102 ∨ v 6 := h.g18.c2352
theorem i2353 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 103 ∨ v 8 := h.g18.c2353
theorem i2354 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 104 ∨ v 10 := h.g18.c2354
theorem i2355 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 105 ∨ v 12 := h.g18.c2355
theorem i2356 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 107 := h.g18.c2356
theorem i2357 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 81 := h.g18.c2357
theorem i2358 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 80 ∨ v 3 := h.g18.c2358
theorem i2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 108 ∨ v 6 := h.g18.c2359
theorem i2360 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 109 ∨ v 8 := h.g18.c2360
theorem i2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 110 ∨ v 10 := h.g18.c2361
theorem i2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 111 ∨ v 12 := h.g18.c2362
theorem i2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ v 113 := h.g18.c2363
theorem i2364 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 88 := h.g18.c2364
theorem i2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 87 ∨ v 3 := h.g18.c2365
theorem i2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 114 ∨ v 6 := h.g18.c2366
theorem i2367 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 115 ∨ v 8 := h.g18.c2367
theorem i2368 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 116 ∨ v 10 := h.g18.c2368
theorem i2369 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 117 ∨ v 12 := h.g18.c2369
theorem i2370 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ v 308 := h.g18.c2370
theorem i2372 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 307 ∨ v 3 := h.g18.c2372
theorem i2373 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 309 ∨ v 6 := h.g18.c2373
theorem i2374 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 310 ∨ v 8 := h.g18.c2374
theorem i2375 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 311 ∨ v 10 := h.g19.c2375
theorem i2376 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 312 ∨ v 12 := h.g19.c2376
theorem i2377 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ v 95 := h.g19.c2377
theorem i2386 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ v 101 := h.g19.c2386
theorem i2387 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ ¬ v 79 := h.g19.c2387
theorem i2395 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ v 107 := h.g19.c2395
theorem i2396 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 80 := h.g19.c2396
theorem i2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 62 ∨ v 1 := h.g19.c2397
theorem i2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 81 ∨ v 3 := h.g19.c2398
theorem i2399 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 82 ∨ v 13 := h.g19.c2399
theorem i2400 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 83 ∨ v 19 := h.g19.c2400
theorem i2401 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 84 ∨ v 25 := h.g19.c2401
theorem i2402 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 85 ∨ v 31 := h.g19.c2402
theorem i2403 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 86 ∨ v 37 := h.g19.c2403
theorem i2404 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 113 := h.g19.c2404
theorem i2405 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 87 := h.g19.c2405
theorem i2406 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 63 ∨ v 1 := h.g19.c2406
theorem i2407 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 88 ∨ v 3 := h.g19.c2407
theorem i2408 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 89 ∨ v 13 := h.g19.c2408
theorem i2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 90 ∨ v 19 := h.g19.c2409
theorem i2410 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 91 ∨ v 25 := h.g19.c2410
theorem i2411 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 92 ∨ v 31 := h.g19.c2411
theorem i2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 93 ∨ v 37 := h.g19.c2412
theorem i2413 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 308 := h.g19.c2413
theorem i2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 307 := h.g19.c2414
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 49 ∨ v 37 := h.g19.c2421
theorem i2422 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 389 ∨ v 390 ∨ v 391 ∨ v 392 ∨ v 393 := h.g19.c2422
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 95 := h.g19.c2423
theorem i2432 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 101 := h.g19.c2432
theorem i2433 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 102 := h.g19.c2433
theorem i2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 107 := h.g19.c2441
theorem i2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 108 := h.g19.c2442
theorem i2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 62 ∨ v 5 := h.g19.c2443
theorem i2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 81 ∨ v 6 := h.g19.c2444
theorem i2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 82 ∨ v 15 := h.g19.c2445
theorem i2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 83 ∨ v 21 := h.g19.c2446
theorem i2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 84 ∨ v 27 := h.g19.c2447
theorem i2448 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 85 ∨ v 33 := h.g19.c2448
theorem i2449 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 86 ∨ v 39 := h.g19.c2449
theorem i2450 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 113 := h.g19.c2450
theorem i2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 114 := h.g19.c2451
theorem i2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 63 ∨ v 5 := h.g19.c2452
theorem i2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 88 ∨ v 6 := h.g19.c2453
theorem i2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 89 ∨ v 15 := h.g19.c2454
theorem i2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 90 ∨ v 21 := h.g19.c2455
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 93 ∨ v 39 := h.g19.c2458
theorem i2459 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 308 := h.g19.c2459
theorem i2460 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 309 := h.g19.c2460
theorem i2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 49 ∨ v 39 := h.g19.c2467
theorem i2468 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 394 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398 := h.g19.c2468
theorem i2469 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 95 := h.g19.c2469
theorem i2478 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 101 := h.g19.c2478
theorem i2479 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 103 := h.g19.c2479
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 107 := h.g19.c2487
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 109 := h.g19.c2488
theorem i2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 62 ∨ v 7 := h.g19.c2489
theorem i2490 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 81 ∨ v 8 := h.g19.c2490
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 82 ∨ v 16 := h.g19.c2491
theorem i2492 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 83 ∨ v 22 := h.g19.c2492
theorem i2493 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 84 ∨ v 28 := h.g19.c2493
theorem i2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 85 ∨ v 34 := h.g19.c2494
theorem i2495 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 86 ∨ v 40 := h.g19.c2495
theorem i2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 113 := h.g19.c2496
theorem i2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 115 := h.g19.c2497
theorem i2498 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 63 ∨ v 7 := h.g19.c2498
theorem i2499 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 88 ∨ v 8 := h.g19.c2499
theorem i2500 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 89 ∨ v 16 := h.g19.c2500
theorem i2501 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 90 ∨ v 22 := h.g19.c2501
theorem i2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 91 ∨ v 28 := h.g19.c2502
theorem i2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 92 ∨ v 34 := h.g19.c2503
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 93 ∨ v 40 := h.g19.c2504
theorem i2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ v 308 := h.g19.c2505
theorem i2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 310 := h.g19.c2506
theorem i2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 49 ∨ v 40 := h.g19.c2513
theorem i2514 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 399 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403 := h.g19.c2514
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ v 95 := h.g19.c2515
theorem i2525 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 104 := h.g19.c2525
theorem i2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 107 := h.g19.c2533
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 110 := h.g19.c2534
theorem i2535 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 62 ∨ v 9 := h.g19.c2535
theorem i2536 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 81 ∨ v 10 := h.g20.c2536
theorem i2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 82 ∨ v 17 := h.g20.c2537
theorem i2538 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 83 ∨ v 23 := h.g20.c2538
theorem i2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 84 ∨ v 29 := h.g20.c2539
theorem i2540 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 85 ∨ v 35 := h.g20.c2540
theorem i2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 86 ∨ v 41 := h.g20.c2541
theorem i2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 113 := h.g20.c2542
theorem i2543 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 116 := h.g20.c2543
theorem i2544 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 63 ∨ v 9 := h.g20.c2544
theorem i2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 88 ∨ v 10 := h.g20.c2545
theorem i2546 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 89 ∨ v 17 := h.g20.c2546
theorem i2547 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 90 ∨ v 23 := h.g20.c2547
theorem i2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 91 ∨ v 29 := h.g20.c2548
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 92 ∨ v 35 := h.g20.c2549
theorem i2550 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 93 ∨ v 41 := h.g20.c2550
theorem i2551 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 308 := h.g20.c2551
theorem i2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 311 := h.g20.c2552
theorem i2559 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 49 ∨ v 41 := h.g20.c2559
theorem i2560 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 404 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408 := h.g20.c2560
theorem i2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 95 := h.g20.c2561
theorem i2571 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ ¬ v 105 := h.g20.c2571
theorem i2579 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 107 := h.g20.c2579
theorem i2580 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 111 := h.g20.c2580
theorem i2581 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 62 ∨ v 11 := h.g20.c2581
theorem i2582 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 81 ∨ v 12 := h.g20.c2582
theorem i2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 82 ∨ v 18 := h.g20.c2583
theorem i2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 83 ∨ v 24 := h.g20.c2584
theorem i2586 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 85 ∨ v 36 := h.g20.c2586
theorem i2588 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 113 := h.g20.c2588
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 117 := h.g20.c2589
theorem i2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 63 ∨ v 11 := h.g20.c2590
theorem i2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 88 ∨ v 12 := h.g20.c2591
theorem i2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 90 ∨ v 24 := h.g20.c2593
theorem i2594 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 91 ∨ v 30 := h.g20.c2594
theorem i2595 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 92 ∨ v 36 := h.g20.c2595
theorem i2596 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 93 ∨ v 42 := h.g20.c2596
theorem i2597 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 308 := h.g20.c2597
theorem i2598 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 312 := h.g20.c2598
theorem i2605 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 49 ∨ v 42 := h.g20.c2605
theorem i2606 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 409 ∨ v 410 ∨ v 411 ∨ v 412 ∨ v 413 := h.g20.c2606
theorem i2607 (v : Nat → Prop) (h : Inputs v) : v 414 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418 := h.g20.c2607
theorem i2609 (v : Nat → Prop) (h : Inputs v) : v 419 ∨ v 420 ∨ v 421 ∨ v 422 := h.g20.c2609
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 96 := h.g20.c2611
theorem i2613 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 102 := h.g20.c2613
theorem i2614 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 349 := h.g20.c2614
theorem i2615 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 108 := h.g20.c2615
theorem i2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 350 := h.g20.c2616
theorem i2617 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 114 := h.g20.c2617
theorem i2618 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 96 := h.g20.c2618
theorem i2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ v 102 := h.g20.c2625
theorem i2627 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 79 ∨ v 13 := h.g20.c2627
theorem i2628 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 101 ∨ v 14 := h.g20.c2628
theorem i2629 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 103 ∨ v 16 := h.g20.c2629
theorem i2630 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 104 ∨ v 17 := h.g20.c2630
theorem i2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 105 ∨ v 18 := h.g20.c2631
theorem i2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ v 108 := h.g20.c2632
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 82 := h.g20.c2633
theorem i2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 80 ∨ v 13 := h.g20.c2634
theorem i2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 107 ∨ v 14 := h.g20.c2635
theorem i2636 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 109 ∨ v 16 := h.g20.c2636
theorem i2637 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 110 ∨ v 17 := h.g20.c2637
theorem i2638 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 111 ∨ v 18 := h.g20.c2638
theorem i2639 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ v 114 := h.g20.c2639
theorem i2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 89 := h.g20.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 87 ∨ v 13 := h.g20.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 113 ∨ v 14 := h.g20.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 115 ∨ v 16 := h.g20.c2643
theorem i2644 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 116 ∨ v 17 := h.g20.c2644
theorem i2645 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 117 ∨ v 18 := h.g20.c2645
theorem i2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 309 := h.g20.c2646
theorem i2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 307 ∨ v 13 := h.g20.c2648
theorem i2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 308 ∨ v 14 := h.g20.c2649
theorem i2650 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 310 ∨ v 16 := h.g20.c2650
theorem i2651 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 311 ∨ v 17 := h.g20.c2651
theorem i2652 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 312 ∨ v 18 := h.g20.c2652
theorem i2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ v 96 := h.g20.c2653
theorem i2662 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 102 := h.g20.c2662
theorem i2663 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ ¬ v 79 := h.g20.c2663
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 108 := h.g20.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 80 := h.g20.c2672
theorem i2673 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 62 ∨ v 1 := h.g21.c2673
theorem i2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 81 ∨ v 3 := h.g21.c2674
theorem i2675 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 82 ∨ v 13 := h.g21.c2675
theorem i2676 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 83 ∨ v 19 := h.g21.c2676
theorem i2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 84 ∨ v 25 := h.g21.c2677
theorem i2678 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 85 ∨ v 31 := h.g21.c2678
theorem i2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 86 ∨ v 37 := h.g21.c2679
theorem i2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 114 := h.g21.c2680
theorem i2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 87 := h.g21.c2681
theorem i2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 63 ∨ v 1 := h.g21.c2682
theorem i2683 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 88 ∨ v 3 := h.g21.c2683
theorem i2684 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 89 ∨ v 13 := h.g21.c2684
theorem i2685 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 90 ∨ v 19 := h.g21.c2685
theorem i2686 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 91 ∨ v 25 := h.g21.c2686
theorem i2687 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 92 ∨ v 31 := h.g21.c2687
theorem i2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 93 ∨ v 37 := h.g21.c2688
theorem i2689 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ v 309 := h.g21.c2689
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ ¬ v 307 := h.g21.c2690
theorem i2697 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ ¬ v 49 ∨ v 37 := h.g21.c2697
theorem i2698 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426 ∨ v 427 := h.g21.c2698
theorem i2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ v 96 := h.g21.c2699
theorem i2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ v 102 := h.g21.c2708
theorem i2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ ¬ v 101 := h.g21.c2709
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ v 108 := h.g21.c2717
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 107 := h.g21.c2718
theorem i2719 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 62 ∨ v 2 := h.g21.c2719
theorem i2720 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 81 ∨ v 4 := h.g21.c2720
theorem i2721 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 82 ∨ v 14 := h.g21.c2721
theorem i2722 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 83 ∨ v 20 := h.g21.c2722
theorem i2723 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 84 ∨ v 26 := h.g21.c2723
theorem i2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 85 ∨ v 32 := h.g21.c2724
theorem i2725 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ ¬ v 86 ∨ v 38 := h.g21.c2725
theorem i2726 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ v 114 := h.g21.c2726
theorem i2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 113 := h.g21.c2727
theorem i2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 63 ∨ v 2 := h.g21.c2728
theorem i2729 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 88 ∨ v 4 := h.g21.c2729
theorem i2730 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 89 ∨ v 14 := h.g21.c2730
theorem i2731 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 90 ∨ v 20 := h.g21.c2731
theorem i2732 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 91 ∨ v 26 := h.g21.c2732
theorem i2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 92 ∨ v 32 := h.g21.c2733
theorem i2734 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 93 ∨ v 38 := h.g21.c2734
theorem i2735 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ v 309 := h.g21.c2735
theorem i2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ ¬ v 308 := h.g21.c2736
theorem i2743 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ ¬ v 49 ∨ v 38 := h.g21.c2743
theorem i2744 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 428 ∨ v 429 ∨ v 430 ∨ v 431 ∨ v 432 := h.g21.c2744
theorem i2745 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ v 96 := h.g21.c2745
theorem i2754 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ v 102 := h.g21.c2754
theorem i2755 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 103 := h.g21.c2755
theorem i2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ v 108 := h.g21.c2763
theorem i2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 109 := h.g21.c2764
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 62 ∨ v 7 := h.g21.c2765
theorem i2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 81 ∨ v 8 := h.g21.c2766
theorem i2767 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 82 ∨ v 16 := h.g21.c2767
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 83 ∨ v 22 := h.g21.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 84 ∨ v 28 := h.g21.c2769
theorem i2770 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 85 ∨ v 34 := h.g21.c2770
theorem i2771 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 86 ∨ v 40 := h.g21.c2771
theorem i2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ v 114 := h.g21.c2772
theorem i2773 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 115 := h.g21.c2773
theorem i2774 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 63 ∨ v 7 := h.g21.c2774
theorem i2775 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 88 ∨ v 8 := h.g21.c2775
theorem i2776 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 89 ∨ v 16 := h.g21.c2776
theorem i2777 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 90 ∨ v 22 := h.g21.c2777
theorem i2778 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 91 ∨ v 28 := h.g21.c2778
theorem i2779 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 92 ∨ v 34 := h.g21.c2779
theorem i2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 93 ∨ v 40 := h.g21.c2780
theorem i2781 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ v 309 := h.g21.c2781
theorem i2782 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 310 := h.g21.c2782
theorem i2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 49 ∨ v 40 := h.g21.c2789
theorem i2790 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 433 ∨ v 434 ∨ v 435 ∨ v 436 ∨ v 437 := h.g21.c2790
theorem i2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ v 96 := h.g21.c2791
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 104 := h.g21.c2801
theorem i2809 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ v 108 := h.g21.c2809
theorem i2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 110 := h.g21.c2810
theorem i2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 62 ∨ v 9 := h.g21.c2811
theorem i2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 81 ∨ v 10 := h.g21.c2812
theorem i2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 82 ∨ v 17 := h.g21.c2813
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 83 ∨ v 23 := h.g21.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 84 ∨ v 29 := h.g21.c2815
theorem i2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 85 ∨ v 35 := h.g21.c2816
theorem i2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 86 ∨ v 41 := h.g22.c2817
theorem i2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ v 114 := h.g22.c2818
theorem i2819 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 116 := h.g22.c2819
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 63 ∨ v 9 := h.g22.c2820
theorem i2821 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 88 ∨ v 10 := h.g22.c2821
theorem i2822 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 89 ∨ v 17 := h.g22.c2822
theorem i2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 90 ∨ v 23 := h.g22.c2823
theorem i2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 91 ∨ v 29 := h.g22.c2824
theorem i2825 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 92 ∨ v 35 := h.g22.c2825
theorem i2826 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 93 ∨ v 41 := h.g22.c2826
theorem i2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ v 309 := h.g22.c2827
theorem i2828 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ ¬ v 311 := h.g22.c2828
theorem i2835 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ ¬ v 49 ∨ v 41 := h.g22.c2835
theorem i2836 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 438 ∨ v 439 ∨ v 440 ∨ v 441 ∨ v 442 := h.g22.c2836
theorem i2837 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 96 := h.g22.c2837
theorem i2846 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 102 := h.g22.c2846
theorem i2847 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 105 := h.g22.c2847
theorem i2855 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 108 := h.g22.c2855
theorem i2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 111 := h.g22.c2856
theorem i2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 62 ∨ v 11 := h.g22.c2857
theorem i2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 81 ∨ v 12 := h.g22.c2858
theorem i2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 82 ∨ v 18 := h.g22.c2859
theorem i2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 83 ∨ v 24 := h.g22.c2860
theorem i2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 84 ∨ v 30 := h.g22.c2861
theorem i2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 85 ∨ v 36 := h.g22.c2862
theorem i2863 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 86 ∨ v 42 := h.g22.c2863
theorem i2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ v 114 := h.g22.c2864
theorem i2865 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 117 := h.g22.c2865
theorem i2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 63 ∨ v 11 := h.g22.c2866
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 88 ∨ v 12 := h.g22.c2867
theorem i2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 89 ∨ v 18 := h.g22.c2868
theorem i2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 91 ∨ v 30 := h.g22.c2870
theorem i2871 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 92 ∨ v 36 := h.g22.c2871
theorem i2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 93 ∨ v 42 := h.g22.c2872
theorem i2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ v 309 := h.g22.c2873
theorem i2874 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 312 := h.g22.c2874
theorem i2881 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 49 ∨ v 42 := h.g22.c2881
theorem i2882 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 443 ∨ v 444 ∨ v 445 ∨ v 446 ∨ v 447 := h.g22.c2882
theorem i2883 (v : Nat → Prop) (h : Inputs v) : v 448 ∨ v 449 ∨ v 450 ∨ v 451 ∨ v 452 := h.g22.c2883
theorem i2885 (v : Nat → Prop) (h : Inputs v) : v 453 ∨ v 454 ∨ v 455 ∨ v 456 := h.g22.c2885
theorem i2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ v 97 := h.g22.c2887
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ v 103 := h.g22.c2889
theorem i2890 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ v 349 := h.g22.c2890
theorem i2891 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ v 109 := h.g22.c2891
theorem i2892 (v : Nat → Prop) (h : Inputs v) : ¬ v 456 ∨ v 350 := h.g22.c2892
theorem i2893 (v : Nat → Prop) (h : Inputs v) : ¬ v 456 ∨ v 115 := h.g22.c2893
theorem i2894 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ v 97 := h.g22.c2894
theorem i2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ v 103 := h.g22.c2901
theorem i2903 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 79 ∨ v 19 := h.g22.c2903
theorem i2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 101 ∨ v 20 := h.g22.c2904
theorem i2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 102 ∨ v 21 := h.g22.c2905
theorem i2906 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 104 ∨ v 23 := h.g22.c2906
theorem i2907 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 105 ∨ v 24 := h.g22.c2907
theorem i2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ v 109 := h.g22.c2908
theorem i2909 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 83 := h.g22.c2909
theorem i2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 80 ∨ v 19 := h.g22.c2910
theorem i2911 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 107 ∨ v 20 := h.g22.c2911
theorem i2912 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 108 ∨ v 21 := h.g22.c2912
theorem i2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 110 ∨ v 23 := h.g22.c2913
theorem i2914 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 111 ∨ v 24 := h.g22.c2914
theorem i2915 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ v 115 := h.g22.c2915
theorem i2916 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 90 := h.g22.c2916
theorem i2917 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 87 ∨ v 19 := h.g22.c2917
theorem i2918 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 113 ∨ v 20 := h.g22.c2918
theorem i2919 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 114 ∨ v 21 := h.g22.c2919
theorem i2920 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 116 ∨ v 23 := h.g22.c2920
theorem i2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 117 ∨ v 24 := h.g22.c2921
theorem i2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ v 310 := h.g22.c2922
theorem i2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 307 ∨ v 19 := h.g22.c2924
theorem i2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 308 ∨ v 20 := h.g22.c2925
theorem i2926 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 309 ∨ v 21 := h.g22.c2926
theorem i2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 311 ∨ v 23 := h.g22.c2927
theorem i2928 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 312 ∨ v 24 := h.g22.c2928
theorem i2929 (v : Nat → Prop) (h : Inputs v) : ¬ v 457 ∨ v 97 := h.g22.c2929
theorem i2938 (v : Nat → Prop) (h : Inputs v) : ¬ v 458 ∨ v 103 := h.g22.c2938
theorem i2939 (v : Nat → Prop) (h : Inputs v) : ¬ v 458 ∨ ¬ v 79 := h.g22.c2939
theorem i2947 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ v 109 := h.g22.c2947
theorem i2948 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 80 := h.g22.c2948
theorem i2949 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 62 ∨ v 1 := h.g22.c2949
theorem i2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 81 ∨ v 3 := h.g22.c2950
theorem i2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 82 ∨ v 13 := h.g23.c2951
theorem i2952 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 83 ∨ v 19 := h.g23.c2952
theorem i2953 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 84 ∨ v 25 := h.g23.c2953
theorem i2954 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 85 ∨ v 31 := h.g23.c2954
theorem i2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ ¬ v 86 ∨ v 37 := h.g23.c2955
theorem i2956 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ v 115 := h.g23.c2956
theorem i2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 87 := h.g23.c2957
theorem i2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 63 ∨ v 1 := h.g23.c2958
theorem i2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 88 ∨ v 3 := h.g23.c2959
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 89 ∨ v 13 := h.g23.c2960
theorem i2961 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 90 ∨ v 19 := h.g23.c2961
theorem i2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 91 ∨ v 25 := h.g23.c2962
theorem i2963 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 92 ∨ v 31 := h.g23.c2963
theorem i2964 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ ¬ v 93 ∨ v 37 := h.g23.c2964
theorem i2965 (v : Nat → Prop) (h : Inputs v) : ¬ v 461 ∨ v 310 := h.g23.c2965
theorem i2966 (v : Nat → Prop) (h : Inputs v) : ¬ v 461 ∨ ¬ v 307 := h.g23.c2966
theorem i2973 (v : Nat → Prop) (h : Inputs v) : ¬ v 461 ∨ ¬ v 49 ∨ v 37 := h.g23.c2973
theorem i2974 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 457 ∨ v 458 ∨ v 459 ∨ v 460 ∨ v 461 := h.g23.c2974
theorem i2975 (v : Nat → Prop) (h : Inputs v) : ¬ v 462 ∨ v 97 := h.g23.c2975
theorem i2985 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 101 := h.g23.c2985
theorem i2993 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ v 109 := h.g23.c2993
theorem i2994 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 107 := h.g23.c2994
theorem i2995 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 62 ∨ v 2 := h.g23.c2995
theorem i2996 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 81 ∨ v 4 := h.g23.c2996
theorem i2997 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 82 ∨ v 14 := h.g23.c2997
theorem i2998 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 83 ∨ v 20 := h.g23.c2998
theorem i2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 84 ∨ v 26 := h.g23.c2999
theorem i3000 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 85 ∨ v 32 := h.g23.c3000
theorem i3001 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 86 ∨ v 38 := h.g23.c3001
theorem i3002 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ v 115 := h.g23.c3002
theorem i3003 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 113 := h.g23.c3003
theorem i3004 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 63 ∨ v 2 := h.g23.c3004
theorem i3005 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 88 ∨ v 4 := h.g23.c3005
theorem i3006 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 89 ∨ v 14 := h.g23.c3006
theorem i3007 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 90 ∨ v 20 := h.g23.c3007
theorem i3008 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 91 ∨ v 26 := h.g23.c3008
theorem i3009 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 92 ∨ v 32 := h.g23.c3009
theorem i3010 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ ¬ v 93 ∨ v 38 := h.g23.c3010
theorem i3011 (v : Nat → Prop) (h : Inputs v) : ¬ v 466 ∨ v 310 := h.g23.c3011
theorem i3012 (v : Nat → Prop) (h : Inputs v) : ¬ v 466 ∨ ¬ v 308 := h.g23.c3012
theorem i3019 (v : Nat → Prop) (h : Inputs v) : ¬ v 466 ∨ ¬ v 49 ∨ v 38 := h.g23.c3019
theorem i3020 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 462 ∨ v 463 ∨ v 464 ∨ v 465 ∨ v 466 := h.g23.c3020
theorem i3021 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ v 97 := h.g23.c3021
theorem i3030 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ v 103 := h.g23.c3030
theorem i3031 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 102 := h.g23.c3031
theorem i3039 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ v 109 := h.g23.c3039
theorem i3040 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 108 := h.g23.c3040
theorem i3041 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 62 ∨ v 5 := h.g23.c3041
theorem i3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 81 ∨ v 6 := h.g23.c3042
theorem i3043 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 82 ∨ v 15 := h.g23.c3043
theorem i3044 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 83 ∨ v 21 := h.g23.c3044
theorem i3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 84 ∨ v 27 := h.g23.c3045
theorem i3046 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 85 ∨ v 33 := h.g23.c3046
theorem i3047 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 86 ∨ v 39 := h.g23.c3047
theorem i3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ v 115 := h.g23.c3048
theorem i3049 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 114 := h.g23.c3049
theorem i3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 63 ∨ v 5 := h.g23.c3050
theorem i3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 88 ∨ v 6 := h.g23.c3051
theorem i3052 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 89 ∨ v 15 := h.g23.c3052
theorem i3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 90 ∨ v 21 := h.g23.c3053
theorem i3054 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 91 ∨ v 27 := h.g23.c3054
theorem i3055 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 92 ∨ v 33 := h.g23.c3055
theorem i3056 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ ¬ v 93 ∨ v 39 := h.g23.c3056
theorem i3057 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ v 310 := h.g23.c3057
theorem i3058 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ ¬ v 309 := h.g23.c3058
theorem i3065 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ ¬ v 49 ∨ v 39 := h.g23.c3065
theorem i3066 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 467 ∨ v 468 ∨ v 469 ∨ v 470 ∨ v 471 := h.g23.c3066
theorem i3067 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ v 97 := h.g23.c3067
theorem i3076 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ v 103 := h.g23.c3076
theorem i3077 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 104 := h.g23.c3077
theorem i3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ v 109 := h.g23.c3085
theorem i3086 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 110 := h.g23.c3086
theorem i3087 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 62 ∨ v 9 := h.g23.c3087
theorem i3088 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 81 ∨ v 10 := h.g23.c3088
theorem i3089 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 82 ∨ v 17 := h.g23.c3089
theorem i3090 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 83 ∨ v 23 := h.g23.c3090
theorem i3091 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 84 ∨ v 29 := h.g23.c3091
theorem i3092 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 85 ∨ v 35 := h.g23.c3092
theorem i3093 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 86 ∨ v 41 := h.g23.c3093
theorem i3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 115 := h.g23.c3094
theorem i3095 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 116 := h.g24.c3095
theorem i3096 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 63 ∨ v 9 := h.g24.c3096
theorem i3097 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 88 ∨ v 10 := h.g24.c3097
theorem i3098 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 89 ∨ v 17 := h.g24.c3098
theorem i3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 90 ∨ v 23 := h.g24.c3099
theorem i3100 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 91 ∨ v 29 := h.g24.c3100
theorem i3101 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 92 ∨ v 35 := h.g24.c3101
theorem i3102 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ ¬ v 93 ∨ v 41 := h.g24.c3102
theorem i3103 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 310 := h.g24.c3103
theorem i3104 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 311 := h.g24.c3104
theorem i3111 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 49 ∨ v 41 := h.g24.c3111
theorem i3112 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 472 ∨ v 473 ∨ v 474 ∨ v 475 ∨ v 476 := h.g24.c3112
theorem i3113 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 97 := h.g24.c3113
theorem i3123 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 105 := h.g24.c3123
theorem i3131 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ v 109 := h.g24.c3131
theorem i3132 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 111 := h.g24.c3132
theorem i3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 82 ∨ v 18 := h.g24.c3135
theorem i3136 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 83 ∨ v 24 := h.g24.c3136
theorem i3137 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 84 ∨ v 30 := h.g24.c3137
theorem i3138 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 85 ∨ v 36 := h.g24.c3138
theorem i3139 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 86 ∨ v 42 := h.g24.c3139
theorem i3140 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ v 115 := h.g24.c3140
theorem i3141 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 117 := h.g24.c3141
theorem i3142 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 63 ∨ v 11 := h.g24.c3142
theorem i3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 88 ∨ v 12 := h.g24.c3143
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 89 ∨ v 18 := h.g24.c3144
theorem i3145 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 90 ∨ v 24 := h.g24.c3145
theorem i3146 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 91 ∨ v 30 := h.g24.c3146
theorem i3147 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 92 ∨ v 36 := h.g24.c3147
theorem i3148 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ ¬ v 93 ∨ v 42 := h.g24.c3148
theorem i3149 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ v 310 := h.g24.c3149
theorem i3150 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ ¬ v 312 := h.g24.c3150
theorem i3157 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ ¬ v 49 ∨ v 42 := h.g24.c3157
theorem i3158 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 477 ∨ v 478 ∨ v 479 ∨ v 480 ∨ v 481 := h.g24.c3158
theorem i3159 (v : Nat → Prop) (h : Inputs v) : v 482 ∨ v 483 ∨ v 484 ∨ v 485 ∨ v 486 := h.g24.c3159
theorem i3161 (v : Nat → Prop) (h : Inputs v) : v 487 ∨ v 488 ∨ v 489 ∨ v 490 := h.g24.c3161
theorem i3163 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ v 98 := h.g24.c3163
theorem i3165 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ v 104 := h.g24.c3165
theorem i3166 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ v 349 := h.g24.c3166
theorem i3167 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ v 110 := h.g24.c3167
theorem i3168 (v : Nat → Prop) (h : Inputs v) : ¬ v 490 ∨ v 350 := h.g24.c3168
theorem i3169 (v : Nat → Prop) (h : Inputs v) : ¬ v 490 ∨ v 116 := h.g24.c3169
theorem i3170 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ v 98 := h.g24.c3170
theorem i3177 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ v 104 := h.g24.c3177
theorem i3179 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 79 ∨ v 25 := h.g24.c3179
theorem i3180 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 101 ∨ v 26 := h.g24.c3180
theorem i3181 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 102 ∨ v 27 := h.g24.c3181
theorem i3182 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 103 ∨ v 28 := h.g24.c3182
theorem i3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 105 ∨ v 30 := h.g24.c3183
theorem i3184 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ v 110 := h.g24.c3184
theorem i3185 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 84 := h.g24.c3185
theorem i3186 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 80 ∨ v 25 := h.g24.c3186
theorem i3187 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 107 ∨ v 26 := h.g24.c3187
theorem i3188 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 108 ∨ v 27 := h.g24.c3188
theorem i3189 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 109 ∨ v 28 := h.g24.c3189
theorem i3190 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 111 ∨ v 30 := h.g24.c3190
theorem i3191 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ v 116 := h.g24.c3191
theorem i3192 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ ¬ v 91 := h.g24.c3192
theorem i3193 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ ¬ v 87 ∨ v 25 := h.g24.c3193
theorem i3194 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ ¬ v 113 ∨ v 26 := h.g24.c3194
theorem i3195 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ ¬ v 114 ∨ v 27 := h.g24.c3195
theorem i3196 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ ¬ v 115 ∨ v 28 := h.g24.c3196
theorem i3197 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ ¬ v 117 ∨ v 30 := h.g24.c3197
theorem i3198 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ v 311 := h.g24.c3198
theorem i3200 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 307 ∨ v 25 := h.g24.c3200
theorem i3201 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 308 ∨ v 26 := h.g24.c3201
theorem i3202 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 309 ∨ v 27 := h.g24.c3202
theorem i3203 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 310 ∨ v 28 := h.g24.c3203
theorem i3204 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 312 ∨ v 30 := h.g24.c3204
theorem i3205 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ v 98 := h.g24.c3205
theorem i3214 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ v 104 := h.g24.c3214
theorem i3215 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 79 := h.g24.c3215
theorem i3223 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ v 110 := h.g24.c3223
theorem i3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 80 := h.g24.c3224
theorem i3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 62 ∨ v 1 := h.g24.c3225
theorem i3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 81 ∨ v 3 := h.g24.c3226
theorem i3227 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 82 ∨ v 13 := h.g24.c3227
theorem i3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 83 ∨ v 19 := h.g24.c3228
theorem i3229 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 84 ∨ v 25 := h.g24.c3229
theorem i3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 85 ∨ v 31 := h.g24.c3230
theorem i3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 86 ∨ v 37 := h.g25.c3231
theorem i3232 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ v 116 := h.g25.c3232
theorem i3233 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 87 := h.g25.c3233
theorem i3234 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 63 ∨ v 1 := h.g25.c3234
theorem i3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 88 ∨ v 3 := h.g25.c3235
theorem i3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 89 ∨ v 13 := h.g25.c3236
theorem i3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 90 ∨ v 19 := h.g25.c3237
theorem i3238 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 91 ∨ v 25 := h.g25.c3238
theorem i3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 92 ∨ v 31 := h.g25.c3239
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 93 ∨ v 37 := h.g25.c3240
theorem i3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 495 ∨ v 311 := h.g25.c3241
theorem i3242 (v : Nat → Prop) (h : Inputs v) : ¬ v 495 ∨ ¬ v 307 := h.g25.c3242
theorem i3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 495 ∨ ¬ v 49 ∨ v 37 := h.g25.c3249
theorem i3250 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494 ∨ v 495 := h.g25.c3250
theorem i3251 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ v 98 := h.g25.c3251
theorem i3260 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ v 104 := h.g25.c3260
theorem i3261 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 101 := h.g25.c3261
theorem i3269 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ v 110 := h.g25.c3269
theorem i3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 107 := h.g25.c3270
theorem i3271 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 62 ∨ v 2 := h.g25.c3271
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 81 ∨ v 4 := h.g25.c3272
theorem i3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 83 ∨ v 20 := h.g25.c3274
theorem i3275 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 84 ∨ v 26 := h.g25.c3275
theorem i3276 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 85 ∨ v 32 := h.g25.c3276
theorem i3277 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 86 ∨ v 38 := h.g25.c3277
theorem i3278 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ v 116 := h.g25.c3278
theorem i3279 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 113 := h.g25.c3279
theorem i3280 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 63 ∨ v 2 := h.g25.c3280
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 88 ∨ v 4 := h.g25.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 89 ∨ v 14 := h.g25.c3282
theorem i3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 90 ∨ v 20 := h.g25.c3283
theorem i3284 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 91 ∨ v 26 := h.g25.c3284
theorem i3285 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 92 ∨ v 32 := h.g25.c3285
theorem i3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 93 ∨ v 38 := h.g25.c3286
theorem i3287 (v : Nat → Prop) (h : Inputs v) : ¬ v 500 ∨ v 311 := h.g25.c3287
theorem i3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 500 ∨ ¬ v 308 := h.g25.c3288
theorem i3295 (v : Nat → Prop) (h : Inputs v) : ¬ v 500 ∨ ¬ v 49 ∨ v 38 := h.g25.c3295
theorem i3296 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 496 ∨ v 497 ∨ v 498 ∨ v 499 ∨ v 500 := h.g25.c3296
theorem i3297 (v : Nat → Prop) (h : Inputs v) : ¬ v 501 ∨ v 98 := h.g25.c3297
theorem i3307 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ ¬ v 102 := h.g25.c3307
theorem i3315 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ v 110 := h.g25.c3315
theorem i3316 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 108 := h.g25.c3316
theorem i3317 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 62 ∨ v 5 := h.g25.c3317
theorem i3319 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 82 ∨ v 15 := h.g25.c3319
theorem i3320 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 83 ∨ v 21 := h.g25.c3320
theorem i3321 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 84 ∨ v 27 := h.g25.c3321
theorem i3323 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 86 ∨ v 39 := h.g25.c3323
theorem i3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ v 116 := h.g25.c3324
theorem i3325 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 114 := h.g25.c3325
theorem i3326 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 63 ∨ v 5 := h.g25.c3326
theorem i3328 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 89 ∨ v 15 := h.g25.c3328
theorem i3329 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 90 ∨ v 21 := h.g25.c3329
theorem i3330 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 91 ∨ v 27 := h.g25.c3330
theorem i3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 92 ∨ v 33 := h.g25.c3331
theorem i3332 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 93 ∨ v 39 := h.g25.c3332
theorem i3333 (v : Nat → Prop) (h : Inputs v) : ¬ v 505 ∨ v 311 := h.g25.c3333
theorem i3334 (v : Nat → Prop) (h : Inputs v) : ¬ v 505 ∨ ¬ v 309 := h.g25.c3334
theorem i3341 (v : Nat → Prop) (h : Inputs v) : ¬ v 505 ∨ ¬ v 49 ∨ v 39 := h.g25.c3341
theorem i3342 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 501 ∨ v 502 ∨ v 503 ∨ v 504 ∨ v 505 := h.g25.c3342
theorem i3343 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ v 98 := h.g25.c3343
theorem i3352 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 104 := h.g25.c3352
theorem i3353 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 103 := h.g25.c3353
theorem i3361 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 110 := h.g25.c3361
theorem i3362 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 109 := h.g25.c3362
theorem i3363 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 62 ∨ v 7 := h.g25.c3363
theorem i3364 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 81 ∨ v 8 := h.g25.c3364
theorem i3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 82 ∨ v 16 := h.g25.c3365
theorem i3366 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 83 ∨ v 22 := h.g25.c3366
theorem i3367 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 84 ∨ v 28 := h.g25.c3367
theorem i3368 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 85 ∨ v 34 := h.g25.c3368
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 86 ∨ v 40 := h.g25.c3369
theorem i3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 116 := h.g25.c3370
theorem i3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 115 := h.g25.c3371
theorem i3372 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 63 ∨ v 7 := h.g25.c3372
theorem i3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 88 ∨ v 8 := h.g25.c3373
theorem i3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 90 ∨ v 22 := h.g25.c3375
theorem i3376 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 91 ∨ v 28 := h.g25.c3376
theorem i3377 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 92 ∨ v 34 := h.g25.c3377
theorem i3378 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 93 ∨ v 40 := h.g25.c3378
theorem i3379 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ v 311 := h.g25.c3379
theorem i3380 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ ¬ v 310 := h.g26.c3380
theorem i3387 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ ¬ v 49 ∨ v 40 := h.g26.c3387
theorem i3388 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 506 ∨ v 507 ∨ v 508 ∨ v 509 ∨ v 510 := h.g26.c3388
theorem i3389 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ v 98 := h.g26.c3389
theorem i3398 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ v 104 := h.g26.c3398
theorem i3399 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 105 := h.g26.c3399
theorem i3407 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ v 110 := h.g26.c3407
theorem i3408 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 111 := h.g26.c3408
theorem i3411 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 82 ∨ v 18 := h.g26.c3411
theorem i3412 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 83 ∨ v 24 := h.g26.c3412
theorem i3413 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 84 ∨ v 30 := h.g26.c3413
theorem i3414 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 85 ∨ v 36 := h.g26.c3414
theorem i3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 86 ∨ v 42 := h.g26.c3415
theorem i3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ v 116 := h.g26.c3416
theorem i3417 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 117 := h.g26.c3417
theorem i3420 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 89 ∨ v 18 := h.g26.c3420
theorem i3421 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 90 ∨ v 24 := h.g26.c3421
theorem i3423 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 92 ∨ v 36 := h.g26.c3423
theorem i3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 93 ∨ v 42 := h.g26.c3424
theorem i3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 515 ∨ v 311 := h.g26.c3425
theorem i3426 (v : Nat → Prop) (h : Inputs v) : ¬ v 515 ∨ ¬ v 312 := h.g26.c3426
theorem i3433 (v : Nat → Prop) (h : Inputs v) : ¬ v 515 ∨ ¬ v 49 ∨ v 42 := h.g26.c3433
theorem i3434 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 511 ∨ v 512 ∨ v 513 ∨ v 514 ∨ v 515 := h.g26.c3434
theorem i3435 (v : Nat → Prop) (h : Inputs v) : v 516 ∨ v 517 ∨ v 518 ∨ v 519 ∨ v 520 := h.g26.c3435
theorem i3437 (v : Nat → Prop) (h : Inputs v) : v 521 ∨ v 522 ∨ v 523 ∨ v 524 := h.g26.c3437
theorem i3439 (v : Nat → Prop) (h : Inputs v) : ¬ v 521 ∨ v 99 := h.g26.c3439
theorem i3441 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ v 105 := h.g26.c3441
theorem i3442 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ v 349 := h.g26.c3442
theorem i3443 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ v 111 := h.g26.c3443
theorem i3444 (v : Nat → Prop) (h : Inputs v) : ¬ v 524 ∨ v 350 := h.g26.c3444
theorem i3445 (v : Nat → Prop) (h : Inputs v) : ¬ v 524 ∨ v 117 := h.g26.c3445
theorem i3446 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ v 99 := h.g26.c3446
theorem i3453 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ v 105 := h.g26.c3453
theorem i3455 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 79 ∨ v 31 := h.g26.c3455
theorem i3456 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 101 ∨ v 32 := h.g26.c3456
theorem i3457 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 102 ∨ v 33 := h.g26.c3457
theorem i3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 103 ∨ v 34 := h.g26.c3458
theorem i3459 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 104 ∨ v 35 := h.g26.c3459
theorem i3460 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ v 111 := h.g26.c3460
theorem i3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 85 := h.g26.c3461
theorem i3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 80 ∨ v 31 := h.g26.c3462
theorem i3463 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 107 ∨ v 32 := h.g26.c3463
theorem i3464 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 108 ∨ v 33 := h.g26.c3464
theorem i3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 109 ∨ v 34 := h.g26.c3465
theorem i3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 110 ∨ v 35 := h.g26.c3466
theorem i3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ v 117 := h.g26.c3467
theorem i3468 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 92 := h.g26.c3468
theorem i3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 87 ∨ v 31 := h.g26.c3469
theorem i3470 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 113 ∨ v 32 := h.g26.c3470
theorem i3471 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 114 ∨ v 33 := h.g26.c3471
theorem i3472 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 115 ∨ v 34 := h.g26.c3472
theorem i3473 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 116 ∨ v 35 := h.g26.c3473
theorem i3474 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ v 312 := h.g26.c3474
theorem i3476 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ ¬ v 307 ∨ v 31 := h.g26.c3476
theorem i3477 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ ¬ v 308 ∨ v 32 := h.g26.c3477
theorem i3478 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ ¬ v 309 ∨ v 33 := h.g26.c3478
theorem i3479 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ ¬ v 310 ∨ v 34 := h.g26.c3479
theorem i3480 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ ¬ v 311 ∨ v 35 := h.g26.c3480
theorem i3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 525 ∨ v 99 := h.g26.c3481
theorem i3490 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ v 105 := h.g26.c3490
theorem i3491 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 79 := h.g26.c3491
theorem i3499 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ v 111 := h.g26.c3499
theorem i3500 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 80 := h.g26.c3500
theorem i3501 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 62 ∨ v 1 := h.g26.c3501
theorem i3502 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 81 ∨ v 3 := h.g26.c3502
theorem i3503 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 82 ∨ v 13 := h.g26.c3503
theorem i3504 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 83 ∨ v 19 := h.g26.c3504
theorem i3505 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 84 ∨ v 25 := h.g26.c3505
theorem i3506 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 85 ∨ v 31 := h.g26.c3506
theorem i3507 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 86 ∨ v 37 := h.g26.c3507
theorem i3508 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ v 117 := h.g26.c3508
theorem i3509 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 87 := h.g26.c3509
theorem i3510 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 63 ∨ v 1 := h.g26.c3510
theorem i3511 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 88 ∨ v 3 := h.g26.c3511
theorem i3512 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 89 ∨ v 13 := h.g26.c3512
theorem i3513 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 90 ∨ v 19 := h.g26.c3513
theorem i3514 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 91 ∨ v 25 := h.g26.c3514
theorem i3515 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 92 ∨ v 31 := h.g26.c3515
theorem i3516 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 93 ∨ v 37 := h.g26.c3516
theorem i3517 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ v 312 := h.g26.c3517
theorem i3518 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ ¬ v 307 := h.g27.c3518
theorem i3525 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ ¬ v 49 ∨ v 37 := h.g27.c3525
theorem i3526 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 528 ∨ v 529 := h.g27.c3526
theorem i3527 (v : Nat → Prop) (h : Inputs v) : ¬ v 530 ∨ v 99 := h.g27.c3527
theorem i3537 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 101 := h.g27.c3537
theorem i3545 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ v 111 := h.g27.c3545
theorem i3546 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 107 := h.g27.c3546
theorem i3547 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 62 ∨ v 2 := h.g27.c3547
theorem i3548 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 81 ∨ v 4 := h.g27.c3548
theorem i3549 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 82 ∨ v 14 := h.g27.c3549
theorem i3550 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 83 ∨ v 20 := h.g27.c3550
theorem i3552 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 85 ∨ v 32 := h.g27.c3552
theorem i3553 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 86 ∨ v 38 := h.g27.c3553
theorem i3554 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ v 117 := h.g27.c3554
theorem i3555 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 113 := h.g27.c3555
theorem i3556 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 63 ∨ v 2 := h.g27.c3556
theorem i3557 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 88 ∨ v 4 := h.g27.c3557
theorem i3558 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 89 ∨ v 14 := h.g27.c3558
theorem i3559 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 90 ∨ v 20 := h.g27.c3559
theorem i3560 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 91 ∨ v 26 := h.g27.c3560
theorem i3561 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 92 ∨ v 32 := h.g27.c3561
theorem i3562 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 93 ∨ v 38 := h.g27.c3562
theorem i3563 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ v 312 := h.g27.c3563
theorem i3564 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 308 := h.g27.c3564
theorem i3571 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 49 ∨ v 38 := h.g27.c3571
theorem i3572 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 530 ∨ v 531 ∨ v 532 ∨ v 533 ∨ v 534 := h.g27.c3572
theorem i3573 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ v 99 := h.g27.c3573
theorem i3582 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ v 105 := h.g27.c3582
theorem i3583 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 102 := h.g27.c3583
theorem i3591 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ v 111 := h.g27.c3591
theorem i3592 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 108 := h.g27.c3592
theorem i3593 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 62 ∨ v 5 := h.g27.c3593
theorem i3594 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 81 ∨ v 6 := h.g27.c3594
theorem i3595 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 82 ∨ v 15 := h.g27.c3595
theorem i3596 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 83 ∨ v 21 := h.g27.c3596
theorem i3598 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 85 ∨ v 33 := h.g27.c3598
theorem i3599 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 86 ∨ v 39 := h.g27.c3599
theorem i3600 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ v 117 := h.g27.c3600
theorem i3601 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 114 := h.g27.c3601
theorem i3602 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 63 ∨ v 5 := h.g27.c3602
theorem i3603 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 88 ∨ v 6 := h.g27.c3603
theorem i3604 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 89 ∨ v 15 := h.g27.c3604
theorem i3606 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 91 ∨ v 27 := h.g27.c3606
theorem i3607 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 92 ∨ v 33 := h.g27.c3607
theorem i3608 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 93 ∨ v 39 := h.g27.c3608
theorem i3609 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 312 := h.g27.c3609
theorem i3610 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ ¬ v 309 := h.g27.c3610
theorem i3617 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ ¬ v 49 ∨ v 39 := h.g27.c3617
theorem i3618 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 535 ∨ v 536 ∨ v 537 ∨ v 538 ∨ v 539 := h.g27.c3618
theorem i3619 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 99 := h.g27.c3619
theorem i3628 (v : Nat → Prop) (h : Inputs v) : ¬ v 541 ∨ v 105 := h.g27.c3628
theorem i3629 (v : Nat → Prop) (h : Inputs v) : ¬ v 541 ∨ ¬ v 103 := h.g27.c3629
theorem i3637 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ v 111 := h.g27.c3637
theorem i3638 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 109 := h.g27.c3638
theorem i3639 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 62 ∨ v 7 := h.g27.c3639
theorem i3642 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 83 ∨ v 22 := h.g27.c3642
theorem i3643 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 84 ∨ v 28 := h.g27.c3643
theorem i3644 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 85 ∨ v 34 := h.g27.c3644
theorem i3645 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 86 ∨ v 40 := h.g27.c3645
theorem i3646 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ v 117 := h.g27.c3646
theorem i3647 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 115 := h.g27.c3647
theorem i3648 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 63 ∨ v 7 := h.g27.c3648
theorem i3649 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 88 ∨ v 8 := h.g27.c3649
theorem i3650 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 89 ∨ v 16 := h.g27.c3650
theorem i3651 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 90 ∨ v 22 := h.g27.c3651
theorem i3652 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 91 ∨ v 28 := h.g27.c3652
theorem i3653 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 92 ∨ v 34 := h.g27.c3653
theorem i3654 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 93 ∨ v 40 := h.g27.c3654
theorem i3655 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 312 := h.g27.c3655
theorem i3656 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 310 := h.g27.c3656
theorem i3663 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 49 ∨ v 40 := h.g27.c3663
theorem i3664 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 540 ∨ v 541 ∨ v 542 ∨ v 543 ∨ v 544 := h.g27.c3664
theorem i3665 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ v 99 := h.g27.c3665
theorem i3675 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 104 := h.g27.c3675
theorem i3683 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 111 := h.g27.c3683
theorem i3684 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 110 := h.g27.c3684
theorem i3685 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 62 ∨ v 9 := h.g27.c3685
theorem i3686 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 81 ∨ v 10 := h.g27.c3686
theorem i3687 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 82 ∨ v 17 := h.g27.c3687
theorem i3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 83 ∨ v 23 := h.g27.c3688
theorem i3689 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 84 ∨ v 29 := h.g28.c3689
theorem i3690 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 85 ∨ v 35 := h.g28.c3690
theorem i3691 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 86 ∨ v 41 := h.g28.c3691
theorem i3692 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 117 := h.g28.c3692
theorem i3693 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 116 := h.g28.c3693
theorem i3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 63 ∨ v 9 := h.g28.c3694
theorem i3695 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 88 ∨ v 10 := h.g28.c3695
theorem i3696 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 89 ∨ v 17 := h.g28.c3696
theorem i3697 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 90 ∨ v 23 := h.g28.c3697
theorem i3698 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 91 ∨ v 29 := h.g28.c3698
theorem i3699 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 92 ∨ v 35 := h.g28.c3699
theorem i3700 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 93 ∨ v 41 := h.g28.c3700
theorem i3701 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ v 312 := h.g28.c3701
theorem i3702 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 311 := h.g28.c3702
theorem i3709 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 49 ∨ v 41 := h.g28.c3709
theorem i3710 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 545 ∨ v 546 ∨ v 547 ∨ v 548 ∨ v 549 := h.g28.c3710
theorem i3725 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 62 := h.g28.c3725
theorem i3726 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 81 := h.g28.c3726
theorem i3727 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 82 := h.g28.c3727
theorem i3728 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 83 := h.g28.c3728
theorem i3729 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 84 := h.g28.c3729
theorem i3730 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 85 := h.g28.c3730
theorem i3731 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 86 := h.g28.c3731
theorem i3732 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 63 := h.g28.c3732
theorem i3733 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 88 := h.g28.c3733
theorem i3734 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 89 := h.g28.c3734
theorem i3735 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 90 := h.g28.c3735
theorem i3736 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 91 := h.g28.c3736
theorem i3737 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 92 := h.g28.c3737
theorem i3738 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 93 := h.g28.c3738
end Cached8101.AX1Trace
