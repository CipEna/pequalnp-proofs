import PEqualNP.Defs

namespace Cached8101.RX610Trace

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

theorem u12x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => rest))))))))))))))))))))))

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

theorem u13x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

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

theorem u14x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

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

theorem u15x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => rest))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (n16 rest)))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p17 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => rest))))))))))))))))))))))))))))))))))

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n18 : ¬ p18) : p17 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p19 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => rest))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (n20 rest)))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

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

theorem u26x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (n26 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u35x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (False.elim (n34 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u36x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (False.elim (n35 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u36x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (False.elim (n35 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u37x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (False.elim (n36 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u37x37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (Or.elim rest n29 (fun rest => (Or.elim rest n30 (fun rest => (Or.elim rest n31 (fun rest => (Or.elim rest n32 (fun rest => (Or.elim rest n33 (fun rest => (Or.elim rest n34 (fun rest => (Or.elim rest n35 (fun rest => (n36 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u38x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (False.elim (n37 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u40x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (False.elim (n39 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u41x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) (n40 : ¬ p40) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (Or.elim rest (fun x => False.elim (n39 x)) (fun rest => (False.elim (n40 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c40 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6
  c46 : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 6
  c56 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 6
  c58 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 8
  c86 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13
  c87 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14
  c90 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14
  c96 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14
  c126 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14
  c146 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21
  c147 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 22
  c150 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 22
  c151 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 23
  c166 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22
  c186 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22
  c212 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29
  c213 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 30
  c220 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 30
  c221 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 31
  c230 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30
  c233 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 31
  c250 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30
  c323 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 39
  c324 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 40
  c329 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 39
  c330 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 40
  c351 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44
  c352 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45
  c354 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 47
  c356 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45
  c359 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 48
  c361 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 47
  c362 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 48
  c365 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 48
  c366 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45
  c372 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48
  c377 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47
  c378 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c386 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45
  c389 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 48
  c391 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47
  c392 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48
  c397 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47
  c398 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c401 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48
  c408 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c411 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48
  c414 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48
  c518 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 12
  c521 : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 15
  c523 : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 13
  c524 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 14
  c527 : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 14
  c541 : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 20
  c542 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 21
  c544 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 23
  c545 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 24
  c551 : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21
  c552 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 22
  c555 : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 22
  c568 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 26 ∨ ¬ v 27
  c570 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 29
  c573 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 32
  c575 : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 29
  c576 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 30
  c583 : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 30
  c596 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 34 ∨ ¬ v 35
  c597 : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 34 ∨ ¬ v 36
  c601 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 34 ∨ ¬ v 40
  c608 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38
  c624 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 42 ∨ ¬ v 43
  c625 : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 42 ∨ ¬ v 44
  c626 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 42 ∨ ¬ v 45
  c629 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 42 ∨ ¬ v 48
  c630 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ ¬ v 44
  c631 : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45
  c635 : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45
  c638 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 44 ∨ ¬ v 48
  c663 : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 52 ∨ ¬ v 53
  c664 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 52 ∨ ¬ v 54

structure Input1 (v : Nat → Prop) : Prop where
  c667 : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 53 ∨ ¬ v 54
  c680 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 59
  c682 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 61
  c683 : ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 62
  c685 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 58 ∨ ¬ v 64
  c686 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 59 ∨ ¬ v 60
  c688 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 59 ∨ ¬ v 62
  c689 : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 59 ∨ ¬ v 63
  c690 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 59 ∨ ¬ v 64
  c698 : ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 63
  c699 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 62 ∨ ¬ v 64
  c708 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 66 ∨ ¬ v 67
  c709 : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 66 ∨ ¬ v 68
  c710 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 66 ∨ ¬ v 69
  c712 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 71
  c713 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 66 ∨ ¬ v 72
  c714 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 67 ∨ ¬ v 68
  c715 : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 67 ∨ ¬ v 69
  c718 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 67 ∨ ¬ v 72
  c719 : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 68 ∨ ¬ v 69
  c721 : ¬ v 4 ∨ ¬ v 7 ∨ ¬ v 68 ∨ ¬ v 71
  c722 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 68 ∨ ¬ v 72
  c725 : ¬ v 5 ∨ ¬ v 8 ∨ ¬ v 69 ∨ ¬ v 72
  c731 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 20
  c732 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 21
  c734 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 23
  c748 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 22
  c750 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 24
  c751 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 21 ∨ ¬ v 22
  c758 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 27
  c763 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 32
  c771 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 29
  c772 : ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 30
  c774 : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 32
  c781 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 32
  c787 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36
  c789 : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 38
  c791 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 40
  c802 : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 35 ∨ ¬ v 40
  c806 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 40
  c810 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 39
  c811 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40
  c814 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 43
  c815 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 44
  c816 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 45
  c818 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 41 ∨ ¬ v 47
  c819 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 48
  c829 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 47
  c830 : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 48
  c831 : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 45
  c836 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 45 ∨ ¬ v 47
  c837 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 45 ∨ ¬ v 48
  c863 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 54
  c870 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 59
  c872 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 61
  c873 : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 57 ∨ ¬ v 62
  c875 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 57 ∨ ¬ v 64
  c882 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 60
  c884 : ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 59 ∨ ¬ v 62
  c885 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 59 ∨ ¬ v 63
  c886 : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 59 ∨ ¬ v 64
  c891 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 61 ∨ ¬ v 62
  c892 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 61 ∨ ¬ v 63
  c893 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 61 ∨ ¬ v 64
  c894 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 62 ∨ ¬ v 63
  c895 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 62 ∨ ¬ v 64
  c898 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 65 ∨ ¬ v 67
  c899 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 65 ∨ ¬ v 68
  c900 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 65 ∨ ¬ v 69
  c901 : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 65 ∨ ¬ v 70
  c902 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 65 ∨ ¬ v 71
  c903 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 65 ∨ ¬ v 72
  c910 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 67 ∨ ¬ v 68
  c911 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 67 ∨ ¬ v 69
  c913 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 67 ∨ ¬ v 71
  c914 : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 67 ∨ ¬ v 72
  c915 : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 68 ∨ ¬ v 69
  c917 : ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 68 ∨ ¬ v 71
  c918 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 68 ∨ ¬ v 72
  c921 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 72

structure Input2 (v : Nat → Prop) : Prop where
  c925 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 26
  c928 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 29
  c929 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 30
  c931 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 32
  c934 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 29
  c935 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 30
  c947 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 30
  c953 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 34
  c955 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 36
  c957 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 38
  c959 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 40
  c961 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 36
  c965 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 40
  c972 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 38
  c973 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 39
  c974 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 40
  c978 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 39
  c979 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40
  c981 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42
  c984 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 45
  c989 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 42 ∨ ¬ v 44
  c990 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 42 ∨ ¬ v 45
  c993 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 42 ∨ ¬ v 48
  c999 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45
  c1002 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 48
  c1004 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 45 ∨ ¬ v 47
  c1027 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 52 ∨ ¬ v 53
  c1028 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 52 ∨ ¬ v 54
  c1030 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 52 ∨ ¬ v 56
  c1031 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 53 ∨ ¬ v 54
  c1033 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 53 ∨ ¬ v 56
  c1035 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 54 ∨ ¬ v 56
  c1037 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 58
  c1041 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 57 ∨ ¬ v 62
  c1045 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60
  c1047 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 58 ∨ ¬ v 62
  c1048 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 63
  c1049 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 58 ∨ ¬ v 64
  c1055 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 60 ∨ ¬ v 61
  c1056 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 60 ∨ ¬ v 62
  c1059 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 61 ∨ ¬ v 62
  c1060 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 61 ∨ ¬ v 63
  c1062 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 62 ∨ ¬ v 63
  c1065 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 65 ∨ ¬ v 66
  c1067 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 65 ∨ ¬ v 68
  c1068 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 65 ∨ ¬ v 69
  c1073 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 66 ∨ ¬ v 68
  c1074 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 66 ∨ ¬ v 69
  c1076 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 66 ∨ ¬ v 71
  c1077 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 66 ∨ ¬ v 72
  c1083 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 69
  c1085 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 68 ∨ ¬ v 71
  c1086 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 68 ∨ ¬ v 72
  c1087 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 69 ∨ ¬ v 70
  c1093 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 34
  c1094 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 35
  c1097 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 38
  c1100 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 35
  c1103 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 38
  c1104 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 39
  c1108 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 38
  c1109 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 39
  c1110 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 40
  c1118 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 39
  c1119 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 40
  c1124 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 45
  c1130 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 45
  c1132 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 42 ∨ ¬ v 47
  c1135 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 45
  c1144 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 47
  c1145 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 48
  c1163 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 51 ∨ ¬ v 53
  c1164 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 51 ∨ ¬ v 54
  c1166 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 51 ∨ ¬ v 56
  c1171 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 53 ∨ ¬ v 54
  c1172 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 53 ∨ ¬ v 55
  c1173 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 53 ∨ ¬ v 56
  c1174 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55
  c1175 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 54 ∨ ¬ v 56
  c1177 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 58

structure Input3 (v : Nat → Prop) : Prop where
  c1178 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 59
  c1181 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 57 ∨ ¬ v 62
  c1184 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 59
  c1187 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 58 ∨ ¬ v 62
  c1191 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 59 ∨ ¬ v 61
  c1192 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 59 ∨ ¬ v 62
  c1199 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 61 ∨ ¬ v 62
  c1205 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 65 ∨ ¬ v 66
  c1206 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 65 ∨ ¬ v 67
  c1208 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 65 ∨ ¬ v 69
  c1212 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 66 ∨ ¬ v 67
  c1214 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 66 ∨ ¬ v 69
  c1216 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 66 ∨ ¬ v 71
  c1217 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 66 ∨ ¬ v 72
  c1219 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 69
  c1221 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 67 ∨ ¬ v 71
  c1222 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 67 ∨ ¬ v 72
  c1227 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 69 ∨ ¬ v 70
  c1228 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 69 ∨ ¬ v 71
  c1229 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 69 ∨ ¬ v 72
  c1234 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 43
  c1235 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 44
  c1238 : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 47
  c1240 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 43
  c1241 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 44
  c1246 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 44
  c1254 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 48
  c1260 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 48
  c1280 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 52 ∨ ¬ v 54
  c1282 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 52 ∨ ¬ v 56
  c1286 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 54 ∨ ¬ v 55
  c1287 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 56
  c1293 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 57 ∨ ¬ v 62
  c1299 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 58 ∨ ¬ v 62
  c1301 : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 58 ∨ ¬ v 64
  c1302 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 59 ∨ ¬ v 60
  c1304 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 59 ∨ ¬ v 62
  c1308 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 60 ∨ ¬ v 62
  c1314 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 63
  c1315 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 62 ∨ ¬ v 64
  c1317 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 65 ∨ ¬ v 66
  c1319 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 65 ∨ ¬ v 68
  c1321 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 65 ∨ ¬ v 70
  c1323 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 65 ∨ ¬ v 72
  c1324 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 66 ∨ ¬ v 67
  c1325 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 66 ∨ ¬ v 68
  c1329 : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 66 ∨ ¬ v 72
  c1330 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 67 ∨ ¬ v 68
  c1334 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 67 ∨ ¬ v 72
  c1336 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 68 ∨ ¬ v 70
  c1337 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 68 ∨ ¬ v 71
  c1338 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 68 ∨ ¬ v 72
  c1342 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 70 ∨ ¬ v 71
  c1343 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 70 ∨ ¬ v 72
  c1358 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 52
  c1363 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 53
  c1366 : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 56
  c1368 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 55
  c1369 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 53 ∨ ¬ v 56
  c1373 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 57 ∨ ¬ v 58
  c1376 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 57 ∨ ¬ v 61
  c1379 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 57 ∨ ¬ v 64
  c1380 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 58 ∨ ¬ v 59
  c1381 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 58 ∨ ¬ v 60
  c1382 : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 58 ∨ ¬ v 61
  c1385 : ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 58 ∨ ¬ v 64
  c1386 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 59 ∨ ¬ v 60
  c1387 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 59 ∨ ¬ v 61
  c1390 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 59 ∨ ¬ v 64
  c1391 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 60 ∨ ¬ v 61
  c1393 : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 60 ∨ ¬ v 63
  c1396 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 61 ∨ ¬ v 63
  c1397 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 61 ∨ ¬ v 64
  c1401 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 65 ∨ ¬ v 66
  c1402 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 65 ∨ ¬ v 67
  c1404 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 65 ∨ ¬ v 69
  c1407 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 65 ∨ ¬ v 72
  c1408 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 66 ∨ ¬ v 67
  c1414 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 67 ∨ ¬ v 68
  c1415 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 67 ∨ ¬ v 69

structure Input4 (v : Nat → Prop) : Prop where
  c1418 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 67 ∨ ¬ v 72
  c1419 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 68 ∨ ¬ v 69
  c1424 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 69 ∨ ¬ v 71
  c1425 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 69 ∨ ¬ v 72
  c1451 : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 62
  c1453 : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 61 ∨ ¬ v 64
  c1454 : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63
  c1455 : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 62 ∨ ¬ v 64
  c1456 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 64
  c1470 : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 67 ∨ ¬ v 68
  c1471 : ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 69
  c1475 : ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 68 ∨ ¬ v 69
  c1477 : ¬ v 52 ∨ ¬ v 55 ∨ ¬ v 68 ∨ ¬ v 71
  c1478 : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 68 ∨ ¬ v 72
  c1479 : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 69 ∨ ¬ v 70
  c1481 : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 69 ∨ ¬ v 72
  c1483 : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 70 ∨ ¬ v 72
  c1484 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 71 ∨ ¬ v 72
  c1485 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 65 ∨ ¬ v 66
  c1490 : ¬ v 57 ∨ ¬ v 63 ∨ ¬ v 65 ∨ ¬ v 71
  c1491 : ¬ v 57 ∨ ¬ v 64 ∨ ¬ v 65 ∨ ¬ v 72
  c1492 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 66 ∨ ¬ v 67
  c1496 : ¬ v 58 ∨ ¬ v 63 ∨ ¬ v 66 ∨ ¬ v 71
  c1497 : ¬ v 58 ∨ ¬ v 64 ∨ ¬ v 66 ∨ ¬ v 72
  c1498 : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 67 ∨ ¬ v 68
  c1501 : ¬ v 59 ∨ ¬ v 63 ∨ ¬ v 67 ∨ ¬ v 71
  c1502 : ¬ v 59 ∨ ¬ v 64 ∨ ¬ v 67 ∨ ¬ v 72
  c1512 : ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 71 ∨ ¬ v 72
  c1513 : ¬ v 73 ∨ ¬ v 74
  c1514 : ¬ v 73 ∨ ¬ v 75
  c1515 : ¬ v 73 ∨ ¬ v 76
  c1516 : ¬ v 73 ∨ ¬ v 77
  c1517 : ¬ v 73 ∨ ¬ v 78
  c1518 : ¬ v 73 ∨ ¬ v 79
  c1519 : ¬ v 73 ∨ ¬ v 80
  c1520 : ¬ v 74 ∨ ¬ v 75
  c1521 : ¬ v 74 ∨ ¬ v 76
  c1522 : ¬ v 74 ∨ ¬ v 77
  c1523 : ¬ v 74 ∨ ¬ v 78
  c1524 : ¬ v 74 ∨ ¬ v 79
  c1525 : ¬ v 74 ∨ ¬ v 80
  c1526 : ¬ v 75 ∨ ¬ v 76
  c1527 : ¬ v 75 ∨ ¬ v 77
  c1528 : ¬ v 75 ∨ ¬ v 78
  c1529 : ¬ v 75 ∨ ¬ v 79
  c1530 : ¬ v 75 ∨ ¬ v 80
  c1531 : ¬ v 76 ∨ ¬ v 77
  c1532 : ¬ v 76 ∨ ¬ v 78
  c1533 : ¬ v 76 ∨ ¬ v 79
  c1534 : ¬ v 76 ∨ ¬ v 80
  c1535 : ¬ v 77 ∨ ¬ v 78
  c1536 : ¬ v 77 ∨ ¬ v 79
  c1537 : ¬ v 77 ∨ ¬ v 80
  c1539 : ¬ v 78 ∨ ¬ v 80
  c1540 : ¬ v 79 ∨ ¬ v 80
  c1541 : ¬ v 81 ∨ ¬ v 82
  c1542 : ¬ v 81 ∨ ¬ v 83
  c1543 : ¬ v 81 ∨ ¬ v 84
  c1544 : ¬ v 81 ∨ ¬ v 85
  c1545 : ¬ v 81 ∨ ¬ v 86
  c1546 : ¬ v 81 ∨ ¬ v 87
  c1547 : ¬ v 81 ∨ ¬ v 88
  c1548 : ¬ v 82 ∨ ¬ v 83
  c1549 : ¬ v 82 ∨ ¬ v 84
  c1550 : ¬ v 82 ∨ ¬ v 85
  c1551 : ¬ v 82 ∨ ¬ v 86
  c1552 : ¬ v 82 ∨ ¬ v 87
  c1553 : ¬ v 82 ∨ ¬ v 88
  c1554 : ¬ v 83 ∨ ¬ v 84
  c1555 : ¬ v 83 ∨ ¬ v 85
  c1556 : ¬ v 83 ∨ ¬ v 86
  c1557 : ¬ v 83 ∨ ¬ v 87
  c1558 : ¬ v 83 ∨ ¬ v 88
  c1559 : ¬ v 84 ∨ ¬ v 85
  c1560 : ¬ v 84 ∨ ¬ v 86
  c1561 : ¬ v 84 ∨ ¬ v 87
  c1562 : ¬ v 84 ∨ ¬ v 88
  c1563 : ¬ v 85 ∨ ¬ v 86
  c1564 : ¬ v 85 ∨ ¬ v 87
  c1565 : ¬ v 85 ∨ ¬ v 88

structure Input5 (v : Nat → Prop) : Prop where
  c1567 : ¬ v 86 ∨ ¬ v 88
  c1568 : ¬ v 87 ∨ ¬ v 88
  c1569 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 91
  c1570 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 92
  c1571 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 93
  c1572 : ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 92
  c1573 : ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 93
  c1574 : ¬ v 89 ∨ ¬ v 92 ∨ ¬ v 93
  c1580 : ¬ v 94 ∨ ¬ v 95 ∨ v 2
  c1581 : ¬ v 94 ∨ ¬ v 96 ∨ v 3
  c1582 : ¬ v 94 ∨ ¬ v 97 ∨ v 4
  c1587 : ¬ v 102 ∨ v 90
  c1588 : ¬ v 102 ∨ ¬ v 103 ∨ v 2
  c1589 : ¬ v 102 ∨ ¬ v 104 ∨ v 3
  c1590 : ¬ v 102 ∨ ¬ v 105 ∨ v 4
  c1591 : ¬ v 102 ∨ ¬ v 106 ∨ v 5
  c1592 : ¬ v 102 ∨ ¬ v 107 ∨ v 6
  c1595 : ¬ v 110 ∨ v 91
  c1596 : ¬ v 110 ∨ ¬ v 111 ∨ v 2
  c1597 : ¬ v 110 ∨ ¬ v 112 ∨ v 3
  c1598 : ¬ v 110 ∨ ¬ v 113 ∨ v 4
  c1599 : ¬ v 110 ∨ ¬ v 114 ∨ v 5
  c1600 : ¬ v 110 ∨ ¬ v 115 ∨ v 6
  c1603 : ¬ v 118 ∨ v 92
  c1611 : ¬ v 126 ∨ v 93
  c1619 : v 94 ∨ v 102 ∨ v 110 ∨ v 118 ∨ v 126
  c1621 : ¬ v 134 ∨ ¬ v 95
  c1622 : ¬ v 134 ∨ v 50
  c1623 : ¬ v 135 ∨ v 90
  c1624 : ¬ v 135 ∨ ¬ v 103
  c1625 : ¬ v 135 ∨ v 58
  c1626 : ¬ v 136 ∨ v 91
  c1627 : ¬ v 136 ∨ ¬ v 111
  c1628 : ¬ v 136 ∨ v 66
  c1629 : ¬ v 137 ∨ v 92
  c1631 : ¬ v 137 ∨ v 74
  c1632 : ¬ v 138 ∨ v 93
  c1633 : ¬ v 138 ∨ ¬ v 127
  c1634 : ¬ v 138 ∨ v 82
  c1635 : v 2 ∨ v 134 ∨ v 135 ∨ v 136 ∨ v 137 ∨ v 138
  c1636 : ¬ v 139 ∨ v 89
  c1637 : ¬ v 139 ∨ ¬ v 96
  c1638 : ¬ v 139 ∨ v 51
  c1639 : ¬ v 140 ∨ v 90
  c1640 : ¬ v 140 ∨ ¬ v 104
  c1641 : ¬ v 140 ∨ v 59
  c1642 : ¬ v 141 ∨ v 91
  c1643 : ¬ v 141 ∨ ¬ v 112
  c1644 : ¬ v 141 ∨ v 67
  c1645 : ¬ v 142 ∨ v 92
  c1646 : ¬ v 142 ∨ ¬ v 120
  c1647 : ¬ v 142 ∨ v 75
  c1648 : ¬ v 143 ∨ v 93
  c1650 : ¬ v 143 ∨ v 83
  c1651 : v 3 ∨ v 139 ∨ v 140 ∨ v 141 ∨ v 142 ∨ v 143
  c1652 : ¬ v 144 ∨ v 89
  c1653 : ¬ v 144 ∨ ¬ v 97
  c1654 : ¬ v 144 ∨ v 52
  c1655 : ¬ v 145 ∨ v 90
  c1656 : ¬ v 145 ∨ ¬ v 105
  c1657 : ¬ v 145 ∨ v 60
  c1658 : ¬ v 146 ∨ v 91
  c1659 : ¬ v 146 ∨ ¬ v 113
  c1660 : ¬ v 146 ∨ v 68
  c1661 : ¬ v 147 ∨ v 92
  c1663 : ¬ v 147 ∨ v 76
  c1664 : ¬ v 148 ∨ v 93
  c1666 : ¬ v 148 ∨ v 84
  c1667 : v 4 ∨ v 144 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148
  c1669 : ¬ v 149 ∨ ¬ v 98
  c1670 : ¬ v 149 ∨ v 53
  c1671 : ¬ v 150 ∨ v 90
  c1672 : ¬ v 150 ∨ ¬ v 106
  c1673 : ¬ v 150 ∨ v 61
  c1674 : ¬ v 151 ∨ v 91
  c1675 : ¬ v 151 ∨ ¬ v 114
  c1676 : ¬ v 151 ∨ v 69
  c1677 : ¬ v 152 ∨ v 92
  c1679 : ¬ v 152 ∨ v 77
  c1680 : ¬ v 153 ∨ v 93

structure Input6 (v : Nat → Prop) : Prop where
  c1682 : ¬ v 153 ∨ v 85
  c1683 : v 5 ∨ v 149 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153
  c1686 : ¬ v 154 ∨ v 54
  c1687 : ¬ v 155 ∨ v 90
  c1688 : ¬ v 155 ∨ ¬ v 107
  c1689 : ¬ v 155 ∨ v 62
  c1690 : ¬ v 156 ∨ v 91
  c1691 : ¬ v 156 ∨ ¬ v 115
  c1692 : ¬ v 156 ∨ v 70
  c1693 : ¬ v 157 ∨ v 92
  c1695 : ¬ v 157 ∨ v 78
  c1696 : ¬ v 158 ∨ v 93
  c1698 : ¬ v 158 ∨ v 86
  c1699 : v 6 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158
  c1702 : ¬ v 159 ∨ v 55
  c1703 : ¬ v 160 ∨ v 90
  c1705 : ¬ v 160 ∨ v 63
  c1706 : ¬ v 161 ∨ v 91
  c1708 : ¬ v 161 ∨ v 71
  c1709 : ¬ v 162 ∨ v 92
  c1711 : ¬ v 162 ∨ v 79
  c1712 : ¬ v 163 ∨ v 93
  c1714 : ¬ v 163 ∨ v 87
  c1715 : v 7 ∨ v 159 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163
  c1718 : ¬ v 164 ∨ v 56
  c1719 : ¬ v 165 ∨ v 90
  c1721 : ¬ v 165 ∨ v 64
  c1722 : ¬ v 166 ∨ v 91
  c1724 : ¬ v 166 ∨ v 72
  c1725 : ¬ v 167 ∨ v 92
  c1727 : ¬ v 167 ∨ v 80
  c1728 : ¬ v 168 ∨ v 93
  c1730 : ¬ v 168 ∨ v 88
  c1731 : v 8 ∨ v 164 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168
  c1732 : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 111
  c1733 : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 119
  c1734 : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 127
  c1735 : ¬ v 95 ∨ ¬ v 111 ∨ ¬ v 119
  c1736 : ¬ v 95 ∨ ¬ v 111 ∨ ¬ v 127
  c1737 : ¬ v 95 ∨ ¬ v 119 ∨ ¬ v 127
  c1738 : ¬ v 103 ∨ ¬ v 111 ∨ ¬ v 119
  c1739 : ¬ v 103 ∨ ¬ v 111 ∨ ¬ v 127
  c1742 : ¬ v 169 ∨ v 95
  c1743 : ¬ v 169 ∨ ¬ v 89 ∨ v 9
  c1744 : ¬ v 169 ∨ ¬ v 96 ∨ v 11
  c1745 : ¬ v 169 ∨ ¬ v 97 ∨ v 12
  c1750 : ¬ v 170 ∨ v 103
  c1751 : ¬ v 170 ∨ ¬ v 90 ∨ v 9
  c1752 : ¬ v 170 ∨ ¬ v 104 ∨ v 11
  c1753 : ¬ v 170 ∨ ¬ v 105 ∨ v 12
  c1754 : ¬ v 170 ∨ ¬ v 106 ∨ v 13
  c1755 : ¬ v 170 ∨ ¬ v 107 ∨ v 14
  c1758 : ¬ v 171 ∨ v 111
  c1759 : ¬ v 171 ∨ ¬ v 91 ∨ v 9
  c1760 : ¬ v 171 ∨ ¬ v 112 ∨ v 11
  c1761 : ¬ v 171 ∨ ¬ v 113 ∨ v 12
  c1762 : ¬ v 171 ∨ ¬ v 114 ∨ v 13
  c1763 : ¬ v 171 ∨ ¬ v 115 ∨ v 14
  c1766 : ¬ v 172 ∨ v 119
  c1774 : ¬ v 173 ∨ v 127
  c1782 : v 169 ∨ v 170 ∨ v 171 ∨ v 172 ∨ v 173
  c1783 : ¬ v 174 ∨ v 95
  c1784 : ¬ v 174 ∨ ¬ v 89
  c1786 : ¬ v 175 ∨ v 103
  c1787 : ¬ v 175 ∨ ¬ v 90
  c1788 : ¬ v 175 ∨ v 57
  c1789 : ¬ v 176 ∨ v 111
  c1790 : ¬ v 176 ∨ ¬ v 91
  c1791 : ¬ v 176 ∨ v 65
  c1792 : ¬ v 177 ∨ v 119
  c1794 : ¬ v 177 ∨ v 73
  c1795 : ¬ v 178 ∨ v 127
  c1796 : ¬ v 178 ∨ ¬ v 93
  c1797 : ¬ v 178 ∨ v 81
  c1798 : v 9 ∨ v 174 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178
  c1799 : ¬ v 179 ∨ v 95
  c1800 : ¬ v 179 ∨ ¬ v 96
  c1801 : ¬ v 179 ∨ v 51
  c1802 : ¬ v 180 ∨ v 103
  c1803 : ¬ v 180 ∨ ¬ v 104

structure Input7 (v : Nat → Prop) : Prop where
  c1804 : ¬ v 180 ∨ v 59
  c1805 : ¬ v 181 ∨ v 111
  c1806 : ¬ v 181 ∨ ¬ v 112
  c1807 : ¬ v 181 ∨ v 67
  c1808 : ¬ v 182 ∨ v 119
  c1810 : ¬ v 182 ∨ v 75
  c1811 : ¬ v 183 ∨ v 127
  c1813 : ¬ v 183 ∨ v 83
  c1814 : v 11 ∨ v 179 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183
  c1815 : ¬ v 184 ∨ v 95
  c1816 : ¬ v 184 ∨ ¬ v 97
  c1817 : ¬ v 184 ∨ v 52
  c1818 : ¬ v 185 ∨ v 103
  c1819 : ¬ v 185 ∨ ¬ v 105
  c1820 : ¬ v 185 ∨ v 60
  c1821 : ¬ v 186 ∨ v 111
  c1822 : ¬ v 186 ∨ ¬ v 113
  c1823 : ¬ v 186 ∨ v 68
  c1824 : ¬ v 187 ∨ v 119
  c1826 : ¬ v 187 ∨ v 76
  c1827 : ¬ v 188 ∨ v 127
  c1829 : ¬ v 188 ∨ v 84
  c1830 : v 12 ∨ v 184 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188
  c1832 : ¬ v 189 ∨ ¬ v 98
  c1833 : ¬ v 189 ∨ v 53
  c1834 : ¬ v 190 ∨ v 103
  c1835 : ¬ v 190 ∨ ¬ v 106
  c1836 : ¬ v 190 ∨ v 61
  c1837 : ¬ v 191 ∨ v 111
  c1838 : ¬ v 191 ∨ ¬ v 114
  c1839 : ¬ v 191 ∨ v 69
  c1840 : ¬ v 192 ∨ v 119
  c1841 : ¬ v 192 ∨ ¬ v 122
  c1842 : ¬ v 192 ∨ v 77
  c1843 : ¬ v 193 ∨ v 127
  c1844 : ¬ v 193 ∨ ¬ v 130
  c1845 : ¬ v 193 ∨ v 85
  c1846 : v 13 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193
  c1847 : ¬ v 194 ∨ v 95
  c1848 : ¬ v 194 ∨ ¬ v 99
  c1849 : ¬ v 194 ∨ v 54
  c1850 : ¬ v 195 ∨ v 103
  c1851 : ¬ v 195 ∨ ¬ v 107
  c1852 : ¬ v 195 ∨ v 62
  c1853 : ¬ v 196 ∨ v 111
  c1854 : ¬ v 196 ∨ ¬ v 115
  c1855 : ¬ v 196 ∨ v 70
  c1856 : ¬ v 197 ∨ v 119
  c1858 : ¬ v 197 ∨ v 78
  c1859 : ¬ v 198 ∨ v 127
  c1860 : ¬ v 198 ∨ ¬ v 131
  c1861 : ¬ v 198 ∨ v 86
  c1862 : v 14 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198
  c1865 : ¬ v 199 ∨ v 55
  c1866 : ¬ v 200 ∨ v 103
  c1868 : ¬ v 200 ∨ v 63
  c1869 : ¬ v 201 ∨ v 111
  c1871 : ¬ v 201 ∨ v 71
  c1872 : ¬ v 202 ∨ v 119
  c1874 : ¬ v 202 ∨ v 79
  c1875 : ¬ v 203 ∨ v 127
  c1877 : ¬ v 203 ∨ v 87
  c1878 : v 15 ∨ v 199 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203
  c1881 : ¬ v 204 ∨ v 56
  c1882 : ¬ v 205 ∨ v 103
  c1885 : ¬ v 206 ∨ v 111
  c1887 : ¬ v 206 ∨ v 72
  c1888 : ¬ v 207 ∨ v 119
  c1890 : ¬ v 207 ∨ v 80
  c1893 : ¬ v 208 ∨ v 88
  c1894 : v 16 ∨ v 204 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208
  c1895 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 112
  c1896 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 120
  c1897 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 128
  c1898 : ¬ v 96 ∨ ¬ v 112 ∨ ¬ v 120
  c1899 : ¬ v 96 ∨ ¬ v 112 ∨ ¬ v 128
  c1900 : ¬ v 96 ∨ ¬ v 120 ∨ ¬ v 128
  c1901 : ¬ v 104 ∨ ¬ v 112 ∨ ¬ v 120
  c1902 : ¬ v 104 ∨ ¬ v 112 ∨ ¬ v 128
  c1903 : ¬ v 104 ∨ ¬ v 120 ∨ ¬ v 128

structure Input8 (v : Nat → Prop) : Prop where
  c1905 : ¬ v 209 ∨ v 96
  c1906 : ¬ v 209 ∨ ¬ v 89 ∨ v 17
  c1907 : ¬ v 209 ∨ ¬ v 95 ∨ v 18
  c1908 : ¬ v 209 ∨ ¬ v 97 ∨ v 20
  c1913 : ¬ v 210 ∨ v 104
  c1914 : ¬ v 210 ∨ ¬ v 90 ∨ v 17
  c1915 : ¬ v 210 ∨ ¬ v 103 ∨ v 18
  c1916 : ¬ v 210 ∨ ¬ v 105 ∨ v 20
  c1917 : ¬ v 210 ∨ ¬ v 106 ∨ v 21
  c1918 : ¬ v 210 ∨ ¬ v 107 ∨ v 22
  c1921 : ¬ v 211 ∨ v 112
  c1922 : ¬ v 211 ∨ ¬ v 91 ∨ v 17
  c1923 : ¬ v 211 ∨ ¬ v 111 ∨ v 18
  c1924 : ¬ v 211 ∨ ¬ v 113 ∨ v 20
  c1925 : ¬ v 211 ∨ ¬ v 114 ∨ v 21
  c1926 : ¬ v 211 ∨ ¬ v 115 ∨ v 22
  c1929 : ¬ v 212 ∨ v 120
  c1932 : ¬ v 212 ∨ ¬ v 121 ∨ v 20
  c1933 : ¬ v 212 ∨ ¬ v 122 ∨ v 21
  c1934 : ¬ v 212 ∨ ¬ v 123 ∨ v 22
  c1937 : ¬ v 213 ∨ v 128
  c1941 : ¬ v 213 ∨ ¬ v 130 ∨ v 21
  c1942 : ¬ v 213 ∨ ¬ v 131 ∨ v 22
  c1945 : v 209 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213
  c1946 : ¬ v 214 ∨ v 96
  c1947 : ¬ v 214 ∨ ¬ v 89
  c1949 : ¬ v 215 ∨ v 104
  c1950 : ¬ v 215 ∨ ¬ v 90
  c1951 : ¬ v 215 ∨ v 57
  c1952 : ¬ v 216 ∨ v 112
  c1953 : ¬ v 216 ∨ ¬ v 91
  c1954 : ¬ v 216 ∨ v 65
  c1955 : ¬ v 217 ∨ v 120
  c1956 : ¬ v 217 ∨ ¬ v 92
  c1957 : ¬ v 217 ∨ v 73
  c1958 : ¬ v 218 ∨ v 128
  c1959 : ¬ v 218 ∨ ¬ v 93
  c1960 : ¬ v 218 ∨ v 81
  c1961 : v 17 ∨ v 214 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218
  c1962 : ¬ v 219 ∨ v 96
  c1963 : ¬ v 219 ∨ ¬ v 95
  c1965 : ¬ v 220 ∨ v 104
  c1966 : ¬ v 220 ∨ ¬ v 103
  c1967 : ¬ v 220 ∨ v 58
  c1968 : ¬ v 221 ∨ v 112
  c1969 : ¬ v 221 ∨ ¬ v 111
  c1970 : ¬ v 221 ∨ v 66
  c1971 : ¬ v 222 ∨ v 120
  c1972 : ¬ v 222 ∨ ¬ v 119
  c1973 : ¬ v 222 ∨ v 74
  c1974 : ¬ v 223 ∨ v 128
  c1975 : ¬ v 223 ∨ ¬ v 127
  c1976 : ¬ v 223 ∨ v 82
  c1977 : v 18 ∨ v 219 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223
  c1978 : ¬ v 224 ∨ v 96
  c1979 : ¬ v 224 ∨ ¬ v 97
  c1980 : ¬ v 224 ∨ v 52
  c1981 : ¬ v 225 ∨ v 104
  c1982 : ¬ v 225 ∨ ¬ v 105
  c1983 : ¬ v 225 ∨ v 60
  c1984 : ¬ v 226 ∨ v 112
  c1985 : ¬ v 226 ∨ ¬ v 113
  c1986 : ¬ v 226 ∨ v 68
  c1987 : ¬ v 227 ∨ v 120
  c1988 : ¬ v 227 ∨ ¬ v 121
  c1989 : ¬ v 227 ∨ v 76
  c1990 : ¬ v 228 ∨ v 128
  c1991 : ¬ v 228 ∨ ¬ v 129
  c1992 : ¬ v 228 ∨ v 84
  c1993 : v 20 ∨ v 224 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228
  c1994 : ¬ v 229 ∨ v 96
  c1995 : ¬ v 229 ∨ ¬ v 98
  c1996 : ¬ v 229 ∨ v 53
  c1997 : ¬ v 230 ∨ v 104
  c1998 : ¬ v 230 ∨ ¬ v 106
  c1999 : ¬ v 230 ∨ v 61
  c2000 : ¬ v 231 ∨ v 112
  c2001 : ¬ v 231 ∨ ¬ v 114
  c2002 : ¬ v 231 ∨ v 69
  c2003 : ¬ v 232 ∨ v 120

structure Input9 (v : Nat → Prop) : Prop where
  c2005 : ¬ v 232 ∨ v 77
  c2006 : ¬ v 233 ∨ v 128
  c2007 : ¬ v 233 ∨ ¬ v 130
  c2008 : ¬ v 233 ∨ v 85
  c2009 : v 21 ∨ v 229 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233
  c2010 : ¬ v 234 ∨ v 96
  c2011 : ¬ v 234 ∨ ¬ v 99
  c2012 : ¬ v 234 ∨ v 54
  c2013 : ¬ v 235 ∨ v 104
  c2014 : ¬ v 235 ∨ ¬ v 107
  c2015 : ¬ v 235 ∨ v 62
  c2016 : ¬ v 236 ∨ v 112
  c2017 : ¬ v 236 ∨ ¬ v 115
  c2018 : ¬ v 236 ∨ v 70
  c2019 : ¬ v 237 ∨ v 120
  c2021 : ¬ v 237 ∨ v 78
  c2022 : ¬ v 238 ∨ v 128
  c2023 : ¬ v 238 ∨ ¬ v 131
  c2024 : ¬ v 238 ∨ v 86
  c2025 : v 22 ∨ v 234 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238
  c2026 : ¬ v 239 ∨ v 96
  c2028 : ¬ v 239 ∨ v 55
  c2029 : ¬ v 240 ∨ v 104
  c2031 : ¬ v 240 ∨ v 63
  c2032 : ¬ v 241 ∨ v 112
  c2034 : ¬ v 241 ∨ v 71
  c2035 : ¬ v 242 ∨ v 120
  c2037 : ¬ v 242 ∨ v 79
  c2038 : ¬ v 243 ∨ v 128
  c2040 : ¬ v 243 ∨ v 87
  c2041 : v 23 ∨ v 239 ∨ v 240 ∨ v 241 ∨ v 242 ∨ v 243
  c2042 : ¬ v 244 ∨ v 96
  c2044 : ¬ v 244 ∨ v 56
  c2045 : ¬ v 245 ∨ v 104
  c2047 : ¬ v 245 ∨ v 64
  c2048 : ¬ v 246 ∨ v 112
  c2050 : ¬ v 246 ∨ v 72
  c2051 : ¬ v 247 ∨ v 120
  c2053 : ¬ v 247 ∨ v 80
  c2054 : ¬ v 248 ∨ v 128
  c2056 : ¬ v 248 ∨ v 88
  c2057 : v 24 ∨ v 244 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248
  c2058 : ¬ v 97 ∨ ¬ v 105 ∨ ¬ v 113
  c2061 : ¬ v 97 ∨ ¬ v 113 ∨ ¬ v 121
  c2062 : ¬ v 97 ∨ ¬ v 113 ∨ ¬ v 129
  c2063 : ¬ v 97 ∨ ¬ v 121 ∨ ¬ v 129
  c2064 : ¬ v 105 ∨ ¬ v 113 ∨ ¬ v 121
  c2065 : ¬ v 105 ∨ ¬ v 113 ∨ ¬ v 129
  c2066 : ¬ v 105 ∨ ¬ v 121 ∨ ¬ v 129
  c2067 : ¬ v 113 ∨ ¬ v 121 ∨ ¬ v 129
  c2068 : ¬ v 249 ∨ v 97
  c2069 : ¬ v 249 ∨ ¬ v 89 ∨ v 25
  c2070 : ¬ v 249 ∨ ¬ v 95 ∨ v 26
  c2076 : ¬ v 250 ∨ v 105
  c2077 : ¬ v 250 ∨ ¬ v 90 ∨ v 25
  c2078 : ¬ v 250 ∨ ¬ v 103 ∨ v 26
  c2079 : ¬ v 250 ∨ ¬ v 104 ∨ v 27
  c2080 : ¬ v 250 ∨ ¬ v 106 ∨ v 29
  c2081 : ¬ v 250 ∨ ¬ v 107 ∨ v 30
  c2084 : ¬ v 251 ∨ v 113
  c2085 : ¬ v 251 ∨ ¬ v 91 ∨ v 25
  c2086 : ¬ v 251 ∨ ¬ v 111 ∨ v 26
  c2087 : ¬ v 251 ∨ ¬ v 112 ∨ v 27
  c2088 : ¬ v 251 ∨ ¬ v 114 ∨ v 29
  c2089 : ¬ v 251 ∨ ¬ v 115 ∨ v 30
  c2092 : ¬ v 252 ∨ v 121
  c2095 : ¬ v 252 ∨ ¬ v 120 ∨ v 27
  c2096 : ¬ v 252 ∨ ¬ v 122 ∨ v 29
  c2097 : ¬ v 252 ∨ ¬ v 123 ∨ v 30
  c2100 : ¬ v 253 ∨ v 129
  c2101 : ¬ v 253 ∨ ¬ v 93 ∨ v 25
  c2102 : ¬ v 253 ∨ ¬ v 127 ∨ v 26
  c2103 : ¬ v 253 ∨ ¬ v 128 ∨ v 27
  c2104 : ¬ v 253 ∨ ¬ v 130 ∨ v 29
  c2105 : ¬ v 253 ∨ ¬ v 131 ∨ v 30
  c2108 : v 249 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253
  c2109 : ¬ v 254 ∨ v 97
  c2110 : ¬ v 254 ∨ ¬ v 89
  c2112 : ¬ v 255 ∨ v 105
  c2113 : ¬ v 255 ∨ ¬ v 90

structure Input10 (v : Nat → Prop) : Prop where
  c2114 : ¬ v 255 ∨ v 57
  c2115 : ¬ v 256 ∨ v 113
  c2116 : ¬ v 256 ∨ ¬ v 91
  c2117 : ¬ v 256 ∨ v 65
  c2118 : ¬ v 257 ∨ v 121
  c2119 : ¬ v 257 ∨ ¬ v 92
  c2120 : ¬ v 257 ∨ v 73
  c2121 : ¬ v 258 ∨ v 129
  c2122 : ¬ v 258 ∨ ¬ v 93
  c2123 : ¬ v 258 ∨ v 81
  c2124 : v 25 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258
  c2125 : ¬ v 259 ∨ v 97
  c2126 : ¬ v 259 ∨ ¬ v 95
  c2128 : ¬ v 260 ∨ v 105
  c2129 : ¬ v 260 ∨ ¬ v 103
  c2130 : ¬ v 260 ∨ v 58
  c2131 : ¬ v 261 ∨ v 113
  c2132 : ¬ v 261 ∨ ¬ v 111
  c2133 : ¬ v 261 ∨ v 66
  c2134 : ¬ v 262 ∨ v 121
  c2136 : ¬ v 262 ∨ v 74
  c2137 : ¬ v 263 ∨ v 129
  c2138 : ¬ v 263 ∨ ¬ v 127
  c2139 : ¬ v 263 ∨ v 82
  c2140 : v 26 ∨ v 259 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263
  c2141 : ¬ v 264 ∨ v 97
  c2142 : ¬ v 264 ∨ ¬ v 96
  c2144 : ¬ v 265 ∨ v 105
  c2145 : ¬ v 265 ∨ ¬ v 104
  c2146 : ¬ v 265 ∨ v 59
  c2147 : ¬ v 266 ∨ v 113
  c2148 : ¬ v 266 ∨ ¬ v 112
  c2149 : ¬ v 266 ∨ v 67
  c2150 : ¬ v 267 ∨ v 121
  c2151 : ¬ v 267 ∨ ¬ v 120
  c2152 : ¬ v 267 ∨ v 75
  c2153 : ¬ v 268 ∨ v 129
  c2154 : ¬ v 268 ∨ ¬ v 128
  c2155 : ¬ v 268 ∨ v 83
  c2156 : v 27 ∨ v 264 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268
  c2157 : ¬ v 269 ∨ v 97
  c2158 : ¬ v 269 ∨ ¬ v 98
  c2159 : ¬ v 269 ∨ v 53
  c2160 : ¬ v 270 ∨ v 105
  c2161 : ¬ v 270 ∨ ¬ v 106
  c2162 : ¬ v 270 ∨ v 61
  c2163 : ¬ v 271 ∨ v 113
  c2164 : ¬ v 271 ∨ ¬ v 114
  c2165 : ¬ v 271 ∨ v 69
  c2166 : ¬ v 272 ∨ v 121
  c2167 : ¬ v 272 ∨ ¬ v 122
  c2168 : ¬ v 272 ∨ v 77
  c2169 : ¬ v 273 ∨ v 129
  c2170 : ¬ v 273 ∨ ¬ v 130
  c2171 : ¬ v 273 ∨ v 85
  c2172 : v 29 ∨ v 269 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273
  c2173 : ¬ v 274 ∨ v 97
  c2175 : ¬ v 274 ∨ v 54
  c2176 : ¬ v 275 ∨ v 105
  c2177 : ¬ v 275 ∨ ¬ v 107
  c2178 : ¬ v 275 ∨ v 62
  c2179 : ¬ v 276 ∨ v 113
  c2180 : ¬ v 276 ∨ ¬ v 115
  c2181 : ¬ v 276 ∨ v 70
  c2182 : ¬ v 277 ∨ v 121
  c2183 : ¬ v 277 ∨ ¬ v 123
  c2184 : ¬ v 277 ∨ v 78
  c2185 : ¬ v 278 ∨ v 129
  c2186 : ¬ v 278 ∨ ¬ v 131
  c2187 : ¬ v 278 ∨ v 86
  c2188 : v 30 ∨ v 274 ∨ v 275 ∨ v 276 ∨ v 277 ∨ v 278
  c2189 : ¬ v 279 ∨ v 97
  c2192 : ¬ v 280 ∨ v 105
  c2194 : ¬ v 280 ∨ v 63
  c2195 : ¬ v 281 ∨ v 113
  c2197 : ¬ v 281 ∨ v 71
  c2198 : ¬ v 282 ∨ v 121
  c2200 : ¬ v 282 ∨ v 79
  c2201 : ¬ v 283 ∨ v 129
  c2203 : ¬ v 283 ∨ v 87

structure Input11 (v : Nat → Prop) : Prop where
  c2204 : v 31 ∨ v 279 ∨ v 280 ∨ v 281 ∨ v 282 ∨ v 283
  c2205 : ¬ v 284 ∨ v 97
  c2210 : ¬ v 285 ∨ v 64
  c2211 : ¬ v 286 ∨ v 113
  c2213 : ¬ v 286 ∨ v 72
  c2214 : ¬ v 287 ∨ v 121
  c2216 : ¬ v 287 ∨ v 80
  c2217 : ¬ v 288 ∨ v 129
  c2219 : ¬ v 288 ∨ v 88
  c2220 : v 32 ∨ v 284 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288
  c2221 : ¬ v 98 ∨ ¬ v 106 ∨ ¬ v 114
  c2222 : ¬ v 98 ∨ ¬ v 106 ∨ ¬ v 122
  c2224 : ¬ v 98 ∨ ¬ v 114 ∨ ¬ v 122
  c2225 : ¬ v 98 ∨ ¬ v 114 ∨ ¬ v 130
  c2227 : ¬ v 106 ∨ ¬ v 114 ∨ ¬ v 122
  c2228 : ¬ v 106 ∨ ¬ v 114 ∨ ¬ v 130
  c2229 : ¬ v 106 ∨ ¬ v 122 ∨ ¬ v 130
  c2230 : ¬ v 114 ∨ ¬ v 122 ∨ ¬ v 130
  c2231 : ¬ v 289 ∨ v 98
  c2232 : ¬ v 289 ∨ ¬ v 89 ∨ v 33
  c2233 : ¬ v 289 ∨ ¬ v 95 ∨ v 34
  c2239 : ¬ v 290 ∨ v 106
  c2240 : ¬ v 290 ∨ ¬ v 90 ∨ v 33
  c2241 : ¬ v 290 ∨ ¬ v 103 ∨ v 34
  c2242 : ¬ v 290 ∨ ¬ v 104 ∨ v 35
  c2243 : ¬ v 290 ∨ ¬ v 105 ∨ v 36
  c2244 : ¬ v 290 ∨ ¬ v 107 ∨ v 38
  c2247 : ¬ v 291 ∨ v 114
  c2248 : ¬ v 291 ∨ ¬ v 91 ∨ v 33
  c2249 : ¬ v 291 ∨ ¬ v 111 ∨ v 34
  c2250 : ¬ v 291 ∨ ¬ v 112 ∨ v 35
  c2251 : ¬ v 291 ∨ ¬ v 113 ∨ v 36
  c2252 : ¬ v 291 ∨ ¬ v 115 ∨ v 38
  c2255 : ¬ v 292 ∨ v 122
  c2256 : ¬ v 292 ∨ ¬ v 92 ∨ v 33
  c2257 : ¬ v 292 ∨ ¬ v 119 ∨ v 34
  c2260 : ¬ v 292 ∨ ¬ v 123 ∨ v 38
  c2263 : ¬ v 293 ∨ v 130
  c2268 : ¬ v 293 ∨ ¬ v 131 ∨ v 38
  c2271 : v 289 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293
  c2272 : ¬ v 294 ∨ v 98
  c2273 : ¬ v 294 ∨ ¬ v 89
  c2275 : ¬ v 295 ∨ v 106
  c2276 : ¬ v 295 ∨ ¬ v 90
  c2277 : ¬ v 295 ∨ v 57
  c2278 : ¬ v 296 ∨ v 114
  c2279 : ¬ v 296 ∨ ¬ v 91
  c2280 : ¬ v 296 ∨ v 65
  c2281 : ¬ v 297 ∨ v 122
  c2283 : ¬ v 297 ∨ v 73
  c2284 : ¬ v 298 ∨ v 130
  c2286 : ¬ v 298 ∨ v 81
  c2287 : v 33 ∨ v 294 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298
  c2288 : ¬ v 299 ∨ v 98
  c2289 : ¬ v 299 ∨ ¬ v 95
  c2291 : ¬ v 300 ∨ v 106
  c2292 : ¬ v 300 ∨ ¬ v 103
  c2293 : ¬ v 300 ∨ v 58
  c2294 : ¬ v 301 ∨ v 114
  c2295 : ¬ v 301 ∨ ¬ v 111
  c2296 : ¬ v 301 ∨ v 66
  c2297 : ¬ v 302 ∨ v 122
  c2299 : ¬ v 302 ∨ v 74
  c2300 : ¬ v 303 ∨ v 130
  c2302 : ¬ v 303 ∨ v 82
  c2303 : v 34 ∨ v 299 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303
  c2304 : ¬ v 304 ∨ v 98
  c2305 : ¬ v 304 ∨ ¬ v 96
  c2307 : ¬ v 305 ∨ v 106
  c2308 : ¬ v 305 ∨ ¬ v 104
  c2309 : ¬ v 305 ∨ v 59
  c2310 : ¬ v 306 ∨ v 114
  c2311 : ¬ v 306 ∨ ¬ v 112
  c2312 : ¬ v 306 ∨ v 67
  c2313 : ¬ v 307 ∨ v 122
  c2314 : ¬ v 307 ∨ ¬ v 120
  c2315 : ¬ v 307 ∨ v 75
  c2316 : ¬ v 308 ∨ v 130
  c2318 : ¬ v 308 ∨ v 83
  c2319 : v 35 ∨ v 304 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308

structure Input12 (v : Nat → Prop) : Prop where
  c2320 : ¬ v 309 ∨ v 98
  c2321 : ¬ v 309 ∨ ¬ v 97
  c2323 : ¬ v 310 ∨ v 106
  c2324 : ¬ v 310 ∨ ¬ v 105
  c2325 : ¬ v 310 ∨ v 60
  c2326 : ¬ v 311 ∨ v 114
  c2327 : ¬ v 311 ∨ ¬ v 113
  c2328 : ¬ v 311 ∨ v 68
  c2329 : ¬ v 312 ∨ v 122
  c2330 : ¬ v 312 ∨ ¬ v 121
  c2331 : ¬ v 312 ∨ v 76
  c2332 : ¬ v 313 ∨ v 130
  c2333 : ¬ v 313 ∨ ¬ v 129
  c2334 : ¬ v 313 ∨ v 84
  c2335 : v 36 ∨ v 309 ∨ v 310 ∨ v 311 ∨ v 312 ∨ v 313
  c2336 : ¬ v 314 ∨ v 98
  c2338 : ¬ v 314 ∨ v 54
  c2339 : ¬ v 315 ∨ v 106
  c2340 : ¬ v 315 ∨ ¬ v 107
  c2341 : ¬ v 315 ∨ v 62
  c2342 : ¬ v 316 ∨ v 114
  c2343 : ¬ v 316 ∨ ¬ v 115
  c2344 : ¬ v 316 ∨ v 70
  c2345 : ¬ v 317 ∨ v 122
  c2347 : ¬ v 317 ∨ v 78
  c2348 : ¬ v 318 ∨ v 130
  c2349 : ¬ v 318 ∨ ¬ v 131
  c2350 : ¬ v 318 ∨ v 86
  c2351 : v 38 ∨ v 314 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318
  c2352 : ¬ v 319 ∨ v 98
  c2354 : ¬ v 319 ∨ v 55
  c2355 : ¬ v 320 ∨ v 106
  c2357 : ¬ v 320 ∨ v 63
  c2358 : ¬ v 321 ∨ v 114
  c2360 : ¬ v 321 ∨ v 71
  c2361 : ¬ v 322 ∨ v 122
  c2363 : ¬ v 322 ∨ v 79
  c2366 : ¬ v 323 ∨ v 87
  c2367 : v 39 ∨ v 319 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323
  c2368 : ¬ v 324 ∨ v 98
  c2371 : ¬ v 325 ∨ v 106
  c2373 : ¬ v 325 ∨ v 64
  c2374 : ¬ v 326 ∨ v 114
  c2376 : ¬ v 326 ∨ v 72
  c2379 : ¬ v 327 ∨ v 80
  c2380 : ¬ v 328 ∨ v 130
  c2382 : ¬ v 328 ∨ v 88
  c2383 : v 40 ∨ v 324 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328
  c2386 : ¬ v 99 ∨ ¬ v 107 ∨ ¬ v 131
  c2390 : ¬ v 107 ∨ ¬ v 115 ∨ ¬ v 123
  c2391 : ¬ v 107 ∨ ¬ v 115 ∨ ¬ v 131
  c2392 : ¬ v 107 ∨ ¬ v 123 ∨ ¬ v 131
  c2393 : ¬ v 115 ∨ ¬ v 123 ∨ ¬ v 131
  c2394 : ¬ v 329 ∨ v 99
  c2395 : ¬ v 329 ∨ ¬ v 89 ∨ v 41
  c2396 : ¬ v 329 ∨ ¬ v 95 ∨ v 42
  c2397 : ¬ v 329 ∨ ¬ v 96 ∨ v 43
  c2402 : ¬ v 330 ∨ v 107
  c2403 : ¬ v 330 ∨ ¬ v 90 ∨ v 41
  c2404 : ¬ v 330 ∨ ¬ v 103 ∨ v 42
  c2406 : ¬ v 330 ∨ ¬ v 105 ∨ v 44
  c2411 : ¬ v 331 ∨ ¬ v 91 ∨ v 41
  c2412 : ¬ v 331 ∨ ¬ v 111 ∨ v 42
  c2413 : ¬ v 331 ∨ ¬ v 112 ∨ v 43
  c2414 : ¬ v 331 ∨ ¬ v 113 ∨ v 44
  c2418 : ¬ v 332 ∨ v 123
  c2420 : ¬ v 332 ∨ ¬ v 119 ∨ v 42
  c2421 : ¬ v 332 ∨ ¬ v 120 ∨ v 43
  c2422 : ¬ v 332 ∨ ¬ v 121 ∨ v 44
  c2423 : ¬ v 332 ∨ ¬ v 122 ∨ v 45
  c2426 : ¬ v 333 ∨ v 131
  c2429 : ¬ v 333 ∨ ¬ v 128 ∨ v 43
  c2431 : ¬ v 333 ∨ ¬ v 130 ∨ v 45
  c2434 : v 329 ∨ v 330 ∨ v 331 ∨ v 332 ∨ v 333
  c2435 : ¬ v 334 ∨ v 99
  c2436 : ¬ v 334 ∨ ¬ v 89
  c2438 : ¬ v 335 ∨ v 107
  c2439 : ¬ v 335 ∨ ¬ v 90
  c2440 : ¬ v 335 ∨ v 57
  c2441 : ¬ v 336 ∨ v 115

structure Input13 (v : Nat → Prop) : Prop where
  c2442 : ¬ v 336 ∨ ¬ v 91
  c2443 : ¬ v 336 ∨ v 65
  c2444 : ¬ v 337 ∨ v 123
  c2446 : ¬ v 337 ∨ v 73
  c2447 : ¬ v 338 ∨ v 131
  c2449 : ¬ v 338 ∨ v 81
  c2450 : v 41 ∨ v 334 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338
  c2451 : ¬ v 339 ∨ v 99
  c2452 : ¬ v 339 ∨ ¬ v 95
  c2454 : ¬ v 340 ∨ v 107
  c2455 : ¬ v 340 ∨ ¬ v 103
  c2456 : ¬ v 340 ∨ v 58
  c2457 : ¬ v 341 ∨ v 115
  c2458 : ¬ v 341 ∨ ¬ v 111
  c2459 : ¬ v 341 ∨ v 66
  c2460 : ¬ v 342 ∨ v 123
  c2462 : ¬ v 342 ∨ v 74
  c2463 : ¬ v 343 ∨ v 131
  c2465 : ¬ v 343 ∨ v 82
  c2466 : v 42 ∨ v 339 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343
  c2467 : ¬ v 344 ∨ v 99
  c2468 : ¬ v 344 ∨ ¬ v 96
  c2470 : ¬ v 345 ∨ v 107
  c2471 : ¬ v 345 ∨ ¬ v 104
  c2472 : ¬ v 345 ∨ v 59
  c2473 : ¬ v 346 ∨ v 115
  c2474 : ¬ v 346 ∨ ¬ v 112
  c2475 : ¬ v 346 ∨ v 67
  c2476 : ¬ v 347 ∨ v 123
  c2477 : ¬ v 347 ∨ ¬ v 120
  c2478 : ¬ v 347 ∨ v 75
  c2479 : ¬ v 348 ∨ v 131
  c2480 : ¬ v 348 ∨ ¬ v 128
  c2481 : ¬ v 348 ∨ v 83
  c2482 : v 43 ∨ v 344 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348
  c2483 : ¬ v 349 ∨ v 99
  c2484 : ¬ v 349 ∨ ¬ v 97
  c2486 : ¬ v 350 ∨ v 107
  c2487 : ¬ v 350 ∨ ¬ v 105
  c2488 : ¬ v 350 ∨ v 60
  c2489 : ¬ v 351 ∨ v 115
  c2490 : ¬ v 351 ∨ ¬ v 113
  c2491 : ¬ v 351 ∨ v 68
  c2492 : ¬ v 352 ∨ v 123
  c2493 : ¬ v 352 ∨ ¬ v 121
  c2494 : ¬ v 352 ∨ v 76
  c2495 : ¬ v 353 ∨ v 131
  c2496 : ¬ v 353 ∨ ¬ v 129
  c2497 : ¬ v 353 ∨ v 84
  c2498 : v 44 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353
  c2499 : ¬ v 354 ∨ v 99
  c2500 : ¬ v 354 ∨ ¬ v 98
  c2502 : ¬ v 355 ∨ v 107
  c2503 : ¬ v 355 ∨ ¬ v 106
  c2504 : ¬ v 355 ∨ v 61
  c2505 : ¬ v 356 ∨ v 115
  c2506 : ¬ v 356 ∨ ¬ v 114
  c2507 : ¬ v 356 ∨ v 69
  c2508 : ¬ v 357 ∨ v 123
  c2509 : ¬ v 357 ∨ ¬ v 122
  c2510 : ¬ v 357 ∨ v 77
  c2511 : ¬ v 358 ∨ v 131
  c2512 : ¬ v 358 ∨ ¬ v 130
  c2513 : ¬ v 358 ∨ v 85
  c2514 : v 45 ∨ v 354 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358
  c2515 : ¬ v 359 ∨ v 99
  c2518 : ¬ v 360 ∨ v 107
  c2520 : ¬ v 360 ∨ v 63
  c2521 : ¬ v 361 ∨ v 115
  c2523 : ¬ v 361 ∨ v 71
  c2524 : ¬ v 362 ∨ v 123
  c2526 : ¬ v 362 ∨ v 79
  c2527 : ¬ v 363 ∨ v 131
  c2529 : ¬ v 363 ∨ v 87
  c2530 : v 47 ∨ v 359 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363
  c2531 : ¬ v 364 ∨ v 99
  c2534 : ¬ v 365 ∨ v 107
  c2536 : ¬ v 365 ∨ v 64
  c2537 : ¬ v 366 ∨ v 115
  c2539 : ¬ v 366 ∨ v 72

structure Input14 (v : Nat → Prop) : Prop where
  c2542 : ¬ v 367 ∨ v 80
  c2543 : ¬ v 368 ∨ v 131
  c2545 : ¬ v 368 ∨ v 88
  c2546 : v 48 ∨ v 364 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368
  c2547 : ¬ v 95 ∨ v 89
  c2548 : v 89 ∨ v 95 ∨ ¬ v 103 ∨ v 90
  c2549 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 103 ∨ v 90
  c2552 : ¬ v 89 ∨ ¬ v 95 ∨ v 90 ∨ v 103 ∨ ¬ v 111 ∨ v 91
  c2558 : ¬ v 89 ∨ ¬ v 95 ∨ v 90 ∨ v 103 ∨ v 91 ∨ v 111 ∨ ¬ v 119 ∨ v 92
  c2578 : ¬ v 96 ∨ v 95
  c2579 : v 95 ∨ v 96 ∨ ¬ v 104 ∨ v 103
  c2580 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 104 ∨ v 103
  c2582 : v 95 ∨ v 96 ∨ ¬ v 103 ∨ ¬ v 104 ∨ ¬ v 112 ∨ v 111
  c2583 : ¬ v 95 ∨ ¬ v 96 ∨ v 103 ∨ v 104 ∨ ¬ v 112 ∨ v 111
  c2589 : ¬ v 95 ∨ ¬ v 96 ∨ v 103 ∨ v 104 ∨ v 111 ∨ v 112 ∨ ¬ v 120 ∨ v 119
  c2609 : ¬ v 97 ∨ v 96
  c2610 : v 96 ∨ v 97 ∨ ¬ v 105 ∨ v 104
  c2611 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 105 ∨ v 104
  c2612 : v 96 ∨ v 97 ∨ v 104 ∨ v 105 ∨ ¬ v 113 ∨ v 112
  c2613 : v 96 ∨ v 97 ∨ ¬ v 104 ∨ ¬ v 105 ∨ ¬ v 113 ∨ v 112
  c2614 : ¬ v 96 ∨ ¬ v 97 ∨ v 104 ∨ v 105 ∨ ¬ v 113 ∨ v 112
  c2618 : v 96 ∨ v 97 ∨ ¬ v 104 ∨ ¬ v 105 ∨ v 112 ∨ v 113 ∨ ¬ v 121 ∨ v 120
  c2640 : ¬ v 98 ∨ v 97
  c2641 : v 97 ∨ v 98 ∨ ¬ v 106 ∨ v 105
  c2642 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 106 ∨ v 105
  c2643 : v 97 ∨ v 98 ∨ v 105 ∨ v 106 ∨ ¬ v 114 ∨ v 113
  c2644 : v 97 ∨ v 98 ∨ ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 114 ∨ v 113
  c2645 : ¬ v 97 ∨ ¬ v 98 ∨ v 105 ∨ v 106 ∨ ¬ v 114 ∨ v 113
  c2649 : v 97 ∨ v 98 ∨ ¬ v 105 ∨ ¬ v 106 ∨ v 113 ∨ v 114 ∨ ¬ v 122 ∨ v 121
  c2671 : ¬ v 99 ∨ v 98
  c2672 : v 98 ∨ v 99 ∨ ¬ v 107 ∨ v 106
  c2674 : v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ ¬ v 115 ∨ v 114
  c2675 : v 98 ∨ v 99 ∨ ¬ v 106 ∨ ¬ v 107 ∨ ¬ v 115 ∨ v 114
  c2679 : v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ ¬ v 114 ∨ ¬ v 115 ∨ ¬ v 123 ∨ v 122
  c2680 : v 98 ∨ v 99 ∨ ¬ v 106 ∨ ¬ v 107 ∨ v 114 ∨ v 115 ∨ ¬ v 123 ∨ v 122
  c2758 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33
  c2759 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 41
  c2761 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 57
  c2762 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 65
  c2763 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 41
  c2765 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 57
  c2766 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 65
  c2768 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 57
  c2769 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 65
  c2772 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 65
  c2773 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41
  c2776 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 65
  c2778 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 57
  c2779 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 65
  c2782 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 65
  c2784 : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 57
  c2785 : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 65
  c2791 : ¬ v 9 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 65
  c2793 : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41
  c2796 : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 65
  c2799 : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 65
  c2805 : ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 65
  c2811 : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 65
  c2814 : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 57
  c2815 : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 65
  c2818 : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 65
  c2849 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34
  c2850 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 42
  c2852 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 58
  c2853 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 66
  c2854 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 42
  c2856 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 58
  c2857 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 66
  c2859 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 58
  c2860 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 66
  c2863 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 66
  c2864 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42
  c2866 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 58
  c2867 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 66
  c2869 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 58
  c2870 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 66
  c2873 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 66
  c2875 : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 58
  c2876 : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 66
  c2879 : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 66

structure Input15 (v : Nat → Prop) : Prop where
  c2882 : ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 66
  c2919 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42
  c2921 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 58
  c2922 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 66
  c2924 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 58
  c2925 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 66
  c2927 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 66
  c2928 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 66
  c2930 : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 58
  c2931 : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 66
  c2934 : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 66
  c2936 : ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 66
  c2937 : ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 66
  c2939 : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 50
  c2940 : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 58
  c2941 : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 66
  c2946 : ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 66
  c2949 : ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 58
  c2960 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35
  c2961 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 43
  c2963 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 59
  c2964 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 67
  c2965 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 43
  c2967 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 59
  c2968 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 67
  c2970 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 59
  c2971 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 67
  c2974 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 67
  c2990 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43
  c2991 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 51
  c2992 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 59
  c2993 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 67
  c2995 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 59
  c2996 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 67
  c2998 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 67
  c2999 : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 67
  c3001 : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59
  c3002 : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 67
  c3008 : ¬ v 3 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67
  c3025 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43
  c3027 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 59
  c3028 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 67
  c3030 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 59
  c3031 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 67
  c3033 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 67
  c3034 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 67
  c3036 : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59
  c3037 : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 67
  c3040 : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 67
  c3043 : ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67
  c3065 : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 51
  c3066 : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59
  c3067 : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 67
  c3069 : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 51 ∨ ¬ v 67
  c3070 : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 67
  c3072 : ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 67
  c3073 : ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67
  c3074 : ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 67
  c3076 : ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 67
  c3077 : ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67
  c3081 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36
  c3082 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 44
  c3084 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 60
  c3085 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 68
  c3094 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 68
  c3099 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 52 ∨ ¬ v 68
  c3106 : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44
  c3108 : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 60
  c3109 : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 68
  c3111 : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 60
  c3112 : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 68
  c3114 : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 68
  c3126 : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52
  c3127 : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60
  c3128 : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 68
  c3130 : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 68
  c3133 : ¬ v 4 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 68
  c3141 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44
  c3143 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 60
  c3144 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 68

structure Input16 (v : Nat → Prop) : Prop where
  c3146 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 60
  c3147 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 68
  c3149 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 68
  c3161 : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52
  c3162 : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60
  c3163 : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 68
  c3165 : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 68
  c3181 : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52
  c3182 : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60
  c3183 : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 68
  c3185 : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 68
  c3188 : ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 68
  c3189 : ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 68
  c3201 : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 60
  c3202 : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 68
  c3203 : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 68
  c3205 : ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 60 ∨ ¬ v 68
  c3208 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45
  c3209 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 53
  c3211 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 69
  c3213 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45
  c3216 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 69
  c3221 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 53
  c3222 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 61
  c3223 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 69
  c3225 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 69
  c3228 : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45
  c3231 : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 69
  c3236 : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53
  c3237 : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 61
  c3238 : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 69
  c3246 : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53
  c3247 : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61
  c3248 : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 69
  c3250 : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 69
  c3258 : ¬ v 5 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61
  c3259 : ¬ v 5 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 69
  c3263 : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45
  c3266 : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 69
  c3271 : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53
  c3272 : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 61
  c3273 : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 69
  c3281 : ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53
  c3282 : ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61
  c3283 : ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 69
  c3293 : ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61
  c3295 : ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 61 ∨ ¬ v 69
  c3301 : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53
  c3302 : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61
  c3303 : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 69
  c3305 : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 69
  c3313 : ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61
  c3314 : ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 69
  c3323 : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61
  c3324 : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 69
  c3325 : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61 ∨ ¬ v 69
  c3331 : ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61 ∨ ¬ v 69
  c3332 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30
  c3336 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 62
  c3344 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 54
  c3345 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 62
  c3346 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 70
  c3350 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 62
  c3353 : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38
  c3355 : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54
  c3357 : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 70
  c3360 : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 62
  c3365 : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 62
  c3369 : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54
  c3370 : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62
  c3371 : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70
  c3375 : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62
  c3381 : ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62
  c3388 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38
  c3390 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54
  c3391 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 62
  c3394 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54
  c3395 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 62
  c3396 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 70
  c3400 : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 62

structure Input17 (v : Nat → Prop) : Prop where
  c3404 : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54
  c3405 : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62
  c3406 : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70
  c3410 : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62
  c3416 : ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62
  c3424 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54
  c3425 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62
  c3426 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70
  c3430 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62
  c3436 : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62
  c3437 : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 70
  c3446 : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62
  c3447 : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 70
  c3456 : ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70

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
theorem neg36x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg36x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg36x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg36x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg36x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg36x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg36x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg36x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg36x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg36x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg36x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg36x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg36x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg36x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg36x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg36x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg36x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg36x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg36x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg36x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg36x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg36x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg36x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg36x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg36x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg36x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg36x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg36x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg36x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg36x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg36x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg36x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg36x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg36x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg36x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg36x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))
theorem neg37x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg37x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg37x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg37x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg37x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg37x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg37x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg37x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg37x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg37x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg37x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg37x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg37x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg37x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg37x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg37x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg37x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg37x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg37x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg37x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg37x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg37x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg37x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg37x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg37x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg37x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg37x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg37x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg37x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg37x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg37x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg37x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg37x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg37x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg37x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg37x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
theorem neg37x36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36)) : ¬ p36 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))))))
theorem neg38x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg38x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg38x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg38x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg38x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg38x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg38x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg38x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg38x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg38x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg38x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg38x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg38x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg38x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg38x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg38x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg38x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg38x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg38x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg38x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg38x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg38x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg38x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg38x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg38x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg38x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg38x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg38x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg38x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg38x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg38x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg38x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg38x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg38x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg38x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg38x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
theorem neg38x36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p36 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
theorem neg38x37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37)) : ¬ p37 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))))
theorem neg40x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg40x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg40x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg40x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg40x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg40x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg40x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg40x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg40x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg40x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg40x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg40x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg40x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg40x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg40x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg40x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg40x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg40x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg40x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg40x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg40x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg40x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg40x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg40x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg40x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg40x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg40x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg40x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg40x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg40x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg40x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg40x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg40x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg40x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg40x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg40x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
theorem neg40x36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p36 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
theorem neg40x37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p37 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))
theorem neg40x38 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p38 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))
theorem neg40x39 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39)) : ¬ p39 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))))))
theorem neg41x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg41x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg41x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg41x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg41x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg41x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg41x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg41x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg41x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg41x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg41x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg41x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg41x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg41x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg41x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg41x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg41x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg41x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg41x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg41x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg41x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg41x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg41x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg41x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg41x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg41x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg41x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg41x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg41x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg41x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg41x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg41x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg41x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg41x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg41x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg41x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
theorem neg41x36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p36 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
theorem neg41x37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p37 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))
theorem neg41x38 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p38 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))
theorem neg41x39 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p39 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))
theorem neg41x40 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40)) : ¬ p40 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z))))))))))))))))))))))))))))))))))))))))
theorem i40 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 6 := h.g0.c40
theorem i46 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 6 := h.g0.c46
theorem i56 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 6 := h.g0.c56
theorem i58 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 8 := h.g0.c58
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 := h.g0.c86
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c87
theorem i90 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c90
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c96
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c126
theorem i146 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c146
theorem i147 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 22 := h.g0.c147
theorem i150 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c150
theorem i151 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 23 := h.g0.c151
theorem i166 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c166
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c186
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 := h.g0.c212
theorem i213 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 30 := h.g0.c213
theorem i220 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c220
theorem i221 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 31 := h.g0.c221
theorem i230 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c230
theorem i233 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 31 := h.g0.c233
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c250
theorem i323 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 39 := h.g0.c323
theorem i324 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 40 := h.g0.c324
theorem i329 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 39 := h.g0.c329
theorem i330 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 40 := h.g0.c330
theorem i351 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 := h.g0.c351
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 := h.g0.c352
theorem i354 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 47 := h.g0.c354
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c356
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c359
theorem i361 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c361
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c362
theorem i365 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c365
theorem i366 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c366
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c372
theorem i377 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c377
theorem i378 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c378
theorem i386 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c386
theorem i389 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c389
theorem i391 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c391
theorem i392 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c392
theorem i397 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c397
theorem i398 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c398
theorem i401 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c401
theorem i408 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c408
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c411
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c414
theorem i518 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 12 := h.g0.c518
theorem i521 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 15 := h.g0.c521
theorem i523 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 13 := h.g0.c523
theorem i524 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c524
theorem i527 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c527
theorem i541 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 20 := h.g0.c541
theorem i542 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 21 := h.g0.c542
theorem i544 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 23 := h.g0.c544
theorem i545 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 24 := h.g0.c545
theorem i551 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c551
theorem i552 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 22 := h.g0.c552
theorem i555 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c555
theorem i568 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 26 ∨ ¬ v 27 := h.g0.c568
theorem i570 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 29 := h.g0.c570
theorem i573 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 32 := h.g0.c573
theorem i575 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 27 ∨ ¬ v 29 := h.g0.c575
theorem i576 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 30 := h.g0.c576
theorem i583 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c583
theorem i596 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 34 ∨ ¬ v 35 := h.g0.c596
theorem i597 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 34 ∨ ¬ v 36 := h.g0.c597
theorem i601 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 34 ∨ ¬ v 40 := h.g0.c601
theorem i608 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38 := h.g0.c608
theorem i624 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 42 ∨ ¬ v 43 := h.g0.c624
theorem i625 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 42 ∨ ¬ v 44 := h.g0.c625
theorem i626 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 42 ∨ ¬ v 45 := h.g0.c626
theorem i629 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 42 ∨ ¬ v 48 := h.g0.c629
theorem i630 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ ¬ v 44 := h.g0.c630
theorem i631 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45 := h.g0.c631
theorem i635 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c635
theorem i638 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c638
theorem i663 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 52 ∨ ¬ v 53 := h.g0.c663
theorem i664 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 52 ∨ ¬ v 54 := h.g0.c664
theorem i667 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 6 ∨ ¬ v 53 ∨ ¬ v 54 := h.g1.c667
theorem i680 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 58 ∨ ¬ v 59 := h.g1.c680
theorem i682 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 58 ∨ ¬ v 61 := h.g1.c682
theorem i683 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 6 ∨ ¬ v 58 ∨ ¬ v 62 := h.g1.c683
theorem i685 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 58 ∨ ¬ v 64 := h.g1.c685
theorem i686 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 59 ∨ ¬ v 60 := h.g1.c686
theorem i688 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 59 ∨ ¬ v 62 := h.g1.c688
theorem i689 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 59 ∨ ¬ v 63 := h.g1.c689
theorem i690 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 59 ∨ ¬ v 64 := h.g1.c690
theorem i698 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 7 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c698
theorem i699 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 62 ∨ ¬ v 64 := h.g1.c699
theorem i708 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 66 ∨ ¬ v 67 := h.g1.c708
theorem i709 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 66 ∨ ¬ v 68 := h.g1.c709
theorem i710 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 66 ∨ ¬ v 69 := h.g1.c710
theorem i712 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 66 ∨ ¬ v 71 := h.g1.c712
theorem i713 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 66 ∨ ¬ v 72 := h.g1.c713
theorem i714 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 67 ∨ ¬ v 68 := h.g1.c714
theorem i715 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 67 ∨ ¬ v 69 := h.g1.c715
theorem i718 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 67 ∨ ¬ v 72 := h.g1.c718
theorem i719 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 5 ∨ ¬ v 68 ∨ ¬ v 69 := h.g1.c719
theorem i721 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 7 ∨ ¬ v 68 ∨ ¬ v 71 := h.g1.c721
theorem i722 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 68 ∨ ¬ v 72 := h.g1.c722
theorem i725 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 8 ∨ ¬ v 69 ∨ ¬ v 72 := h.g1.c725
theorem i731 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 20 := h.g1.c731
theorem i732 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 21 := h.g1.c732
theorem i734 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 23 := h.g1.c734
theorem i748 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 22 := h.g1.c748
theorem i750 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 24 := h.g1.c750
theorem i751 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 21 ∨ ¬ v 22 := h.g1.c751
theorem i758 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 27 := h.g1.c758
theorem i763 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 32 := h.g1.c763
theorem i771 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 29 := h.g1.c771
theorem i772 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 30 := h.g1.c772
theorem i774 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 32 := h.g1.c774
theorem i781 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 32 := h.g1.c781
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36 := h.g1.c787
theorem i789 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 38 := h.g1.c789
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 40 := h.g1.c791
theorem i802 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 35 ∨ ¬ v 40 := h.g1.c802
theorem i806 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 40 := h.g1.c806
theorem i810 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 39 := h.g1.c810
theorem i811 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40 := h.g1.c811
theorem i814 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 43 := h.g1.c814
theorem i815 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 44 := h.g1.c815
theorem i816 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 45 := h.g1.c816
theorem i818 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 41 ∨ ¬ v 47 := h.g1.c818
theorem i819 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 48 := h.g1.c819
theorem i829 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 47 := h.g1.c829
theorem i830 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 48 := h.g1.c830
theorem i831 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 45 := h.g1.c831
theorem i836 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 45 ∨ ¬ v 47 := h.g1.c836
theorem i837 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 45 ∨ ¬ v 48 := h.g1.c837
theorem i863 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 54 := h.g1.c863
theorem i870 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 59 := h.g1.c870
theorem i872 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 61 := h.g1.c872
theorem i873 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 57 ∨ ¬ v 62 := h.g1.c873
theorem i875 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 57 ∨ ¬ v 64 := h.g1.c875
theorem i882 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 60 := h.g1.c882
theorem i884 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 59 ∨ ¬ v 62 := h.g1.c884
theorem i885 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 59 ∨ ¬ v 63 := h.g1.c885
theorem i886 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 59 ∨ ¬ v 64 := h.g1.c886
theorem i891 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 61 ∨ ¬ v 62 := h.g1.c891
theorem i892 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 61 ∨ ¬ v 63 := h.g1.c892
theorem i893 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 61 ∨ ¬ v 64 := h.g1.c893
theorem i894 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c894
theorem i895 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 62 ∨ ¬ v 64 := h.g1.c895
theorem i898 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 65 ∨ ¬ v 67 := h.g1.c898
theorem i899 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 65 ∨ ¬ v 68 := h.g1.c899
theorem i900 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 65 ∨ ¬ v 69 := h.g1.c900
theorem i901 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 65 ∨ ¬ v 70 := h.g1.c901
theorem i902 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 65 ∨ ¬ v 71 := h.g1.c902
theorem i903 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 65 ∨ ¬ v 72 := h.g1.c903
theorem i910 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 67 ∨ ¬ v 68 := h.g1.c910
theorem i911 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 67 ∨ ¬ v 69 := h.g1.c911
theorem i913 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 67 ∨ ¬ v 71 := h.g1.c913
theorem i914 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 67 ∨ ¬ v 72 := h.g1.c914
theorem i915 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 68 ∨ ¬ v 69 := h.g1.c915
theorem i917 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 68 ∨ ¬ v 71 := h.g1.c917
theorem i918 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 68 ∨ ¬ v 72 := h.g1.c918
theorem i921 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 69 ∨ ¬ v 72 := h.g1.c921
theorem i925 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 26 := h.g2.c925
theorem i928 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 29 := h.g2.c928
theorem i929 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 30 := h.g2.c929
theorem i931 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 32 := h.g2.c931
theorem i934 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 29 := h.g2.c934
theorem i935 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 30 := h.g2.c935
theorem i947 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c947
theorem i953 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c953
theorem i955 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 36 := h.g2.c955
theorem i957 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 38 := h.g2.c957
theorem i959 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 40 := h.g2.c959
theorem i961 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 36 := h.g2.c961
theorem i965 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 40 := h.g2.c965
theorem i972 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 38 := h.g2.c972
theorem i973 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 39 := h.g2.c973
theorem i974 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 40 := h.g2.c974
theorem i978 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c978
theorem i979 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40 := h.g2.c979
theorem i981 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42 := h.g2.c981
theorem i984 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 45 := h.g2.c984
theorem i989 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 42 ∨ ¬ v 44 := h.g2.c989
theorem i990 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 42 ∨ ¬ v 45 := h.g2.c990
theorem i993 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 42 ∨ ¬ v 48 := h.g2.c993
theorem i999 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45 := h.g2.c999
theorem i1002 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 48 := h.g2.c1002
theorem i1004 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 45 ∨ ¬ v 47 := h.g2.c1004
theorem i1027 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 52 ∨ ¬ v 53 := h.g2.c1027
theorem i1028 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 52 ∨ ¬ v 54 := h.g2.c1028
theorem i1030 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 52 ∨ ¬ v 56 := h.g2.c1030
theorem i1031 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 53 ∨ ¬ v 54 := h.g2.c1031
theorem i1033 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 53 ∨ ¬ v 56 := h.g2.c1033
theorem i1035 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 54 ∨ ¬ v 56 := h.g2.c1035
theorem i1037 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 58 := h.g2.c1037
theorem i1041 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 57 ∨ ¬ v 62 := h.g2.c1041
theorem i1045 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60 := h.g2.c1045
theorem i1047 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 58 ∨ ¬ v 62 := h.g2.c1047
theorem i1048 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 63 := h.g2.c1048
theorem i1049 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 58 ∨ ¬ v 64 := h.g2.c1049
theorem i1055 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 60 ∨ ¬ v 61 := h.g2.c1055
theorem i1056 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 60 ∨ ¬ v 62 := h.g2.c1056
theorem i1059 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 61 ∨ ¬ v 62 := h.g2.c1059
theorem i1060 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 61 ∨ ¬ v 63 := h.g2.c1060
theorem i1062 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 62 ∨ ¬ v 63 := h.g2.c1062
theorem i1065 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 65 ∨ ¬ v 66 := h.g2.c1065
theorem i1067 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 65 ∨ ¬ v 68 := h.g2.c1067
theorem i1068 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 65 ∨ ¬ v 69 := h.g2.c1068
theorem i1073 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 66 ∨ ¬ v 68 := h.g2.c1073
theorem i1074 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 66 ∨ ¬ v 69 := h.g2.c1074
theorem i1076 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 66 ∨ ¬ v 71 := h.g2.c1076
theorem i1077 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 66 ∨ ¬ v 72 := h.g2.c1077
theorem i1083 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 69 := h.g2.c1083
theorem i1085 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 68 ∨ ¬ v 71 := h.g2.c1085
theorem i1086 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 68 ∨ ¬ v 72 := h.g2.c1086
theorem i1087 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 69 ∨ ¬ v 70 := h.g2.c1087
theorem i1093 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c1093
theorem i1094 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 35 := h.g2.c1094
theorem i1097 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 38 := h.g2.c1097
theorem i1100 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c1100
theorem i1103 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 38 := h.g2.c1103
theorem i1104 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 39 := h.g2.c1104
theorem i1108 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 38 := h.g2.c1108
theorem i1109 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 39 := h.g2.c1109
theorem i1110 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 40 := h.g2.c1110
theorem i1118 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c1118
theorem i1119 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 40 := h.g2.c1119
theorem i1124 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 45 := h.g2.c1124
theorem i1130 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 45 := h.g2.c1130
theorem i1132 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 42 ∨ ¬ v 47 := h.g2.c1132
theorem i1135 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 45 := h.g2.c1135
theorem i1144 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 47 := h.g2.c1144
theorem i1145 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 48 := h.g2.c1145
theorem i1163 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 51 ∨ ¬ v 53 := h.g2.c1163
theorem i1164 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 51 ∨ ¬ v 54 := h.g2.c1164
theorem i1166 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 51 ∨ ¬ v 56 := h.g2.c1166
theorem i1171 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 53 ∨ ¬ v 54 := h.g2.c1171
theorem i1172 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 53 ∨ ¬ v 55 := h.g2.c1172
theorem i1173 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 53 ∨ ¬ v 56 := h.g2.c1173
theorem i1174 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55 := h.g2.c1174
theorem i1175 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 54 ∨ ¬ v 56 := h.g2.c1175
theorem i1177 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 58 := h.g2.c1177
theorem i1178 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 59 := h.g3.c1178
theorem i1181 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 57 ∨ ¬ v 62 := h.g3.c1181
theorem i1184 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 59 := h.g3.c1184
theorem i1187 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 58 ∨ ¬ v 62 := h.g3.c1187
theorem i1191 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 59 ∨ ¬ v 61 := h.g3.c1191
theorem i1192 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 59 ∨ ¬ v 62 := h.g3.c1192
theorem i1199 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 61 ∨ ¬ v 62 := h.g3.c1199
theorem i1205 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 65 ∨ ¬ v 66 := h.g3.c1205
theorem i1206 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 65 ∨ ¬ v 67 := h.g3.c1206
theorem i1208 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 65 ∨ ¬ v 69 := h.g3.c1208
theorem i1212 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 66 ∨ ¬ v 67 := h.g3.c1212
theorem i1214 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 66 ∨ ¬ v 69 := h.g3.c1214
theorem i1216 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 66 ∨ ¬ v 71 := h.g3.c1216
theorem i1217 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 66 ∨ ¬ v 72 := h.g3.c1217
theorem i1219 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 69 := h.g3.c1219
theorem i1221 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 67 ∨ ¬ v 71 := h.g3.c1221
theorem i1222 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 67 ∨ ¬ v 72 := h.g3.c1222
theorem i1227 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 69 ∨ ¬ v 70 := h.g3.c1227
theorem i1228 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 69 ∨ ¬ v 71 := h.g3.c1228
theorem i1229 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 69 ∨ ¬ v 72 := h.g3.c1229
theorem i1234 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 43 := h.g3.c1234
theorem i1235 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 44 := h.g3.c1235
theorem i1238 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 47 := h.g3.c1238
theorem i1240 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 43 := h.g3.c1240
theorem i1241 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 44 := h.g3.c1241
theorem i1246 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 44 := h.g3.c1246
theorem i1254 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 48 := h.g3.c1254
theorem i1260 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 48 := h.g3.c1260
theorem i1280 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 52 ∨ ¬ v 54 := h.g3.c1280
theorem i1282 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 52 ∨ ¬ v 56 := h.g3.c1282
theorem i1286 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 54 ∨ ¬ v 55 := h.g3.c1286
theorem i1287 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 56 := h.g3.c1287
theorem i1293 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 57 ∨ ¬ v 62 := h.g3.c1293
theorem i1299 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 58 ∨ ¬ v 62 := h.g3.c1299
theorem i1301 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 58 ∨ ¬ v 64 := h.g3.c1301
theorem i1302 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 59 ∨ ¬ v 60 := h.g3.c1302
theorem i1304 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 59 ∨ ¬ v 62 := h.g3.c1304
theorem i1308 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 60 ∨ ¬ v 62 := h.g3.c1308
theorem i1314 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 63 := h.g3.c1314
theorem i1315 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 62 ∨ ¬ v 64 := h.g3.c1315
theorem i1317 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 65 ∨ ¬ v 66 := h.g3.c1317
theorem i1319 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 65 ∨ ¬ v 68 := h.g3.c1319
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 65 ∨ ¬ v 70 := h.g3.c1321
theorem i1323 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 65 ∨ ¬ v 72 := h.g3.c1323
theorem i1324 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 66 ∨ ¬ v 67 := h.g3.c1324
theorem i1325 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 66 ∨ ¬ v 68 := h.g3.c1325
theorem i1329 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 66 ∨ ¬ v 72 := h.g3.c1329
theorem i1330 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 67 ∨ ¬ v 68 := h.g3.c1330
theorem i1334 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 67 ∨ ¬ v 72 := h.g3.c1334
theorem i1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 68 ∨ ¬ v 70 := h.g3.c1336
theorem i1337 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 68 ∨ ¬ v 71 := h.g3.c1337
theorem i1338 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 68 ∨ ¬ v 72 := h.g3.c1338
theorem i1342 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 70 ∨ ¬ v 71 := h.g3.c1342
theorem i1343 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 70 ∨ ¬ v 72 := h.g3.c1343
theorem i1358 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 52 := h.g3.c1358
theorem i1363 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 53 := h.g3.c1363
theorem i1366 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 56 := h.g3.c1366
theorem i1368 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 55 := h.g3.c1368
theorem i1369 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 53 ∨ ¬ v 56 := h.g3.c1369
theorem i1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 57 ∨ ¬ v 58 := h.g3.c1373
theorem i1376 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 57 ∨ ¬ v 61 := h.g3.c1376
theorem i1379 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 57 ∨ ¬ v 64 := h.g3.c1379
theorem i1380 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 58 ∨ ¬ v 59 := h.g3.c1380
theorem i1381 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 58 ∨ ¬ v 60 := h.g3.c1381
theorem i1382 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 58 ∨ ¬ v 61 := h.g3.c1382
theorem i1385 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 58 ∨ ¬ v 64 := h.g3.c1385
theorem i1386 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 59 ∨ ¬ v 60 := h.g3.c1386
theorem i1387 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 59 ∨ ¬ v 61 := h.g3.c1387
theorem i1390 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 59 ∨ ¬ v 64 := h.g3.c1390
theorem i1391 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 60 ∨ ¬ v 61 := h.g3.c1391
theorem i1393 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 60 ∨ ¬ v 63 := h.g3.c1393
theorem i1396 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 61 ∨ ¬ v 63 := h.g3.c1396
theorem i1397 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 61 ∨ ¬ v 64 := h.g3.c1397
theorem i1401 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 65 ∨ ¬ v 66 := h.g3.c1401
theorem i1402 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 65 ∨ ¬ v 67 := h.g3.c1402
theorem i1404 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 65 ∨ ¬ v 69 := h.g3.c1404
theorem i1407 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 65 ∨ ¬ v 72 := h.g3.c1407
theorem i1408 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 66 ∨ ¬ v 67 := h.g3.c1408
theorem i1414 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 67 ∨ ¬ v 68 := h.g3.c1414
theorem i1415 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 67 ∨ ¬ v 69 := h.g3.c1415
theorem i1418 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 67 ∨ ¬ v 72 := h.g4.c1418
theorem i1419 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 68 ∨ ¬ v 69 := h.g4.c1419
theorem i1424 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 69 ∨ ¬ v 71 := h.g4.c1424
theorem i1425 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 69 ∨ ¬ v 72 := h.g4.c1425
theorem i1451 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 62 := h.g4.c1451
theorem i1453 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 61 ∨ ¬ v 64 := h.g4.c1453
theorem i1454 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63 := h.g4.c1454
theorem i1455 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 62 ∨ ¬ v 64 := h.g4.c1455
theorem i1456 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 64 := h.g4.c1456
theorem i1470 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 67 ∨ ¬ v 68 := h.g4.c1470
theorem i1471 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 67 ∨ ¬ v 69 := h.g4.c1471
theorem i1475 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 68 ∨ ¬ v 69 := h.g4.c1475
theorem i1477 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 55 ∨ ¬ v 68 ∨ ¬ v 71 := h.g4.c1477
theorem i1478 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 68 ∨ ¬ v 72 := h.g4.c1478
theorem i1479 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 69 ∨ ¬ v 70 := h.g4.c1479
theorem i1481 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 69 ∨ ¬ v 72 := h.g4.c1481
theorem i1483 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 70 ∨ ¬ v 72 := h.g4.c1483
theorem i1484 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 71 ∨ ¬ v 72 := h.g4.c1484
theorem i1485 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 65 ∨ ¬ v 66 := h.g4.c1485
theorem i1490 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 63 ∨ ¬ v 65 ∨ ¬ v 71 := h.g4.c1490
theorem i1491 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 64 ∨ ¬ v 65 ∨ ¬ v 72 := h.g4.c1491
theorem i1492 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 66 ∨ ¬ v 67 := h.g4.c1492
theorem i1496 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 63 ∨ ¬ v 66 ∨ ¬ v 71 := h.g4.c1496
theorem i1497 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 64 ∨ ¬ v 66 ∨ ¬ v 72 := h.g4.c1497
theorem i1498 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 67 ∨ ¬ v 68 := h.g4.c1498
theorem i1501 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 63 ∨ ¬ v 67 ∨ ¬ v 71 := h.g4.c1501
theorem i1502 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 64 ∨ ¬ v 67 ∨ ¬ v 72 := h.g4.c1502
theorem i1512 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 71 ∨ ¬ v 72 := h.g4.c1512
theorem i1513 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 74 := h.g4.c1513
theorem i1514 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 75 := h.g4.c1514
theorem i1515 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 76 := h.g4.c1515
theorem i1516 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 77 := h.g4.c1516
theorem i1517 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 78 := h.g4.c1517
theorem i1518 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 79 := h.g4.c1518
theorem i1519 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 80 := h.g4.c1519
theorem i1520 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 75 := h.g4.c1520
theorem i1521 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 76 := h.g4.c1521
theorem i1522 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 77 := h.g4.c1522
theorem i1523 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 78 := h.g4.c1523
theorem i1524 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 79 := h.g4.c1524
theorem i1525 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 80 := h.g4.c1525
theorem i1526 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 76 := h.g4.c1526
theorem i1527 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 77 := h.g4.c1527
theorem i1528 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 78 := h.g4.c1528
theorem i1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 79 := h.g4.c1529
theorem i1530 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 80 := h.g4.c1530
theorem i1531 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 77 := h.g4.c1531
theorem i1532 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 78 := h.g4.c1532
theorem i1533 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 79 := h.g4.c1533
theorem i1534 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 80 := h.g4.c1534
theorem i1535 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 78 := h.g4.c1535
theorem i1536 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 79 := h.g4.c1536
theorem i1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 80 := h.g4.c1537
theorem i1539 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 := h.g4.c1539
theorem i1540 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 80 := h.g4.c1540
theorem i1541 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 82 := h.g4.c1541
theorem i1542 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 83 := h.g4.c1542
theorem i1543 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 84 := h.g4.c1543
theorem i1544 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 85 := h.g4.c1544
theorem i1545 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 86 := h.g4.c1545
theorem i1546 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 87 := h.g4.c1546
theorem i1547 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 88 := h.g4.c1547
theorem i1548 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 83 := h.g4.c1548
theorem i1549 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 84 := h.g4.c1549
theorem i1550 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 85 := h.g4.c1550
theorem i1551 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 86 := h.g4.c1551
theorem i1552 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 87 := h.g4.c1552
theorem i1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 88 := h.g4.c1553
theorem i1554 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 84 := h.g4.c1554
theorem i1555 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 85 := h.g4.c1555
theorem i1556 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 86 := h.g4.c1556
theorem i1557 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 87 := h.g4.c1557
theorem i1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 88 := h.g4.c1558
theorem i1559 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 85 := h.g4.c1559
theorem i1560 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 86 := h.g4.c1560
theorem i1561 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 87 := h.g4.c1561
theorem i1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 88 := h.g4.c1562
theorem i1563 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 86 := h.g4.c1563
theorem i1564 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 87 := h.g4.c1564
theorem i1565 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 88 := h.g4.c1565
theorem i1567 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 88 := h.g5.c1567
theorem i1568 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 88 := h.g5.c1568
theorem i1569 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 91 := h.g5.c1569
theorem i1570 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 92 := h.g5.c1570
theorem i1571 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 93 := h.g5.c1571
theorem i1572 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 92 := h.g5.c1572
theorem i1573 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 91 ∨ ¬ v 93 := h.g5.c1573
theorem i1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 92 ∨ ¬ v 93 := h.g5.c1574
theorem i1580 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 95 ∨ v 2 := h.g5.c1580
theorem i1581 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 96 ∨ v 3 := h.g5.c1581
theorem i1582 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 97 ∨ v 4 := h.g5.c1582
theorem i1587 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 90 := h.g5.c1587
theorem i1588 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 103 ∨ v 2 := h.g5.c1588
theorem i1589 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 104 ∨ v 3 := h.g5.c1589
theorem i1590 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 105 ∨ v 4 := h.g5.c1590
theorem i1591 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 106 ∨ v 5 := h.g5.c1591
theorem i1592 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 107 ∨ v 6 := h.g5.c1592
theorem i1595 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 91 := h.g5.c1595
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ v 2 := h.g5.c1596
theorem i1597 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 112 ∨ v 3 := h.g5.c1597
theorem i1598 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 113 ∨ v 4 := h.g5.c1598
theorem i1599 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 114 ∨ v 5 := h.g5.c1599
theorem i1600 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 115 ∨ v 6 := h.g5.c1600
theorem i1603 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 92 := h.g5.c1603
theorem i1611 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 93 := h.g5.c1611
theorem i1619 (v : Nat → Prop) (h : Inputs v) : v 94 ∨ v 102 ∨ v 110 ∨ v 118 ∨ v 126 := h.g5.c1619
theorem i1621 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 95 := h.g5.c1621
theorem i1622 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ v 50 := h.g5.c1622
theorem i1623 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 90 := h.g5.c1623
theorem i1624 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 103 := h.g5.c1624
theorem i1625 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 58 := h.g5.c1625
theorem i1626 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 91 := h.g5.c1626
theorem i1627 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 111 := h.g5.c1627
theorem i1628 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 66 := h.g5.c1628
theorem i1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 92 := h.g5.c1629
theorem i1631 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 74 := h.g5.c1631
theorem i1632 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 93 := h.g5.c1632
theorem i1633 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 127 := h.g5.c1633
theorem i1634 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 82 := h.g5.c1634
theorem i1635 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 134 ∨ v 135 ∨ v 136 ∨ v 137 ∨ v 138 := h.g5.c1635
theorem i1636 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ v 89 := h.g5.c1636
theorem i1637 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 96 := h.g5.c1637
theorem i1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ v 51 := h.g5.c1638
theorem i1639 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 90 := h.g5.c1639
theorem i1640 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 104 := h.g5.c1640
theorem i1641 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 59 := h.g5.c1641
theorem i1642 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 91 := h.g5.c1642
theorem i1643 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 112 := h.g5.c1643
theorem i1644 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 67 := h.g5.c1644
theorem i1645 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 92 := h.g5.c1645
theorem i1646 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 120 := h.g5.c1646
theorem i1647 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 75 := h.g5.c1647
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 93 := h.g5.c1648
theorem i1650 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 83 := h.g5.c1650
theorem i1651 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 139 ∨ v 140 ∨ v 141 ∨ v 142 ∨ v 143 := h.g5.c1651
theorem i1652 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 89 := h.g5.c1652
theorem i1653 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 97 := h.g5.c1653
theorem i1654 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 52 := h.g5.c1654
theorem i1655 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 90 := h.g5.c1655
theorem i1656 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 105 := h.g5.c1656
theorem i1657 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 60 := h.g5.c1657
theorem i1658 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 91 := h.g5.c1658
theorem i1659 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 113 := h.g5.c1659
theorem i1660 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 68 := h.g5.c1660
theorem i1661 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ v 92 := h.g5.c1661
theorem i1663 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ v 76 := h.g5.c1663
theorem i1664 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 93 := h.g5.c1664
theorem i1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 84 := h.g5.c1666
theorem i1667 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 144 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148 := h.g5.c1667
theorem i1669 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 98 := h.g5.c1669
theorem i1670 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 53 := h.g5.c1670
theorem i1671 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 90 := h.g5.c1671
theorem i1672 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 106 := h.g5.c1672
theorem i1673 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 61 := h.g5.c1673
theorem i1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 91 := h.g5.c1674
theorem i1675 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 114 := h.g5.c1675
theorem i1676 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 69 := h.g5.c1676
theorem i1677 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 92 := h.g5.c1677
theorem i1679 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 77 := h.g5.c1679
theorem i1680 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 93 := h.g5.c1680
theorem i1682 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 85 := h.g6.c1682
theorem i1683 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 149 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 := h.g6.c1683
theorem i1686 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 54 := h.g6.c1686
theorem i1687 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 90 := h.g6.c1687
theorem i1688 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 107 := h.g6.c1688
theorem i1689 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 62 := h.g6.c1689
theorem i1690 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 91 := h.g6.c1690
theorem i1691 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 115 := h.g6.c1691
theorem i1692 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 70 := h.g6.c1692
theorem i1693 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 92 := h.g6.c1693
theorem i1695 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 78 := h.g6.c1695
theorem i1696 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 93 := h.g6.c1696
theorem i1698 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 86 := h.g6.c1698
theorem i1699 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158 := h.g6.c1699
theorem i1702 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 55 := h.g6.c1702
theorem i1703 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 90 := h.g6.c1703
theorem i1705 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 63 := h.g6.c1705
theorem i1706 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 91 := h.g6.c1706
theorem i1708 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 71 := h.g6.c1708
theorem i1709 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 92 := h.g6.c1709
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 79 := h.g6.c1711
theorem i1712 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 93 := h.g6.c1712
theorem i1714 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 87 := h.g6.c1714
theorem i1715 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 159 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163 := h.g6.c1715
theorem i1718 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ v 56 := h.g6.c1718
theorem i1719 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 90 := h.g6.c1719
theorem i1721 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 64 := h.g6.c1721
theorem i1722 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 91 := h.g6.c1722
theorem i1724 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 72 := h.g6.c1724
theorem i1725 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 92 := h.g6.c1725
theorem i1727 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 80 := h.g6.c1727
theorem i1728 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 93 := h.g6.c1728
theorem i1730 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 88 := h.g6.c1730
theorem i1731 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 164 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168 := h.g6.c1731
theorem i1732 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 111 := h.g6.c1732
theorem i1733 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 119 := h.g6.c1733
theorem i1734 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 127 := h.g6.c1734
theorem i1735 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 111 ∨ ¬ v 119 := h.g6.c1735
theorem i1736 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 111 ∨ ¬ v 127 := h.g6.c1736
theorem i1737 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 119 ∨ ¬ v 127 := h.g6.c1737
theorem i1738 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 111 ∨ ¬ v 119 := h.g6.c1738
theorem i1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 111 ∨ ¬ v 127 := h.g6.c1739
theorem i1742 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 95 := h.g6.c1742
theorem i1743 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 89 ∨ v 9 := h.g6.c1743
theorem i1744 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 96 ∨ v 11 := h.g6.c1744
theorem i1745 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 97 ∨ v 12 := h.g6.c1745
theorem i1750 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 103 := h.g6.c1750
theorem i1751 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 90 ∨ v 9 := h.g6.c1751
theorem i1752 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 104 ∨ v 11 := h.g6.c1752
theorem i1753 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 105 ∨ v 12 := h.g6.c1753
theorem i1754 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 106 ∨ v 13 := h.g6.c1754
theorem i1755 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 107 ∨ v 14 := h.g6.c1755
theorem i1758 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 111 := h.g6.c1758
theorem i1759 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 91 ∨ v 9 := h.g6.c1759
theorem i1760 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 112 ∨ v 11 := h.g6.c1760
theorem i1761 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 113 ∨ v 12 := h.g6.c1761
theorem i1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 114 ∨ v 13 := h.g6.c1762
theorem i1763 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 115 ∨ v 14 := h.g6.c1763
theorem i1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 119 := h.g6.c1766
theorem i1774 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 127 := h.g6.c1774
theorem i1782 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ v 170 ∨ v 171 ∨ v 172 ∨ v 173 := h.g6.c1782
theorem i1783 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 95 := h.g6.c1783
theorem i1784 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 89 := h.g6.c1784
theorem i1786 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 103 := h.g6.c1786
theorem i1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 90 := h.g6.c1787
theorem i1788 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 57 := h.g6.c1788
theorem i1789 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 111 := h.g6.c1789
theorem i1790 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 91 := h.g6.c1790
theorem i1791 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 65 := h.g6.c1791
theorem i1792 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 119 := h.g6.c1792
theorem i1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 73 := h.g6.c1794
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 127 := h.g6.c1795
theorem i1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 93 := h.g6.c1796
theorem i1797 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 81 := h.g6.c1797
theorem i1798 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 174 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 := h.g6.c1798
theorem i1799 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 95 := h.g6.c1799
theorem i1800 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 96 := h.g6.c1800
theorem i1801 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 51 := h.g6.c1801
theorem i1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 103 := h.g6.c1802
theorem i1803 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 104 := h.g6.c1803
theorem i1804 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 59 := h.g7.c1804
theorem i1805 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 111 := h.g7.c1805
theorem i1806 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 112 := h.g7.c1806
theorem i1807 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 67 := h.g7.c1807
theorem i1808 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 119 := h.g7.c1808
theorem i1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 75 := h.g7.c1810
theorem i1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 127 := h.g7.c1811
theorem i1813 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 83 := h.g7.c1813
theorem i1814 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 179 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183 := h.g7.c1814
theorem i1815 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 95 := h.g7.c1815
theorem i1816 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 97 := h.g7.c1816
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 52 := h.g7.c1817
theorem i1818 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 103 := h.g7.c1818
theorem i1819 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 105 := h.g7.c1819
theorem i1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 60 := h.g7.c1820
theorem i1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 111 := h.g7.c1821
theorem i1822 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 113 := h.g7.c1822
theorem i1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 68 := h.g7.c1823
theorem i1824 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 119 := h.g7.c1824
theorem i1826 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 76 := h.g7.c1826
theorem i1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 127 := h.g7.c1827
theorem i1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 84 := h.g7.c1829
theorem i1830 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 184 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 := h.g7.c1830
theorem i1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 98 := h.g7.c1832
theorem i1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 53 := h.g7.c1833
theorem i1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 103 := h.g7.c1834
theorem i1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 106 := h.g7.c1835
theorem i1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 61 := h.g7.c1836
theorem i1837 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 111 := h.g7.c1837
theorem i1838 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 114 := h.g7.c1838
theorem i1839 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 69 := h.g7.c1839
theorem i1840 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 119 := h.g7.c1840
theorem i1841 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 122 := h.g7.c1841
theorem i1842 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 77 := h.g7.c1842
theorem i1843 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 127 := h.g7.c1843
theorem i1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 130 := h.g7.c1844
theorem i1845 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 85 := h.g7.c1845
theorem i1846 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 := h.g7.c1846
theorem i1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 95 := h.g7.c1847
theorem i1848 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 99 := h.g7.c1848
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 54 := h.g7.c1849
theorem i1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 103 := h.g7.c1850
theorem i1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 107 := h.g7.c1851
theorem i1852 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 62 := h.g7.c1852
theorem i1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 111 := h.g7.c1853
theorem i1854 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 115 := h.g7.c1854
theorem i1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 70 := h.g7.c1855
theorem i1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 119 := h.g7.c1856
theorem i1858 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 78 := h.g7.c1858
theorem i1859 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 127 := h.g7.c1859
theorem i1860 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 131 := h.g7.c1860
theorem i1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 86 := h.g7.c1861
theorem i1862 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 := h.g7.c1862
theorem i1865 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 55 := h.g7.c1865
theorem i1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 103 := h.g7.c1866
theorem i1868 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 63 := h.g7.c1868
theorem i1869 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 111 := h.g7.c1869
theorem i1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 71 := h.g7.c1871
theorem i1872 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 119 := h.g7.c1872
theorem i1874 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 79 := h.g7.c1874
theorem i1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 127 := h.g7.c1875
theorem i1877 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 87 := h.g7.c1877
theorem i1878 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 199 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 := h.g7.c1878
theorem i1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 56 := h.g7.c1881
theorem i1882 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 103 := h.g7.c1882
theorem i1885 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 111 := h.g7.c1885
theorem i1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 72 := h.g7.c1887
theorem i1888 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 119 := h.g7.c1888
theorem i1890 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 80 := h.g7.c1890
theorem i1893 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 88 := h.g7.c1893
theorem i1894 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 204 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 := h.g7.c1894
theorem i1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 112 := h.g7.c1895
theorem i1896 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 120 := h.g7.c1896
theorem i1897 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 128 := h.g7.c1897
theorem i1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 112 ∨ ¬ v 120 := h.g7.c1898
theorem i1899 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 112 ∨ ¬ v 128 := h.g7.c1899
theorem i1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 120 ∨ ¬ v 128 := h.g7.c1900
theorem i1901 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 112 ∨ ¬ v 120 := h.g7.c1901
theorem i1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 112 ∨ ¬ v 128 := h.g7.c1902
theorem i1903 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 120 ∨ ¬ v 128 := h.g7.c1903
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 96 := h.g8.c1905
theorem i1906 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 89 ∨ v 17 := h.g8.c1906
theorem i1907 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 95 ∨ v 18 := h.g8.c1907
theorem i1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 97 ∨ v 20 := h.g8.c1908
theorem i1913 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 104 := h.g8.c1913
theorem i1914 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 90 ∨ v 17 := h.g8.c1914
theorem i1915 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 103 ∨ v 18 := h.g8.c1915
theorem i1916 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 105 ∨ v 20 := h.g8.c1916
theorem i1917 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 106 ∨ v 21 := h.g8.c1917
theorem i1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 107 ∨ v 22 := h.g8.c1918
theorem i1921 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 112 := h.g8.c1921
theorem i1922 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 91 ∨ v 17 := h.g8.c1922
theorem i1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 111 ∨ v 18 := h.g8.c1923
theorem i1924 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 113 ∨ v 20 := h.g8.c1924
theorem i1925 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 114 ∨ v 21 := h.g8.c1925
theorem i1926 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 115 ∨ v 22 := h.g8.c1926
theorem i1929 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 120 := h.g8.c1929
theorem i1932 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 121 ∨ v 20 := h.g8.c1932
theorem i1933 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 122 ∨ v 21 := h.g8.c1933
theorem i1934 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 123 ∨ v 22 := h.g8.c1934
theorem i1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 128 := h.g8.c1937
theorem i1941 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 130 ∨ v 21 := h.g8.c1941
theorem i1942 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 131 ∨ v 22 := h.g8.c1942
theorem i1945 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213 := h.g8.c1945
theorem i1946 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 96 := h.g8.c1946
theorem i1947 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ ¬ v 89 := h.g8.c1947
theorem i1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 104 := h.g8.c1949
theorem i1950 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 90 := h.g8.c1950
theorem i1951 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 57 := h.g8.c1951
theorem i1952 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 112 := h.g8.c1952
theorem i1953 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 91 := h.g8.c1953
theorem i1954 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 65 := h.g8.c1954
theorem i1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 120 := h.g8.c1955
theorem i1956 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 92 := h.g8.c1956
theorem i1957 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 73 := h.g8.c1957
theorem i1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 128 := h.g8.c1958
theorem i1959 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 93 := h.g8.c1959
theorem i1960 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 81 := h.g8.c1960
theorem i1961 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 214 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218 := h.g8.c1961
theorem i1962 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 96 := h.g8.c1962
theorem i1963 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 95 := h.g8.c1963
theorem i1965 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 104 := h.g8.c1965
theorem i1966 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 103 := h.g8.c1966
theorem i1967 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 58 := h.g8.c1967
theorem i1968 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 112 := h.g8.c1968
theorem i1969 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 111 := h.g8.c1969
theorem i1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 66 := h.g8.c1970
theorem i1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 120 := h.g8.c1971
theorem i1972 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 119 := h.g8.c1972
theorem i1973 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 74 := h.g8.c1973
theorem i1974 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 128 := h.g8.c1974
theorem i1975 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 127 := h.g8.c1975
theorem i1976 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 82 := h.g8.c1976
theorem i1977 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 219 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223 := h.g8.c1977
theorem i1978 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 96 := h.g8.c1978
theorem i1979 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 97 := h.g8.c1979
theorem i1980 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 52 := h.g8.c1980
theorem i1981 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 104 := h.g8.c1981
theorem i1982 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 105 := h.g8.c1982
theorem i1983 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 60 := h.g8.c1983
theorem i1984 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 112 := h.g8.c1984
theorem i1985 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 113 := h.g8.c1985
theorem i1986 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 68 := h.g8.c1986
theorem i1987 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 120 := h.g8.c1987
theorem i1988 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 121 := h.g8.c1988
theorem i1989 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 76 := h.g8.c1989
theorem i1990 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 128 := h.g8.c1990
theorem i1991 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 129 := h.g8.c1991
theorem i1992 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 84 := h.g8.c1992
theorem i1993 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 224 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 := h.g8.c1993
theorem i1994 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 96 := h.g8.c1994
theorem i1995 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 98 := h.g8.c1995
theorem i1996 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 53 := h.g8.c1996
theorem i1997 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 104 := h.g8.c1997
theorem i1998 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 106 := h.g8.c1998
theorem i1999 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 61 := h.g8.c1999
theorem i2000 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 112 := h.g8.c2000
theorem i2001 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 114 := h.g8.c2001
theorem i2002 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 69 := h.g8.c2002
theorem i2003 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 120 := h.g8.c2003
theorem i2005 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 77 := h.g9.c2005
theorem i2006 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 128 := h.g9.c2006
theorem i2007 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 130 := h.g9.c2007
theorem i2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 85 := h.g9.c2008
theorem i2009 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 229 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 := h.g9.c2009
theorem i2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 96 := h.g9.c2010
theorem i2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 99 := h.g9.c2011
theorem i2012 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 54 := h.g9.c2012
theorem i2013 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 104 := h.g9.c2013
theorem i2014 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 107 := h.g9.c2014
theorem i2015 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 62 := h.g9.c2015
theorem i2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 112 := h.g9.c2016
theorem i2017 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 115 := h.g9.c2017
theorem i2018 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 70 := h.g9.c2018
theorem i2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 120 := h.g9.c2019
theorem i2021 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 78 := h.g9.c2021
theorem i2022 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 128 := h.g9.c2022
theorem i2023 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ ¬ v 131 := h.g9.c2023
theorem i2024 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 86 := h.g9.c2024
theorem i2025 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 234 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 := h.g9.c2025
theorem i2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 96 := h.g9.c2026
theorem i2028 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 55 := h.g9.c2028
theorem i2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 104 := h.g9.c2029
theorem i2031 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 63 := h.g9.c2031
theorem i2032 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 112 := h.g9.c2032
theorem i2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 71 := h.g9.c2034
theorem i2035 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 120 := h.g9.c2035
theorem i2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 79 := h.g9.c2037
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 128 := h.g9.c2038
theorem i2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 87 := h.g9.c2040
theorem i2041 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 239 ∨ v 240 ∨ v 241 ∨ v 242 ∨ v 243 := h.g9.c2041
theorem i2042 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 96 := h.g9.c2042
theorem i2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 56 := h.g9.c2044
theorem i2045 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 104 := h.g9.c2045
theorem i2047 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 64 := h.g9.c2047
theorem i2048 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 112 := h.g9.c2048
theorem i2050 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 72 := h.g9.c2050
theorem i2051 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 120 := h.g9.c2051
theorem i2053 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 80 := h.g9.c2053
theorem i2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 128 := h.g9.c2054
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 88 := h.g9.c2056
theorem i2057 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 244 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 := h.g9.c2057
theorem i2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 105 ∨ ¬ v 113 := h.g9.c2058
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 113 ∨ ¬ v 121 := h.g9.c2061
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 113 ∨ ¬ v 129 := h.g9.c2062
theorem i2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 121 ∨ ¬ v 129 := h.g9.c2063
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 113 ∨ ¬ v 121 := h.g9.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 113 ∨ ¬ v 129 := h.g9.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 121 ∨ ¬ v 129 := h.g9.c2066
theorem i2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 121 ∨ ¬ v 129 := h.g9.c2067
theorem i2068 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 97 := h.g9.c2068
theorem i2069 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 89 ∨ v 25 := h.g9.c2069
theorem i2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 95 ∨ v 26 := h.g9.c2070
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 105 := h.g9.c2076
theorem i2077 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 90 ∨ v 25 := h.g9.c2077
theorem i2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 103 ∨ v 26 := h.g9.c2078
theorem i2079 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 104 ∨ v 27 := h.g9.c2079
theorem i2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 106 ∨ v 29 := h.g9.c2080
theorem i2081 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 107 ∨ v 30 := h.g9.c2081
theorem i2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 113 := h.g9.c2084
theorem i2085 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 91 ∨ v 25 := h.g9.c2085
theorem i2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 111 ∨ v 26 := h.g9.c2086
theorem i2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 112 ∨ v 27 := h.g9.c2087
theorem i2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 114 ∨ v 29 := h.g9.c2088
theorem i2089 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 115 ∨ v 30 := h.g9.c2089
theorem i2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 121 := h.g9.c2092
theorem i2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 120 ∨ v 27 := h.g9.c2095
theorem i2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 122 ∨ v 29 := h.g9.c2096
theorem i2097 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 123 ∨ v 30 := h.g9.c2097
theorem i2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 129 := h.g9.c2100
theorem i2101 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 93 ∨ v 25 := h.g9.c2101
theorem i2102 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 127 ∨ v 26 := h.g9.c2102
theorem i2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 128 ∨ v 27 := h.g9.c2103
theorem i2104 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 130 ∨ v 29 := h.g9.c2104
theorem i2105 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 131 ∨ v 30 := h.g9.c2105
theorem i2108 (v : Nat → Prop) (h : Inputs v) : v 249 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253 := h.g9.c2108
theorem i2109 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 97 := h.g9.c2109
theorem i2110 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ ¬ v 89 := h.g9.c2110
theorem i2112 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 105 := h.g9.c2112
theorem i2113 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 90 := h.g9.c2113
theorem i2114 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 57 := h.g10.c2114
theorem i2115 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 113 := h.g10.c2115
theorem i2116 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 91 := h.g10.c2116
theorem i2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 65 := h.g10.c2117
theorem i2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 121 := h.g10.c2118
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 92 := h.g10.c2119
theorem i2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 73 := h.g10.c2120
theorem i2121 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 129 := h.g10.c2121
theorem i2122 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 93 := h.g10.c2122
theorem i2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 81 := h.g10.c2123
theorem i2124 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 := h.g10.c2124
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 97 := h.g10.c2125
theorem i2126 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 95 := h.g10.c2126
theorem i2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 105 := h.g10.c2128
theorem i2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 103 := h.g10.c2129
theorem i2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 58 := h.g10.c2130
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 113 := h.g10.c2131
theorem i2132 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 111 := h.g10.c2132
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 66 := h.g10.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 121 := h.g10.c2134
theorem i2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 74 := h.g10.c2136
theorem i2137 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 129 := h.g10.c2137
theorem i2138 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 127 := h.g10.c2138
theorem i2139 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 82 := h.g10.c2139
theorem i2140 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 259 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 := h.g10.c2140
theorem i2141 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 97 := h.g10.c2141
theorem i2142 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 96 := h.g10.c2142
theorem i2144 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 105 := h.g10.c2144
theorem i2145 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 104 := h.g10.c2145
theorem i2146 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 59 := h.g10.c2146
theorem i2147 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 113 := h.g10.c2147
theorem i2148 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 112 := h.g10.c2148
theorem i2149 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 67 := h.g10.c2149
theorem i2150 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 121 := h.g10.c2150
theorem i2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 120 := h.g10.c2151
theorem i2152 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 75 := h.g10.c2152
theorem i2153 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 129 := h.g10.c2153
theorem i2154 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 128 := h.g10.c2154
theorem i2155 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 83 := h.g10.c2155
theorem i2156 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 264 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 := h.g10.c2156
theorem i2157 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 97 := h.g10.c2157
theorem i2158 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 98 := h.g10.c2158
theorem i2159 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 53 := h.g10.c2159
theorem i2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 105 := h.g10.c2160
theorem i2161 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 106 := h.g10.c2161
theorem i2162 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 61 := h.g10.c2162
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 113 := h.g10.c2163
theorem i2164 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 114 := h.g10.c2164
theorem i2165 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 69 := h.g10.c2165
theorem i2166 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 121 := h.g10.c2166
theorem i2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 122 := h.g10.c2167
theorem i2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 77 := h.g10.c2168
theorem i2169 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 129 := h.g10.c2169
theorem i2170 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 130 := h.g10.c2170
theorem i2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 85 := h.g10.c2171
theorem i2172 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 269 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273 := h.g10.c2172
theorem i2173 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 97 := h.g10.c2173
theorem i2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 54 := h.g10.c2175
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 105 := h.g10.c2176
theorem i2177 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 107 := h.g10.c2177
theorem i2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 62 := h.g10.c2178
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 113 := h.g10.c2179
theorem i2180 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 115 := h.g10.c2180
theorem i2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 70 := h.g10.c2181
theorem i2182 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 121 := h.g10.c2182
theorem i2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 123 := h.g10.c2183
theorem i2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 78 := h.g10.c2184
theorem i2185 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 129 := h.g10.c2185
theorem i2186 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 131 := h.g10.c2186
theorem i2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 86 := h.g10.c2187
theorem i2188 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 274 ∨ v 275 ∨ v 276 ∨ v 277 ∨ v 278 := h.g10.c2188
theorem i2189 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 97 := h.g10.c2189
theorem i2192 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 105 := h.g10.c2192
theorem i2194 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 63 := h.g10.c2194
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 113 := h.g10.c2195
theorem i2197 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 71 := h.g10.c2197
theorem i2198 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 121 := h.g10.c2198
theorem i2200 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 79 := h.g10.c2200
theorem i2201 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 129 := h.g10.c2201
theorem i2203 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 87 := h.g10.c2203
theorem i2204 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 279 ∨ v 280 ∨ v 281 ∨ v 282 ∨ v 283 := h.g11.c2204
theorem i2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 97 := h.g11.c2205
theorem i2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 64 := h.g11.c2210
theorem i2211 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 113 := h.g11.c2211
theorem i2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 72 := h.g11.c2213
theorem i2214 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 121 := h.g11.c2214
theorem i2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 80 := h.g11.c2216
theorem i2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 129 := h.g11.c2217
theorem i2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 88 := h.g11.c2219
theorem i2220 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 284 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288 := h.g11.c2220
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 106 ∨ ¬ v 114 := h.g11.c2221
theorem i2222 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 106 ∨ ¬ v 122 := h.g11.c2222
theorem i2224 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 114 ∨ ¬ v 122 := h.g11.c2224
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 114 ∨ ¬ v 130 := h.g11.c2225
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 114 ∨ ¬ v 122 := h.g11.c2227
theorem i2228 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 114 ∨ ¬ v 130 := h.g11.c2228
theorem i2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 122 ∨ ¬ v 130 := h.g11.c2229
theorem i2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 122 ∨ ¬ v 130 := h.g11.c2230
theorem i2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 98 := h.g11.c2231
theorem i2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 89 ∨ v 33 := h.g11.c2232
theorem i2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 95 ∨ v 34 := h.g11.c2233
theorem i2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 106 := h.g11.c2239
theorem i2240 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 90 ∨ v 33 := h.g11.c2240
theorem i2241 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 103 ∨ v 34 := h.g11.c2241
theorem i2242 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 104 ∨ v 35 := h.g11.c2242
theorem i2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 105 ∨ v 36 := h.g11.c2243
theorem i2244 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 107 ∨ v 38 := h.g11.c2244
theorem i2247 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 114 := h.g11.c2247
theorem i2248 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 91 ∨ v 33 := h.g11.c2248
theorem i2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 111 ∨ v 34 := h.g11.c2249
theorem i2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 112 ∨ v 35 := h.g11.c2250
theorem i2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 113 ∨ v 36 := h.g11.c2251
theorem i2252 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 115 ∨ v 38 := h.g11.c2252
theorem i2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 122 := h.g11.c2255
theorem i2256 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 92 ∨ v 33 := h.g11.c2256
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 119 ∨ v 34 := h.g11.c2257
theorem i2260 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 123 ∨ v 38 := h.g11.c2260
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 130 := h.g11.c2263
theorem i2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 131 ∨ v 38 := h.g11.c2268
theorem i2271 (v : Nat → Prop) (h : Inputs v) : v 289 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293 := h.g11.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 98 := h.g11.c2272
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 89 := h.g11.c2273
theorem i2275 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 106 := h.g11.c2275
theorem i2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 90 := h.g11.c2276
theorem i2277 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 57 := h.g11.c2277
theorem i2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 114 := h.g11.c2278
theorem i2279 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 91 := h.g11.c2279
theorem i2280 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 65 := h.g11.c2280
theorem i2281 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 122 := h.g11.c2281
theorem i2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 73 := h.g11.c2283
theorem i2284 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 130 := h.g11.c2284
theorem i2286 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 81 := h.g11.c2286
theorem i2287 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 294 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 := h.g11.c2287
theorem i2288 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 98 := h.g11.c2288
theorem i2289 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 95 := h.g11.c2289
theorem i2291 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 106 := h.g11.c2291
theorem i2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 103 := h.g11.c2292
theorem i2293 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 58 := h.g11.c2293
theorem i2294 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 114 := h.g11.c2294
theorem i2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 111 := h.g11.c2295
theorem i2296 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 66 := h.g11.c2296
theorem i2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 122 := h.g11.c2297
theorem i2299 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 74 := h.g11.c2299
theorem i2300 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 130 := h.g11.c2300
theorem i2302 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 82 := h.g11.c2302
theorem i2303 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 299 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 := h.g11.c2303
theorem i2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 98 := h.g11.c2304
theorem i2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 96 := h.g11.c2305
theorem i2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 106 := h.g11.c2307
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 104 := h.g11.c2308
theorem i2309 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 59 := h.g11.c2309
theorem i2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 114 := h.g11.c2310
theorem i2311 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 112 := h.g11.c2311
theorem i2312 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 67 := h.g11.c2312
theorem i2313 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 122 := h.g11.c2313
theorem i2314 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 120 := h.g11.c2314
theorem i2315 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 75 := h.g11.c2315
theorem i2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 130 := h.g11.c2316
theorem i2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 83 := h.g11.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 304 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308 := h.g11.c2319
theorem i2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 98 := h.g12.c2320
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 97 := h.g12.c2321
theorem i2323 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 106 := h.g12.c2323
theorem i2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 105 := h.g12.c2324
theorem i2325 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 60 := h.g12.c2325
theorem i2326 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 114 := h.g12.c2326
theorem i2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 113 := h.g12.c2327
theorem i2328 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 68 := h.g12.c2328
theorem i2329 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 122 := h.g12.c2329
theorem i2330 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 121 := h.g12.c2330
theorem i2331 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 76 := h.g12.c2331
theorem i2332 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 130 := h.g12.c2332
theorem i2333 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 129 := h.g12.c2333
theorem i2334 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 84 := h.g12.c2334
theorem i2335 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 309 ∨ v 310 ∨ v 311 ∨ v 312 ∨ v 313 := h.g12.c2335
theorem i2336 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 98 := h.g12.c2336
theorem i2338 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 54 := h.g12.c2338
theorem i2339 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 106 := h.g12.c2339
theorem i2340 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 107 := h.g12.c2340
theorem i2341 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 62 := h.g12.c2341
theorem i2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 114 := h.g12.c2342
theorem i2343 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 115 := h.g12.c2343
theorem i2344 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 70 := h.g12.c2344
theorem i2345 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 122 := h.g12.c2345
theorem i2347 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 78 := h.g12.c2347
theorem i2348 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 130 := h.g12.c2348
theorem i2349 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ ¬ v 131 := h.g12.c2349
theorem i2350 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 86 := h.g12.c2350
theorem i2351 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 314 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318 := h.g12.c2351
theorem i2352 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 98 := h.g12.c2352
theorem i2354 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 55 := h.g12.c2354
theorem i2355 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 106 := h.g12.c2355
theorem i2357 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 63 := h.g12.c2357
theorem i2358 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 114 := h.g12.c2358
theorem i2360 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 71 := h.g12.c2360
theorem i2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 122 := h.g12.c2361
theorem i2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 79 := h.g12.c2363
theorem i2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 87 := h.g12.c2366
theorem i2367 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 319 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 := h.g12.c2367
theorem i2368 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 98 := h.g12.c2368
theorem i2371 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 106 := h.g12.c2371
theorem i2373 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 64 := h.g12.c2373
theorem i2374 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 114 := h.g12.c2374
theorem i2376 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 72 := h.g12.c2376
theorem i2379 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 80 := h.g12.c2379
theorem i2380 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 130 := h.g12.c2380
theorem i2382 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 88 := h.g12.c2382
theorem i2383 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 324 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328 := h.g12.c2383
theorem i2386 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 107 ∨ ¬ v 131 := h.g12.c2386
theorem i2390 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 115 ∨ ¬ v 123 := h.g12.c2390
theorem i2391 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 115 ∨ ¬ v 131 := h.g12.c2391
theorem i2392 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 123 ∨ ¬ v 131 := h.g12.c2392
theorem i2393 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 123 ∨ ¬ v 131 := h.g12.c2393
theorem i2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 99 := h.g12.c2394
theorem i2395 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 89 ∨ v 41 := h.g12.c2395
theorem i2396 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 95 ∨ v 42 := h.g12.c2396
theorem i2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 96 ∨ v 43 := h.g12.c2397
theorem i2402 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 107 := h.g12.c2402
theorem i2403 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 90 ∨ v 41 := h.g12.c2403
theorem i2404 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 103 ∨ v 42 := h.g12.c2404
theorem i2406 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 105 ∨ v 44 := h.g12.c2406
theorem i2411 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 91 ∨ v 41 := h.g12.c2411
theorem i2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 111 ∨ v 42 := h.g12.c2412
theorem i2413 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 112 ∨ v 43 := h.g12.c2413
theorem i2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 113 ∨ v 44 := h.g12.c2414
theorem i2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 123 := h.g12.c2418
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 119 ∨ v 42 := h.g12.c2420
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 120 ∨ v 43 := h.g12.c2421
theorem i2422 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 121 ∨ v 44 := h.g12.c2422
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 122 ∨ v 45 := h.g12.c2423
theorem i2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 131 := h.g12.c2426
theorem i2429 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 128 ∨ v 43 := h.g12.c2429
theorem i2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 130 ∨ v 45 := h.g12.c2431
theorem i2434 (v : Nat → Prop) (h : Inputs v) : v 329 ∨ v 330 ∨ v 331 ∨ v 332 ∨ v 333 := h.g12.c2434
theorem i2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 99 := h.g12.c2435
theorem i2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 89 := h.g12.c2436
theorem i2438 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 107 := h.g12.c2438
theorem i2439 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 90 := h.g12.c2439
theorem i2440 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 57 := h.g12.c2440
theorem i2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 115 := h.g12.c2441
theorem i2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 91 := h.g13.c2442
theorem i2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 65 := h.g13.c2443
theorem i2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 123 := h.g13.c2444
theorem i2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 73 := h.g13.c2446
theorem i2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 131 := h.g13.c2447
theorem i2449 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 81 := h.g13.c2449
theorem i2450 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 334 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 := h.g13.c2450
theorem i2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 99 := h.g13.c2451
theorem i2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 95 := h.g13.c2452
theorem i2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 107 := h.g13.c2454
theorem i2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 103 := h.g13.c2455
theorem i2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 58 := h.g13.c2456
theorem i2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 115 := h.g13.c2457
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 111 := h.g13.c2458
theorem i2459 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 66 := h.g13.c2459
theorem i2460 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 123 := h.g13.c2460
theorem i2462 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 74 := h.g13.c2462
theorem i2463 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 131 := h.g13.c2463
theorem i2465 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 82 := h.g13.c2465
theorem i2466 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 339 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 := h.g13.c2466
theorem i2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 99 := h.g13.c2467
theorem i2468 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 96 := h.g13.c2468
theorem i2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 107 := h.g13.c2470
theorem i2471 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 104 := h.g13.c2471
theorem i2472 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 59 := h.g13.c2472
theorem i2473 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 115 := h.g13.c2473
theorem i2474 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 112 := h.g13.c2474
theorem i2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 67 := h.g13.c2475
theorem i2476 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 123 := h.g13.c2476
theorem i2477 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 120 := h.g13.c2477
theorem i2478 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 75 := h.g13.c2478
theorem i2479 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 131 := h.g13.c2479
theorem i2480 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 128 := h.g13.c2480
theorem i2481 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 83 := h.g13.c2481
theorem i2482 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 344 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 := h.g13.c2482
theorem i2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 99 := h.g13.c2483
theorem i2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 97 := h.g13.c2484
theorem i2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 107 := h.g13.c2486
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 105 := h.g13.c2487
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 60 := h.g13.c2488
theorem i2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 115 := h.g13.c2489
theorem i2490 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 113 := h.g13.c2490
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 68 := h.g13.c2491
theorem i2492 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 123 := h.g13.c2492
theorem i2493 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 121 := h.g13.c2493
theorem i2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 76 := h.g13.c2494
theorem i2495 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 131 := h.g13.c2495
theorem i2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 129 := h.g13.c2496
theorem i2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 84 := h.g13.c2497
theorem i2498 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 := h.g13.c2498
theorem i2499 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 99 := h.g13.c2499
theorem i2500 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 98 := h.g13.c2500
theorem i2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 107 := h.g13.c2502
theorem i2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 106 := h.g13.c2503
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 61 := h.g13.c2504
theorem i2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 115 := h.g13.c2505
theorem i2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 114 := h.g13.c2506
theorem i2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 69 := h.g13.c2507
theorem i2508 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 123 := h.g13.c2508
theorem i2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 122 := h.g13.c2509
theorem i2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 77 := h.g13.c2510
theorem i2511 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 131 := h.g13.c2511
theorem i2512 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 130 := h.g13.c2512
theorem i2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 85 := h.g13.c2513
theorem i2514 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 354 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 := h.g13.c2514
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 99 := h.g13.c2515
theorem i2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 107 := h.g13.c2518
theorem i2520 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 63 := h.g13.c2520
theorem i2521 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 115 := h.g13.c2521
theorem i2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 71 := h.g13.c2523
theorem i2524 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 123 := h.g13.c2524
theorem i2526 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 79 := h.g13.c2526
theorem i2527 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 131 := h.g13.c2527
theorem i2529 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 87 := h.g13.c2529
theorem i2530 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 359 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 := h.g13.c2530
theorem i2531 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 99 := h.g13.c2531
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 107 := h.g13.c2534
theorem i2536 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 64 := h.g13.c2536
theorem i2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 115 := h.g13.c2537
theorem i2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 72 := h.g13.c2539
theorem i2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 80 := h.g14.c2542
theorem i2543 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 131 := h.g14.c2543
theorem i2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 88 := h.g14.c2545
theorem i2546 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 364 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368 := h.g14.c2546
theorem i2547 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 89 := h.g14.c2547
theorem i2548 (v : Nat → Prop) (h : Inputs v) : v 89 ∨ v 95 ∨ ¬ v 103 ∨ v 90 := h.g14.c2548
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 103 ∨ v 90 := h.g14.c2549
theorem i2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ v 90 ∨ v 103 ∨ ¬ v 111 ∨ v 91 := h.g14.c2552
theorem i2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ v 90 ∨ v 103 ∨ v 91 ∨ v 111 ∨ ¬ v 119 ∨ v 92 := h.g14.c2558
theorem i2578 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 95 := h.g14.c2578
theorem i2579 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 96 ∨ ¬ v 104 ∨ v 103 := h.g14.c2579
theorem i2580 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 104 ∨ v 103 := h.g14.c2580
theorem i2582 (v : Nat → Prop) (h : Inputs v) : v 95 ∨ v 96 ∨ ¬ v 103 ∨ ¬ v 104 ∨ ¬ v 112 ∨ v 111 := h.g14.c2582
theorem i2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ v 103 ∨ v 104 ∨ ¬ v 112 ∨ v 111 := h.g14.c2583
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ v 103 ∨ v 104 ∨ v 111 ∨ v 112 ∨ ¬ v 120 ∨ v 119 := h.g14.c2589
theorem i2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ v 96 := h.g14.c2609
theorem i2610 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 97 ∨ ¬ v 105 ∨ v 104 := h.g14.c2610
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 105 ∨ v 104 := h.g14.c2611
theorem i2612 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 97 ∨ v 104 ∨ v 105 ∨ ¬ v 113 ∨ v 112 := h.g14.c2612
theorem i2613 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 97 ∨ ¬ v 104 ∨ ¬ v 105 ∨ ¬ v 113 ∨ v 112 := h.g14.c2613
theorem i2614 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ v 104 ∨ v 105 ∨ ¬ v 113 ∨ v 112 := h.g14.c2614
theorem i2618 (v : Nat → Prop) (h : Inputs v) : v 96 ∨ v 97 ∨ ¬ v 104 ∨ ¬ v 105 ∨ v 112 ∨ v 113 ∨ ¬ v 121 ∨ v 120 := h.g14.c2618
theorem i2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 97 := h.g14.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : v 97 ∨ v 98 ∨ ¬ v 106 ∨ v 105 := h.g14.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 106 ∨ v 105 := h.g14.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : v 97 ∨ v 98 ∨ v 105 ∨ v 106 ∨ ¬ v 114 ∨ v 113 := h.g14.c2643
theorem i2644 (v : Nat → Prop) (h : Inputs v) : v 97 ∨ v 98 ∨ ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 114 ∨ v 113 := h.g14.c2644
theorem i2645 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ v 105 ∨ v 106 ∨ ¬ v 114 ∨ v 113 := h.g14.c2645
theorem i2649 (v : Nat → Prop) (h : Inputs v) : v 97 ∨ v 98 ∨ ¬ v 105 ∨ ¬ v 106 ∨ v 113 ∨ v 114 ∨ ¬ v 122 ∨ v 121 := h.g14.c2649
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 98 := h.g14.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 99 ∨ ¬ v 107 ∨ v 106 := h.g14.c2672
theorem i2674 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ ¬ v 115 ∨ v 114 := h.g14.c2674
theorem i2675 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 99 ∨ ¬ v 106 ∨ ¬ v 107 ∨ ¬ v 115 ∨ v 114 := h.g14.c2675
theorem i2679 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ ¬ v 114 ∨ ¬ v 115 ∨ ¬ v 123 ∨ v 122 := h.g14.c2679
theorem i2680 (v : Nat → Prop) (h : Inputs v) : v 98 ∨ v 99 ∨ ¬ v 106 ∨ ¬ v 107 ∨ v 114 ∨ v 115 ∨ ¬ v 123 ∨ v 122 := h.g14.c2680
theorem i2758 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 := h.g14.c2758
theorem i2759 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 41 := h.g14.c2759
theorem i2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 57 := h.g14.c2761
theorem i2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 65 := h.g14.c2762
theorem i2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 41 := h.g14.c2763
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 57 := h.g14.c2765
theorem i2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 65 := h.g14.c2766
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 57 := h.g14.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 65 := h.g14.c2769
theorem i2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 65 := h.g14.c2772
theorem i2773 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41 := h.g14.c2773
theorem i2776 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 65 := h.g14.c2776
theorem i2778 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 57 := h.g14.c2778
theorem i2779 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 65 := h.g14.c2779
theorem i2782 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 65 := h.g14.c2782
theorem i2784 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 57 := h.g14.c2784
theorem i2785 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 65 := h.g14.c2785
theorem i2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 65 := h.g14.c2791
theorem i2793 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41 := h.g14.c2793
theorem i2796 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 65 := h.g14.c2796
theorem i2799 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 65 := h.g14.c2799
theorem i2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 65 := h.g14.c2805
theorem i2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 65 := h.g14.c2811
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 57 := h.g14.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 65 := h.g14.c2815
theorem i2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 65 := h.g14.c2818
theorem i2849 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 := h.g14.c2849
theorem i2850 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 42 := h.g14.c2850
theorem i2852 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 58 := h.g14.c2852
theorem i2853 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 66 := h.g14.c2853
theorem i2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 42 := h.g14.c2854
theorem i2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 58 := h.g14.c2856
theorem i2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 66 := h.g14.c2857
theorem i2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 58 := h.g14.c2859
theorem i2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 66 := h.g14.c2860
theorem i2863 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 66 := h.g14.c2863
theorem i2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 := h.g14.c2864
theorem i2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 58 := h.g14.c2866
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 66 := h.g14.c2867
theorem i2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 58 := h.g14.c2869
theorem i2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 66 := h.g14.c2870
theorem i2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 66 := h.g14.c2873
theorem i2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 58 := h.g14.c2875
theorem i2876 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 66 := h.g14.c2876
theorem i2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 66 := h.g14.c2879
theorem i2882 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 66 := h.g15.c2882
theorem i2919 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 := h.g15.c2919
theorem i2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 58 := h.g15.c2921
theorem i2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 66 := h.g15.c2922
theorem i2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 58 := h.g15.c2924
theorem i2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 66 := h.g15.c2925
theorem i2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 66 := h.g15.c2927
theorem i2928 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 66 := h.g15.c2928
theorem i2930 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 58 := h.g15.c2930
theorem i2931 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 66 := h.g15.c2931
theorem i2934 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 66 := h.g15.c2934
theorem i2936 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 66 := h.g15.c2936
theorem i2937 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 66 := h.g15.c2937
theorem i2939 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 50 := h.g15.c2939
theorem i2940 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 58 := h.g15.c2940
theorem i2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 66 := h.g15.c2941
theorem i2946 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 66 := h.g15.c2946
theorem i2949 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 58 := h.g15.c2949
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 := h.g15.c2960
theorem i2961 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 43 := h.g15.c2961
theorem i2963 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 59 := h.g15.c2963
theorem i2964 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 67 := h.g15.c2964
theorem i2965 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 43 := h.g15.c2965
theorem i2967 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 59 := h.g15.c2967
theorem i2968 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 67 := h.g15.c2968
theorem i2970 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 59 := h.g15.c2970
theorem i2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 67 := h.g15.c2971
theorem i2974 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c2974
theorem i2990 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 := h.g15.c2990
theorem i2991 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 51 := h.g15.c2991
theorem i2992 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 59 := h.g15.c2992
theorem i2993 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 67 := h.g15.c2993
theorem i2995 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 59 := h.g15.c2995
theorem i2996 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 67 := h.g15.c2996
theorem i2998 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 67 := h.g15.c2998
theorem i2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c2999
theorem i3001 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59 := h.g15.c3001
theorem i3002 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 67 := h.g15.c3002
theorem i3008 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3008
theorem i3025 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 := h.g15.c3025
theorem i3027 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 59 := h.g15.c3027
theorem i3028 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 67 := h.g15.c3028
theorem i3030 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 59 := h.g15.c3030
theorem i3031 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 67 := h.g15.c3031
theorem i3033 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 67 := h.g15.c3033
theorem i3034 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3034
theorem i3036 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59 := h.g15.c3036
theorem i3037 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 67 := h.g15.c3037
theorem i3040 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3040
theorem i3043 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3043
theorem i3065 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 51 := h.g15.c3065
theorem i3066 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59 := h.g15.c3066
theorem i3067 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 67 := h.g15.c3067
theorem i3069 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 51 ∨ ¬ v 67 := h.g15.c3069
theorem i3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3070
theorem i3072 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 67 := h.g15.c3072
theorem i3073 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3073
theorem i3074 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3074
theorem i3076 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 51 ∨ ¬ v 67 := h.g15.c3076
theorem i3077 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 67 := h.g15.c3077
theorem i3081 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 := h.g15.c3081
theorem i3082 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 44 := h.g15.c3082
theorem i3084 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 60 := h.g15.c3084
theorem i3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 68 := h.g15.c3085
theorem i3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 68 := h.g15.c3094
theorem i3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 52 ∨ ¬ v 68 := h.g15.c3099
theorem i3106 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 := h.g15.c3106
theorem i3108 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 60 := h.g15.c3108
theorem i3109 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 68 := h.g15.c3109
theorem i3111 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 60 := h.g15.c3111
theorem i3112 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 68 := h.g15.c3112
theorem i3114 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 68 := h.g15.c3114
theorem i3126 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 := h.g15.c3126
theorem i3127 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60 := h.g15.c3127
theorem i3128 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 68 := h.g15.c3128
theorem i3130 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 68 := h.g15.c3130
theorem i3133 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 68 := h.g15.c3133
theorem i3141 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 := h.g15.c3141
theorem i3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 60 := h.g15.c3143
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 68 := h.g15.c3144
theorem i3146 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 60 := h.g16.c3146
theorem i3147 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 68 := h.g16.c3147
theorem i3149 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 68 := h.g16.c3149
theorem i3161 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 := h.g16.c3161
theorem i3162 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60 := h.g16.c3162
theorem i3163 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 68 := h.g16.c3163
theorem i3165 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 68 := h.g16.c3165
theorem i3181 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 := h.g16.c3181
theorem i3182 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60 := h.g16.c3182
theorem i3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 68 := h.g16.c3183
theorem i3185 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 68 := h.g16.c3185
theorem i3188 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 68 := h.g16.c3188
theorem i3189 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 68 := h.g16.c3189
theorem i3201 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 60 := h.g16.c3201
theorem i3202 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 68 := h.g16.c3202
theorem i3203 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 68 := h.g16.c3203
theorem i3205 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 60 ∨ ¬ v 68 := h.g16.c3205
theorem i3208 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 := h.g16.c3208
theorem i3209 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 53 := h.g16.c3209
theorem i3211 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 69 := h.g16.c3211
theorem i3213 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 := h.g16.c3213
theorem i3216 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 69 := h.g16.c3216
theorem i3221 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 53 := h.g16.c3221
theorem i3222 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 61 := h.g16.c3222
theorem i3223 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 69 := h.g16.c3223
theorem i3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 69 := h.g16.c3225
theorem i3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 := h.g16.c3228
theorem i3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 69 := h.g16.c3231
theorem i3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53 := h.g16.c3236
theorem i3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 61 := h.g16.c3237
theorem i3238 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 69 := h.g16.c3238
theorem i3246 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 := h.g16.c3246
theorem i3247 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61 := h.g16.c3247
theorem i3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 69 := h.g16.c3248
theorem i3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 69 := h.g16.c3250
theorem i3258 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61 := h.g16.c3258
theorem i3259 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 69 := h.g16.c3259
theorem i3263 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 := h.g16.c3263
theorem i3266 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 69 := h.g16.c3266
theorem i3271 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53 := h.g16.c3271
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 61 := h.g16.c3272
theorem i3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 69 := h.g16.c3273
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 := h.g16.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61 := h.g16.c3282
theorem i3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 69 := h.g16.c3283
theorem i3293 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61 := h.g16.c3293
theorem i3295 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 61 ∨ ¬ v 69 := h.g16.c3295
theorem i3301 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 := h.g16.c3301
theorem i3302 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61 := h.g16.c3302
theorem i3303 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 69 := h.g16.c3303
theorem i3305 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 69 := h.g16.c3305
theorem i3313 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61 := h.g16.c3313
theorem i3314 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 69 := h.g16.c3314
theorem i3323 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61 := h.g16.c3323
theorem i3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 69 := h.g16.c3324
theorem i3325 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 61 ∨ ¬ v 69 := h.g16.c3325
theorem i3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 61 ∨ ¬ v 69 := h.g16.c3331
theorem i3332 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 := h.g16.c3332
theorem i3336 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 62 := h.g16.c3336
theorem i3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 54 := h.g16.c3344
theorem i3345 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 62 := h.g16.c3345
theorem i3346 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 70 := h.g16.c3346
theorem i3350 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 54 ∨ ¬ v 62 := h.g16.c3350
theorem i3353 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 := h.g16.c3353
theorem i3355 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54 := h.g16.c3355
theorem i3357 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 70 := h.g16.c3357
theorem i3360 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 62 := h.g16.c3360
theorem i3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 62 := h.g16.c3365
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 := h.g16.c3369
theorem i3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 := h.g16.c3370
theorem i3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70 := h.g16.c3371
theorem i3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62 := h.g16.c3375
theorem i3381 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 := h.g16.c3381
theorem i3388 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 := h.g16.c3388
theorem i3390 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54 := h.g16.c3390
theorem i3391 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 62 := h.g16.c3391
theorem i3394 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 := h.g16.c3394
theorem i3395 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 62 := h.g16.c3395
theorem i3396 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 70 := h.g16.c3396
theorem i3400 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 62 := h.g16.c3400
theorem i3404 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 := h.g17.c3404
theorem i3405 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 := h.g17.c3405
theorem i3406 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70 := h.g17.c3406
theorem i3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62 := h.g17.c3410
theorem i3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 := h.g17.c3416
theorem i3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 := h.g17.c3424
theorem i3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 := h.g17.c3425
theorem i3426 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70 := h.g17.c3426
theorem i3430 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62 := h.g17.c3430
theorem i3436 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 := h.g17.c3436
theorem i3437 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 70 := h.g17.c3437
theorem i3446 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 := h.g17.c3446
theorem i3447 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 70 := h.g17.c3447
theorem i3456 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g17.c3456
end Cached8101.RX610Trace
