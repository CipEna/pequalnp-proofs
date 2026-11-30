import PEqualNP.Defs

namespace Cached8101.CP611Trace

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

theorem u11x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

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

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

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

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (n16 rest)))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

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

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (n19 rest)))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c4 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10
  c5 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12
  c7 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6
  c10 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12
  c12 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c13 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c14 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c15 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c22 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16
  c23 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 17
  c24 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 18
  c25 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 19
  c28 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 16 ∨ ¬ v 17
  c29 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18
  c30 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 19
  c31 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20
  c32 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 21
  c33 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 18
  c37 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 19
  c38 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 20
  c39 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 21
  c41 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 21
  c43 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 23
  c44 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 24
  c45 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 22 ∨ ¬ v 25
  c48 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 28
  c49 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24
  c51 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 26
  c54 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 24 ∨ ¬ v 25
  c55 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 26
  c57 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 28
  c61 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 27
  c64 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 30
  c65 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 31
  c66 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 32
  c67 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 29 ∨ ¬ v 33
  c68 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 34
  c69 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 35
  c70 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 31
  c71 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 32
  c72 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 33
  c73 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34
  c75 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32
  c76 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 33
  c77 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34
  c78 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 35
  c79 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 33
  c80 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34
  c81 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 35
  c82 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 34
  c84 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 34 ∨ ¬ v 35
  c87 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 39
  c91 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 38
  c92 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 39
  c93 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 40
  c96 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 39
  c97 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 40
  c100 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 40
  c106 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 44
  c107 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45
  c108 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 46
  c110 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 48
  c111 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 43 ∨ ¬ v 49
  c112 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45
  c113 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46
  c117 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 45 ∨ ¬ v 46
  c118 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 45 ∨ ¬ v 47
  c119 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 45 ∨ ¬ v 48
  c120 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 49
  c122 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 48
  c124 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 48
  c125 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 47 ∨ ¬ v 49
  c126 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 49
  c127 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 15 ∨ ¬ v 16
  c128 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 15 ∨ ¬ v 17
  c129 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18
  c130 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 19

structure Input1 (v : Nat → Prop) : Prop where
  c131 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20
  c132 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21
  c133 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 17
  c134 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 18
  c135 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 19
  c137 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 21
  c138 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 18
  c139 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 19
  c140 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 20
  c142 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 19
  c143 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20
  c149 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24
  c151 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 26
  c152 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27
  c154 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 24
  c159 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 24 ∨ ¬ v 25
  c160 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 26
  c162 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28
  c169 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 29 ∨ ¬ v 30
  c170 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31
  c171 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32
  c172 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 33
  c173 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34
  c174 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 35
  c178 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 30 ∨ ¬ v 34
  c180 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32
  c182 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 34
  c183 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 35
  c185 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34
  c189 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 35
  c191 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38
  c192 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 39
  c193 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 40
  c201 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 39
  c205 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 40
  c212 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45
  c213 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46
  c215 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 48
  c222 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46
  c223 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 47
  c232 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 23
  c233 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 24
  c234 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 25
  c235 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 26
  c236 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 27
  c237 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 28
  c238 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 24
  c239 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 25
  c240 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 26
  c241 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 27
  c242 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 28
  c243 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 25
  c244 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 26
  c245 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 27
  c246 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 28
  c247 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 26
  c248 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 27
  c249 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 28
  c250 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 27
  c251 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 28
  c253 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30
  c254 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 31
  c255 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32
  c257 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 29 ∨ ¬ v 34
  c258 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 35
  c260 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32
  c262 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 30 ∨ ¬ v 34
  c264 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 32
  c266 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 34
  c267 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 35
  c268 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 32 ∨ ¬ v 33
  c269 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34
  c270 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35
  c273 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 35
  c274 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 37
  c275 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 36 ∨ ¬ v 38
  c276 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 39
  c277 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 40
  c278 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 41
  c279 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 42

structure Input2 (v : Nat → Prop) : Prop where
  c281 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 39
  c282 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 37 ∨ ¬ v 40
  c285 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 39
  c289 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 39 ∨ ¬ v 40
  c290 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 39 ∨ ¬ v 41
  c293 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 40 ∨ ¬ v 42
  c295 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44
  c297 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 46
  c299 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 48
  c300 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 49
  c301 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45
  c302 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 46
  c306 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 45 ∨ ¬ v 46
  c310 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 47
  c311 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 48
  c316 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 30
  c317 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 31
  c318 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 32
  c319 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 33
  c320 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 34
  c321 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 35
  c322 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 31
  c323 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 32
  c325 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 34
  c326 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 35
  c327 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 32
  c328 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 33
  c329 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 34
  c330 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 35
  c331 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 33
  c332 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 34
  c333 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 35
  c334 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 34
  c335 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 35
  c336 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 35
  c338 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 38
  c340 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 36 ∨ ¬ v 40
  c342 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 42
  c348 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 39
  c349 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 40
  c350 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 41
  c351 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 42
  c352 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 40
  c355 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 41
  c356 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 40 ∨ ¬ v 42
  c359 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 45
  c362 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 48
  c363 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 43 ∨ ¬ v 49
  c364 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 45
  c366 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 47
  c369 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 45 ∨ ¬ v 46
  c370 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 47
  c371 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 45 ∨ ¬ v 48
  c372 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 49
  c373 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 47
  c376 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 47 ∨ ¬ v 48
  c378 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 48 ∨ ¬ v 49
  c379 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 37
  c380 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 38
  c381 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 39
  c382 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 40
  c383 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41
  c384 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 42
  c386 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 39
  c387 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 40
  c388 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 41
  c390 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39
  c391 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 40
  c392 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 41
  c393 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 42
  c394 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 40
  c395 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 41
  c396 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 42
  c397 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 41
  c398 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42
  c399 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 42
  c400 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 44
  c401 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 45
  c402 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 46
  c404 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 48

structure Input3 (v : Nat → Prop) : Prop where
  c405 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 49
  c406 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 45
  c407 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 46
  c409 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 48
  c411 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 46
  c413 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 48
  c414 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 45 ∨ ¬ v 49
  c415 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 47
  c416 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 48
  c417 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 46 ∨ ¬ v 49
  c418 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 48
  c420 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 48 ∨ ¬ v 49
  c421 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 44
  c422 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 45
  c423 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 46
  c424 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 47
  c425 : ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 48
  c426 : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 49
  c432 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46
  c433 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 47
  c436 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 47
  c438 : ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 49
  c439 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 48
  c441 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 49
  c448 : v 56
  c449 : ¬ v 57
  c450 : v 58 ∨ v 59 ∨ v 60 ∨ v 61 ∨ v 62
  c451 : v 67 ∨ v 68 ∨ v 69 ∨ v 70
  c452 : ¬ v 67 ∨ v 63
  c454 : ¬ v 68 ∨ v 57
  c456 : ¬ v 69 ∨ v 64
  c457 : ¬ v 69 ∨ v 73
  c458 : ¬ v 70 ∨ v 65
  c459 : ¬ v 70 ∨ v 74
  c460 : ¬ v 58 ∨ v 63
  c462 : ¬ v 58 ∨ ¬ v 76 ∨ v 3
  c463 : ¬ v 58 ∨ ¬ v 77 ∨ v 15
  c464 : ¬ v 58 ∨ ¬ v 78 ∨ v 22
  c465 : ¬ v 58 ∨ ¬ v 79 ∨ v 29
  c466 : ¬ v 58 ∨ ¬ v 80 ∨ v 36
  c467 : ¬ v 58 ∨ ¬ v 81 ∨ v 43
  c468 : ¬ v 59 ∨ v 57
  c476 : ¬ v 60 ∨ v 64
  c477 : ¬ v 60 ∨ ¬ v 89
  c478 : ¬ v 60 ∨ ¬ v 90 ∨ v 3
  c479 : ¬ v 60 ∨ ¬ v 91 ∨ v 15
  c480 : ¬ v 60 ∨ ¬ v 92 ∨ v 22
  c481 : ¬ v 60 ∨ ¬ v 93 ∨ v 29
  c482 : ¬ v 60 ∨ ¬ v 94 ∨ v 36
  c483 : ¬ v 60 ∨ ¬ v 95 ∨ v 43
  c484 : ¬ v 61 ∨ v 65
  c485 : ¬ v 61 ∨ ¬ v 96
  c486 : ¬ v 61 ∨ ¬ v 97 ∨ v 3
  c487 : ¬ v 61 ∨ ¬ v 98 ∨ v 15
  c488 : ¬ v 61 ∨ ¬ v 99 ∨ v 22
  c489 : ¬ v 61 ∨ ¬ v 100 ∨ v 29
  c490 : ¬ v 61 ∨ ¬ v 101 ∨ v 36
  c491 : ¬ v 61 ∨ ¬ v 102 ∨ v 43
  c492 : ¬ v 62 ∨ v 66
  c496 : ¬ v 62 ∨ ¬ v 106 ∨ v 22
  c497 : ¬ v 62 ∨ ¬ v 107 ∨ v 29
  c498 : ¬ v 62 ∨ ¬ v 108 ∨ v 36
  c547 : ¬ v 145 ∨ ¬ v 77
  c555 : ¬ v 146 ∨ v 57
  c571 : ¬ v 147 ∨ ¬ v 129 ∨ v 20
  c574 : ¬ v 148 ∨ ¬ v 98
  c582 : ¬ v 149 ∨ v 66
  c591 : v 15 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149
  c593 : ¬ v 150 ∨ ¬ v 78
  c601 : ¬ v 151 ∨ v 57
  c614 : ¬ v 152 ∨ ¬ v 126 ∨ v 24
  c615 : ¬ v 152 ∨ ¬ v 127 ∨ v 25
  c617 : ¬ v 152 ∨ ¬ v 129 ∨ v 27
  c619 : ¬ v 153 ∨ v 65
  c620 : ¬ v 153 ∨ ¬ v 99
  c624 : ¬ v 153 ∨ ¬ v 134 ∨ v 25
  c628 : ¬ v 154 ∨ v 66
  c629 : ¬ v 154 ∨ ¬ v 106
  c637 : v 22 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154
  c639 : ¬ v 155 ∨ ¬ v 79

structure Input4 (v : Nat → Prop) : Prop where
  c647 : ¬ v 156 ∨ v 57
  c656 : ¬ v 157 ∨ v 64
  c658 : ¬ v 157 ∨ ¬ v 89 ∨ v 29
  c659 : ¬ v 157 ∨ ¬ v 125 ∨ v 30
  c660 : ¬ v 157 ∨ ¬ v 126 ∨ v 31
  c661 : ¬ v 157 ∨ ¬ v 127 ∨ v 32
  c662 : ¬ v 157 ∨ ¬ v 128 ∨ v 33
  c665 : ¬ v 158 ∨ v 65
  c667 : ¬ v 158 ∨ ¬ v 96 ∨ v 29
  c671 : ¬ v 158 ∨ ¬ v 135 ∨ v 33
  c675 : ¬ v 159 ∨ ¬ v 107
  c683 : v 29 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158 ∨ v 159
  c685 : ¬ v 160 ∨ ¬ v 80
  c693 : ¬ v 161 ∨ v 57
  c702 : ¬ v 162 ∨ v 64
  c706 : ¬ v 162 ∨ ¬ v 126 ∨ v 38
  c709 : ¬ v 162 ∨ ¬ v 129 ∨ v 41
  c711 : ¬ v 163 ∨ v 65
  c713 : ¬ v 163 ∨ ¬ v 96 ∨ v 36
  c718 : ¬ v 163 ∨ ¬ v 136 ∨ v 41
  c721 : ¬ v 164 ∨ ¬ v 108
  c729 : v 36 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164
  c731 : ¬ v 165 ∨ ¬ v 81
  c739 : ¬ v 166 ∨ v 57
  c748 : ¬ v 167 ∨ v 64
  c749 : ¬ v 167 ∨ ¬ v 95
  c763 : ¬ v 168 ∨ ¬ v 135 ∨ v 47
  c765 : ¬ v 168 ∨ ¬ v 137 ∨ v 49
  c766 : ¬ v 169 ∨ v 66
  c774 : ¬ v 169 ∨ ¬ v 144 ∨ v 49
  c775 : v 43 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169
  c776 : ¬ v 83
  c777 : v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174
  c778 : v 175 ∨ v 176 ∨ v 177 ∨ v 178
  c779 : ¬ v 175 ∨ v 76
  c781 : ¬ v 176 ∨ v 83
  c783 : ¬ v 177 ∨ v 90
  c784 : ¬ v 177 ∨ v 73
  c785 : ¬ v 178 ∨ v 97
  c786 : ¬ v 178 ∨ v 74
  c787 : ¬ v 170 ∨ v 76
  c789 : ¬ v 170 ∨ ¬ v 63 ∨ v 2
  c790 : ¬ v 170 ∨ ¬ v 77 ∨ v 16
  c791 : ¬ v 170 ∨ ¬ v 78 ∨ v 23
  c792 : ¬ v 170 ∨ ¬ v 79 ∨ v 30
  c793 : ¬ v 170 ∨ ¬ v 80 ∨ v 37
  c794 : ¬ v 170 ∨ ¬ v 81 ∨ v 44
  c795 : ¬ v 171 ∨ v 83
  c803 : ¬ v 172 ∨ v 90
  c804 : ¬ v 172 ∨ ¬ v 125
  c805 : ¬ v 172 ∨ ¬ v 64 ∨ v 2
  c806 : ¬ v 172 ∨ ¬ v 91 ∨ v 16
  c807 : ¬ v 172 ∨ ¬ v 92 ∨ v 23
  c808 : ¬ v 172 ∨ ¬ v 93 ∨ v 30
  c809 : ¬ v 172 ∨ ¬ v 94 ∨ v 37
  c810 : ¬ v 172 ∨ ¬ v 95 ∨ v 44
  c811 : ¬ v 173 ∨ v 97
  c812 : ¬ v 173 ∨ ¬ v 132
  c813 : ¬ v 173 ∨ ¬ v 65 ∨ v 2
  c814 : ¬ v 173 ∨ ¬ v 98 ∨ v 16
  c815 : ¬ v 173 ∨ ¬ v 99 ∨ v 23
  c816 : ¬ v 173 ∨ ¬ v 100 ∨ v 30
  c817 : ¬ v 173 ∨ ¬ v 101 ∨ v 37
  c818 : ¬ v 173 ∨ ¬ v 102 ∨ v 44
  c819 : ¬ v 174 ∨ v 104
  c824 : ¬ v 174 ∨ ¬ v 107 ∨ v 30
  c920 : ¬ v 189 ∨ ¬ v 78
  c928 : ¬ v 190 ∨ v 83
  c942 : ¬ v 191 ∨ ¬ v 127 ∨ v 25
  c951 : ¬ v 192 ∨ ¬ v 134 ∨ v 25
  c956 : ¬ v 193 ∨ ¬ v 106
  c964 : v 23 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193
  c965 : ¬ v 194 ∨ v 76
  c966 : ¬ v 194 ∨ ¬ v 79
  c974 : ¬ v 195 ∨ v 83
  c983 : ¬ v 196 ∨ v 90
  c987 : ¬ v 196 ∨ ¬ v 126 ∨ v 31
  c988 : ¬ v 196 ∨ ¬ v 127 ∨ v 32
  c989 : ¬ v 196 ∨ ¬ v 128 ∨ v 33
  c992 : ¬ v 197 ∨ v 97

structure Input5 (v : Nat → Prop) : Prop where
  c994 : ¬ v 197 ∨ ¬ v 96 ∨ v 29
  c997 : ¬ v 197 ∨ ¬ v 134 ∨ v 32
  c998 : ¬ v 197 ∨ ¬ v 135 ∨ v 33
  c1000 : ¬ v 197 ∨ ¬ v 137 ∨ v 35
  c1001 : ¬ v 198 ∨ v 104
  c1002 : ¬ v 198 ∨ ¬ v 107
  c1010 : v 30 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198
  c1012 : ¬ v 199 ∨ ¬ v 80
  c1020 : ¬ v 200 ∨ v 83
  c1029 : ¬ v 201 ∨ v 90
  c1038 : ¬ v 202 ∨ v 97
  c1048 : ¬ v 203 ∨ ¬ v 108
  c1056 : v 37 ∨ v 199 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203
  c1058 : ¬ v 204 ∨ ¬ v 81
  c1066 : ¬ v 205 ∨ v 83
  c1075 : ¬ v 206 ∨ v 90
  c1084 : ¬ v 207 ∨ v 97
  c1093 : ¬ v 208 ∨ v 104
  c1102 : v 44 ∨ v 204 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208
  c1103 : ¬ v 84
  c1104 : v 209 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213
  c1105 : v 214 ∨ v 215 ∨ v 216 ∨ v 217
  c1106 : ¬ v 214 ∨ v 77
  c1108 : ¬ v 215 ∨ v 84
  c1110 : ¬ v 216 ∨ v 91
  c1111 : ¬ v 216 ∨ v 73
  c1112 : ¬ v 217 ∨ v 98
  c1113 : ¬ v 217 ∨ v 74
  c1114 : ¬ v 209 ∨ v 77
  c1116 : ¬ v 209 ∨ ¬ v 63 ∨ v 5
  c1117 : ¬ v 209 ∨ ¬ v 76 ∨ v 6
  c1118 : ¬ v 209 ∨ ¬ v 78 ∨ v 24
  c1119 : ¬ v 209 ∨ ¬ v 79 ∨ v 31
  c1120 : ¬ v 209 ∨ ¬ v 80 ∨ v 38
  c1121 : ¬ v 209 ∨ ¬ v 81 ∨ v 45
  c1122 : ¬ v 210 ∨ v 84
  c1130 : ¬ v 211 ∨ v 91
  c1131 : ¬ v 211 ∨ ¬ v 126
  c1132 : ¬ v 211 ∨ ¬ v 64 ∨ v 5
  c1133 : ¬ v 211 ∨ ¬ v 90 ∨ v 6
  c1134 : ¬ v 211 ∨ ¬ v 92 ∨ v 24
  c1135 : ¬ v 211 ∨ ¬ v 93 ∨ v 31
  c1136 : ¬ v 211 ∨ ¬ v 94 ∨ v 38
  c1137 : ¬ v 211 ∨ ¬ v 95 ∨ v 45
  c1138 : ¬ v 212 ∨ v 98
  c1139 : ¬ v 212 ∨ ¬ v 133
  c1140 : ¬ v 212 ∨ ¬ v 65 ∨ v 5
  c1141 : ¬ v 212 ∨ ¬ v 97 ∨ v 6
  c1142 : ¬ v 212 ∨ ¬ v 99 ∨ v 24
  c1143 : ¬ v 212 ∨ ¬ v 100 ∨ v 31
  c1144 : ¬ v 212 ∨ ¬ v 101 ∨ v 38
  c1145 : ¬ v 212 ∨ ¬ v 102 ∨ v 45
  c1146 : ¬ v 213 ∨ v 105
  c1150 : ¬ v 213 ∨ ¬ v 106 ∨ v 24
  c1151 : ¬ v 213 ∨ ¬ v 107 ∨ v 31
  c1152 : ¬ v 213 ∨ ¬ v 108 ∨ v 38
  c1201 : ¬ v 223 ∨ ¬ v 76
  c1209 : ¬ v 224 ∨ v 84
  c1218 : ¬ v 225 ∨ v 91
  c1219 : ¬ v 225 ∨ ¬ v 90
  c1224 : ¬ v 225 ∨ ¬ v 128 ∨ v 10
  c1227 : ¬ v 226 ∨ v 98
  c1230 : ¬ v 226 ∨ ¬ v 132 ∨ v 4
  c1236 : ¬ v 227 ∨ v 105
  c1245 : v 6 ∨ v 223 ∨ v 224 ∨ v 225 ∨ v 226 ∨ v 227
  c1247 : ¬ v 228 ∨ ¬ v 78
  c1255 : ¬ v 229 ∨ v 84
  c1264 : ¬ v 230 ∨ v 91
  c1268 : ¬ v 230 ∨ ¬ v 126 ∨ v 24
  c1269 : ¬ v 230 ∨ ¬ v 127 ∨ v 25
  c1273 : ¬ v 231 ∨ v 98
  c1275 : ¬ v 231 ∨ ¬ v 96 ∨ v 22
  c1278 : ¬ v 231 ∨ ¬ v 134 ∨ v 25
  c1283 : ¬ v 232 ∨ ¬ v 106
  c1291 : v 24 ∨ v 228 ∨ v 229 ∨ v 230 ∨ v 231 ∨ v 232
  c1292 : ¬ v 233 ∨ v 77
  c1293 : ¬ v 233 ∨ ¬ v 79
  c1301 : ¬ v 234 ∨ v 84
  c1310 : ¬ v 235 ∨ v 91
  c1311 : ¬ v 235 ∨ ¬ v 93

structure Input6 (v : Nat → Prop) : Prop where
  c1314 : ¬ v 235 ∨ ¬ v 126 ∨ v 31
  c1316 : ¬ v 235 ∨ ¬ v 128 ∨ v 33
  c1318 : ¬ v 235 ∨ ¬ v 130 ∨ v 35
  c1319 : ¬ v 236 ∨ v 98
  c1320 : ¬ v 236 ∨ ¬ v 100
  c1321 : ¬ v 236 ∨ ¬ v 96 ∨ v 29
  c1322 : ¬ v 236 ∨ ¬ v 132 ∨ v 30
  c1325 : ¬ v 236 ∨ ¬ v 135 ∨ v 33
  c1327 : ¬ v 236 ∨ ¬ v 137 ∨ v 35
  c1329 : ¬ v 237 ∨ ¬ v 107
  c1336 : ¬ v 237 ∨ ¬ v 144 ∨ v 35
  c1337 : v 31 ∨ v 233 ∨ v 234 ∨ v 235 ∨ v 236 ∨ v 237
  c1339 : ¬ v 238 ∨ ¬ v 80
  c1347 : ¬ v 239 ∨ v 84
  c1356 : ¬ v 240 ∨ v 91
  c1360 : ¬ v 240 ∨ ¬ v 126 ∨ v 38
  c1361 : ¬ v 240 ∨ ¬ v 127 ∨ v 39
  c1362 : ¬ v 240 ∨ ¬ v 128 ∨ v 40
  c1363 : ¬ v 240 ∨ ¬ v 129 ∨ v 41
  c1364 : ¬ v 240 ∨ ¬ v 130 ∨ v 42
  c1365 : ¬ v 241 ∨ v 98
  c1372 : ¬ v 241 ∨ ¬ v 136 ∨ v 41
  c1375 : ¬ v 242 ∨ ¬ v 108
  c1383 : v 38 ∨ v 238 ∨ v 239 ∨ v 240 ∨ v 241 ∨ v 242
  c1385 : ¬ v 243 ∨ ¬ v 81
  c1393 : ¬ v 244 ∨ v 84
  c1402 : ¬ v 245 ∨ v 91
  c1403 : ¬ v 245 ∨ ¬ v 95
  c1407 : ¬ v 245 ∨ ¬ v 127 ∨ v 46
  c1409 : ¬ v 245 ∨ ¬ v 129 ∨ v 48
  c1411 : ¬ v 246 ∨ v 98
  c1415 : ¬ v 246 ∨ ¬ v 133 ∨ v 45
  c1419 : ¬ v 246 ∨ ¬ v 137 ∨ v 49
  c1420 : ¬ v 247 ∨ v 105
  c1421 : ¬ v 247 ∨ ¬ v 109
  c1428 : ¬ v 247 ∨ ¬ v 144 ∨ v 49
  c1429 : v 45 ∨ v 243 ∨ v 244 ∨ v 245 ∨ v 246 ∨ v 247
  c1430 : ¬ v 85
  c1431 : v 248 ∨ v 249 ∨ v 250 ∨ v 251 ∨ v 252
  c1432 : v 253 ∨ v 254 ∨ v 255 ∨ v 256
  c1433 : ¬ v 253 ∨ v 78
  c1435 : ¬ v 254 ∨ v 85
  c1437 : ¬ v 255 ∨ v 92
  c1438 : ¬ v 255 ∨ v 73
  c1439 : ¬ v 256 ∨ v 99
  c1440 : ¬ v 256 ∨ v 74
  c1441 : ¬ v 248 ∨ v 78
  c1449 : ¬ v 249 ∨ v 85
  c1457 : ¬ v 250 ∨ v 92
  c1458 : ¬ v 250 ∨ ¬ v 127
  c1459 : ¬ v 250 ∨ ¬ v 64 ∨ v 7
  c1460 : ¬ v 250 ∨ ¬ v 90 ∨ v 8
  c1461 : ¬ v 250 ∨ ¬ v 91 ∨ v 18
  c1462 : ¬ v 250 ∨ ¬ v 93 ∨ v 32
  c1463 : ¬ v 250 ∨ ¬ v 94 ∨ v 39
  c1464 : ¬ v 250 ∨ ¬ v 95 ∨ v 46
  c1465 : ¬ v 251 ∨ v 99
  c1466 : ¬ v 251 ∨ ¬ v 134
  c1467 : ¬ v 251 ∨ ¬ v 65 ∨ v 7
  c1468 : ¬ v 251 ∨ ¬ v 97 ∨ v 8
  c1469 : ¬ v 251 ∨ ¬ v 98 ∨ v 18
  c1470 : ¬ v 251 ∨ ¬ v 100 ∨ v 32
  c1471 : ¬ v 251 ∨ ¬ v 101 ∨ v 39
  c1472 : ¬ v 251 ∨ ¬ v 102 ∨ v 46
  c1473 : ¬ v 252 ∨ v 106
  c1475 : ¬ v 252 ∨ ¬ v 66 ∨ v 7
  c1476 : ¬ v 252 ∨ ¬ v 104 ∨ v 8
  c1477 : ¬ v 252 ∨ ¬ v 105 ∨ v 18
  c1478 : ¬ v 252 ∨ ¬ v 107 ∨ v 32
  c1479 : ¬ v 252 ∨ ¬ v 108 ∨ v 39
  c1480 : ¬ v 252 ∨ ¬ v 109 ∨ v 46
  c1482 : ¬ v 257 ∨ ¬ v 63
  c1490 : ¬ v 258 ∨ v 85
  c1501 : ¬ v 259 ∨ ¬ v 89 ∨ v 1
  c1509 : ¬ v 260 ∨ ¬ v 65
  c1525 : ¬ v 261 ∨ ¬ v 144 ∨ v 13
  c1526 : v 7 ∨ v 257 ∨ v 258 ∨ v 259 ∨ v 260 ∨ v 261
  c1528 : ¬ v 262 ∨ ¬ v 76
  c1536 : ¬ v 263 ∨ v 85
  c1545 : ¬ v 264 ∨ v 92

structure Input7 (v : Nat → Prop) : Prop where
  c1550 : ¬ v 264 ∨ ¬ v 127 ∨ v 8
  c1555 : ¬ v 265 ∨ ¬ v 97
  c1571 : ¬ v 266 ∨ ¬ v 144 ∨ v 14
  c1572 : v 8 ∨ v 262 ∨ v 263 ∨ v 264 ∨ v 265 ∨ v 266
  c1574 : ¬ v 267 ∨ ¬ v 77
  c1582 : ¬ v 268 ∨ v 85
  c1591 : ¬ v 269 ∨ v 92
  c1596 : ¬ v 269 ∨ ¬ v 127 ∨ v 18
  c1601 : ¬ v 270 ∨ ¬ v 98
  c1604 : ¬ v 270 ∨ ¬ v 133 ∨ v 17
  c1609 : ¬ v 271 ∨ v 106
  c1617 : ¬ v 271 ∨ ¬ v 144 ∨ v 21
  c1618 : v 18 ∨ v 267 ∨ v 268 ∨ v 269 ∨ v 270 ∨ v 271
  c1619 : ¬ v 272 ∨ v 78
  c1620 : ¬ v 272 ∨ ¬ v 79
  c1628 : ¬ v 273 ∨ v 85
  c1637 : ¬ v 274 ∨ v 92
  c1638 : ¬ v 274 ∨ ¬ v 93
  c1642 : ¬ v 274 ∨ ¬ v 127 ∨ v 32
  c1643 : ¬ v 274 ∨ ¬ v 128 ∨ v 33
  c1647 : ¬ v 275 ∨ ¬ v 100
  c1648 : ¬ v 275 ∨ ¬ v 96 ∨ v 29
  c1649 : ¬ v 275 ∨ ¬ v 132 ∨ v 30
  c1650 : ¬ v 275 ∨ ¬ v 133 ∨ v 31
  c1655 : ¬ v 276 ∨ v 106
  c1656 : ¬ v 276 ∨ ¬ v 107
  c1664 : v 32 ∨ v 272 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276
  c1665 : ¬ v 277 ∨ v 78
  c1666 : ¬ v 277 ∨ ¬ v 80
  c1674 : ¬ v 278 ∨ v 85
  c1683 : ¬ v 279 ∨ v 92
  c1684 : ¬ v 279 ∨ ¬ v 94
  c1691 : ¬ v 279 ∨ ¬ v 130 ∨ v 42
  c1692 : ¬ v 280 ∨ v 99
  c1697 : ¬ v 280 ∨ ¬ v 134 ∨ v 39
  c1699 : ¬ v 280 ∨ ¬ v 136 ∨ v 41
  c1700 : ¬ v 280 ∨ ¬ v 137 ∨ v 42
  c1702 : ¬ v 281 ∨ ¬ v 108
  c1710 : v 39 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280 ∨ v 281
  c1711 : ¬ v 282 ∨ v 78
  c1712 : ¬ v 282 ∨ ¬ v 81
  c1720 : ¬ v 283 ∨ v 85
  c1729 : ¬ v 284 ∨ v 92
  c1730 : ¬ v 284 ∨ ¬ v 95
  c1734 : ¬ v 284 ∨ ¬ v 127 ∨ v 46
  c1738 : ¬ v 285 ∨ v 99
  c1739 : ¬ v 285 ∨ ¬ v 102
  c1746 : ¬ v 285 ∨ ¬ v 137 ∨ v 49
  c1747 : ¬ v 286 ∨ v 106
  c1755 : ¬ v 286 ∨ ¬ v 144 ∨ v 49
  c1756 : v 46 ∨ v 282 ∨ v 283 ∨ v 284 ∨ v 285 ∨ v 286
  c1757 : ¬ v 86
  c1758 : v 287 ∨ v 288 ∨ v 289 ∨ v 290 ∨ v 291
  c1759 : v 292 ∨ v 293 ∨ v 294 ∨ v 295
  c1760 : ¬ v 292 ∨ v 79
  c1762 : ¬ v 293 ∨ v 86
  c1764 : ¬ v 294 ∨ v 93
  c1765 : ¬ v 294 ∨ v 73
  c1766 : ¬ v 295 ∨ v 100
  c1767 : ¬ v 295 ∨ v 74
  c1768 : ¬ v 287 ∨ v 79
  c1776 : ¬ v 288 ∨ v 86
  c1784 : ¬ v 289 ∨ v 93
  c1785 : ¬ v 289 ∨ ¬ v 128
  c1788 : ¬ v 289 ∨ ¬ v 91 ∨ v 19
  c1789 : ¬ v 289 ∨ ¬ v 92 ∨ v 26
  c1790 : ¬ v 289 ∨ ¬ v 94 ∨ v 40
  c1791 : ¬ v 289 ∨ ¬ v 95 ∨ v 47
  c1792 : ¬ v 290 ∨ v 100
  c1793 : ¬ v 290 ∨ ¬ v 135
  c1795 : ¬ v 290 ∨ ¬ v 97 ∨ v 10
  c1796 : ¬ v 290 ∨ ¬ v 98 ∨ v 19
  c1797 : ¬ v 290 ∨ ¬ v 99 ∨ v 26
  c1798 : ¬ v 290 ∨ ¬ v 101 ∨ v 40
  c1799 : ¬ v 290 ∨ ¬ v 102 ∨ v 47
  c1800 : ¬ v 291 ∨ v 107
  c1802 : ¬ v 291 ∨ ¬ v 66 ∨ v 9
  c1803 : ¬ v 291 ∨ ¬ v 104 ∨ v 10
  c1804 : ¬ v 291 ∨ ¬ v 105 ∨ v 19
  c1805 : ¬ v 291 ∨ ¬ v 106 ∨ v 26

structure Input8 (v : Nat → Prop) : Prop where
  c1806 : ¬ v 291 ∨ ¬ v 108 ∨ v 40
  c1807 : ¬ v 291 ∨ ¬ v 109 ∨ v 47
  c1809 : ¬ v 296 ∨ ¬ v 63
  c1817 : ¬ v 297 ∨ v 86
  c1827 : ¬ v 298 ∨ ¬ v 64
  c1835 : ¬ v 299 ∨ v 100
  c1852 : ¬ v 300 ∨ ¬ v 144 ∨ v 13
  c1853 : v 9 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299 ∨ v 300
  c1855 : ¬ v 301 ∨ ¬ v 76
  c1863 : ¬ v 302 ∨ v 86
  c1872 : ¬ v 303 ∨ v 93
  c1881 : ¬ v 304 ∨ v 100
  c1898 : ¬ v 305 ∨ ¬ v 144 ∨ v 14
  c1899 : v 10 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 ∨ v 305
  c1900 : ¬ v 306 ∨ v 79
  c1901 : ¬ v 306 ∨ ¬ v 77
  c1909 : ¬ v 307 ∨ v 86
  c1918 : ¬ v 308 ∨ v 93
  c1919 : ¬ v 308 ∨ ¬ v 91
  c1920 : ¬ v 308 ∨ ¬ v 89 ∨ v 15
  c1923 : ¬ v 308 ∨ ¬ v 127 ∨ v 18
  c1927 : ¬ v 309 ∨ v 100
  c1928 : ¬ v 309 ∨ ¬ v 98
  c1931 : ¬ v 309 ∨ ¬ v 133 ∨ v 17
  c1936 : ¬ v 310 ∨ v 107
  c1944 : ¬ v 310 ∨ ¬ v 144 ∨ v 21
  c1945 : v 19 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309 ∨ v 310
  c1947 : ¬ v 311 ∨ ¬ v 78
  c1955 : ¬ v 312 ∨ v 86
  c1964 : ¬ v 313 ∨ v 93
  c1981 : ¬ v 314 ∨ ¬ v 137 ∨ v 28
  c1990 : ¬ v 315 ∨ ¬ v 144 ∨ v 28
  c1991 : v 26 ∨ v 311 ∨ v 312 ∨ v 313 ∨ v 314 ∨ v 315
  c1993 : ¬ v 316 ∨ ¬ v 80
  c2001 : ¬ v 317 ∨ v 86
  c2010 : ¬ v 318 ∨ v 93
  c2023 : ¬ v 319 ∨ ¬ v 133 ∨ v 38
  c2024 : ¬ v 319 ∨ ¬ v 134 ∨ v 39
  c2026 : ¬ v 319 ∨ ¬ v 136 ∨ v 41
  c2029 : ¬ v 320 ∨ ¬ v 108
  c2037 : v 40 ∨ v 316 ∨ v 317 ∨ v 318 ∨ v 319 ∨ v 320
  c2038 : ¬ v 321 ∨ v 79
  c2039 : ¬ v 321 ∨ ¬ v 81
  c2047 : ¬ v 322 ∨ v 86
  c2056 : ¬ v 323 ∨ v 93
  c2057 : ¬ v 323 ∨ ¬ v 95
  c2058 : ¬ v 323 ∨ ¬ v 89 ∨ v 43
  c2062 : ¬ v 323 ∨ ¬ v 128 ∨ v 47
  c2064 : ¬ v 323 ∨ ¬ v 130 ∨ v 49
  c2065 : ¬ v 324 ∨ v 100
  c2066 : ¬ v 324 ∨ ¬ v 102
  c2073 : ¬ v 324 ∨ ¬ v 137 ∨ v 49
  c2082 : ¬ v 325 ∨ ¬ v 144 ∨ v 49
  c2083 : v 47 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324 ∨ v 325
  c2084 : ¬ v 87
  c2085 : v 326 ∨ v 327 ∨ v 328 ∨ v 329 ∨ v 330
  c2086 : v 331 ∨ v 332 ∨ v 333 ∨ v 334
  c2087 : ¬ v 331 ∨ v 80
  c2089 : ¬ v 332 ∨ v 87
  c2091 : ¬ v 333 ∨ v 94
  c2092 : ¬ v 333 ∨ v 73
  c2093 : ¬ v 334 ∨ v 101
  c2094 : ¬ v 334 ∨ v 74
  c2095 : ¬ v 326 ∨ v 80
  c2100 : ¬ v 326 ∨ ¬ v 78 ∨ v 27
  c2103 : ¬ v 327 ∨ v 87
  c2111 : ¬ v 328 ∨ v 94
  c2112 : ¬ v 328 ∨ ¬ v 129
  c2115 : ¬ v 328 ∨ ¬ v 91 ∨ v 20
  c2116 : ¬ v 328 ∨ ¬ v 92 ∨ v 27
  c2117 : ¬ v 328 ∨ ¬ v 93 ∨ v 34
  c2119 : ¬ v 329 ∨ v 101
  c2120 : ¬ v 329 ∨ ¬ v 136
  c2123 : ¬ v 329 ∨ ¬ v 98 ∨ v 20
  c2124 : ¬ v 329 ∨ ¬ v 99 ∨ v 27
  c2125 : ¬ v 329 ∨ ¬ v 100 ∨ v 34
  c2127 : ¬ v 330 ∨ v 108
  c2129 : ¬ v 330 ∨ ¬ v 66 ∨ v 11
  c2130 : ¬ v 330 ∨ ¬ v 104 ∨ v 12
  c2131 : ¬ v 330 ∨ ¬ v 105 ∨ v 20

structure Input9 (v : Nat → Prop) : Prop where
  c2132 : ¬ v 330 ∨ ¬ v 106 ∨ v 27
  c2133 : ¬ v 330 ∨ ¬ v 107 ∨ v 34
  c2134 : ¬ v 330 ∨ ¬ v 109 ∨ v 48
  c2136 : ¬ v 335 ∨ ¬ v 63
  c2144 : ¬ v 336 ∨ v 87
  c2153 : ¬ v 337 ∨ v 94
  c2163 : ¬ v 338 ∨ ¬ v 65
  c2168 : ¬ v 338 ∨ ¬ v 135 ∨ v 9
  c2179 : ¬ v 339 ∨ ¬ v 144 ∨ v 13
  c2180 : v 11 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339
  c2182 : ¬ v 340 ∨ ¬ v 76
  c2190 : ¬ v 341 ∨ v 87
  c2199 : ¬ v 342 ∨ v 94
  c2200 : ¬ v 342 ∨ ¬ v 90
  c2208 : ¬ v 343 ∨ v 101
  c2225 : ¬ v 344 ∨ ¬ v 144 ∨ v 14
  c2226 : v 12 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344
  c2227 : ¬ v 345 ∨ v 80
  c2228 : ¬ v 345 ∨ ¬ v 77
  c2236 : ¬ v 346 ∨ v 87
  c2245 : ¬ v 347 ∨ v 94
  c2246 : ¬ v 347 ∨ ¬ v 91
  c2247 : ¬ v 347 ∨ ¬ v 89 ∨ v 15
  c2249 : ¬ v 347 ∨ ¬ v 126 ∨ v 17
  c2254 : ¬ v 348 ∨ v 101
  c2255 : ¬ v 348 ∨ ¬ v 98
  c2261 : ¬ v 348 ∨ ¬ v 136 ∨ v 20
  c2271 : ¬ v 349 ∨ ¬ v 144 ∨ v 21
  c2272 : v 20 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 ∨ v 349
  c2273 : ¬ v 350 ∨ v 80
  c2274 : ¬ v 350 ∨ ¬ v 78
  c2282 : ¬ v 351 ∨ v 87
  c2291 : ¬ v 352 ∨ v 94
  c2292 : ¬ v 352 ∨ ¬ v 92
  c2296 : ¬ v 352 ∨ ¬ v 127 ∨ v 25
  c2298 : ¬ v 352 ∨ ¬ v 129 ∨ v 27
  c2299 : ¬ v 352 ∨ ¬ v 130 ∨ v 28
  c2300 : ¬ v 353 ∨ v 101
  c2301 : ¬ v 353 ∨ ¬ v 99
  c2304 : ¬ v 353 ∨ ¬ v 133 ∨ v 24
  c2308 : ¬ v 353 ∨ ¬ v 137 ∨ v 28
  c2310 : ¬ v 354 ∨ ¬ v 106
  c2317 : ¬ v 354 ∨ ¬ v 144 ∨ v 28
  c2318 : v 27 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354
  c2319 : ¬ v 355 ∨ v 80
  c2328 : ¬ v 356 ∨ v 87
  c2339 : ¬ v 357 ∨ ¬ v 89 ∨ v 29
  c2347 : ¬ v 358 ∨ ¬ v 100
  c2363 : ¬ v 359 ∨ ¬ v 144 ∨ v 35
  c2364 : v 34 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359
  c2365 : ¬ v 360 ∨ v 80
  c2366 : ¬ v 360 ∨ ¬ v 81
  c2374 : ¬ v 361 ∨ v 87
  c2383 : ¬ v 362 ∨ v 94
  c2384 : ¬ v 362 ∨ ¬ v 95
  c2390 : ¬ v 362 ∨ ¬ v 129 ∨ v 48
  c2392 : ¬ v 363 ∨ v 101
  c2393 : ¬ v 363 ∨ ¬ v 102
  c2394 : ¬ v 363 ∨ ¬ v 96 ∨ v 43
  c2396 : ¬ v 363 ∨ ¬ v 133 ∨ v 45
  c2409 : ¬ v 364 ∨ ¬ v 144 ∨ v 49
  c2410 : v 48 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c2411 : ¬ v 88
  c2413 : v 370 ∨ v 371 ∨ v 372 ∨ v 373
  c2414 : ¬ v 370 ∨ v 81
  c2416 : ¬ v 371 ∨ v 88
  c2418 : ¬ v 372 ∨ v 95
  c2419 : ¬ v 372 ∨ v 73
  c2420 : ¬ v 373 ∨ v 102
  c2421 : ¬ v 373 ∨ v 74
  c2427 : ¬ v 416 ∨ ¬ v 379 ∨ v 1
  c2429 : ¬ v 416 ∨ ¬ v 391 ∨ v 5
  c2430 : ¬ v 416 ∨ ¬ v 397 ∨ v 7
  c2431 : ¬ v 416 ∨ ¬ v 403 ∨ v 9
  c2432 : ¬ v 416 ∨ ¬ v 409 ∨ v 11
  c2433 : ¬ v 416 ∨ ¬ v 415 ∨ v 13
  c2435 : ¬ v 417 ∨ ¬ v 63
  c2443 : ¬ v 418 ∨ v 88
  c2452 : ¬ v 419 ∨ v 95
  c2454 : ¬ v 419 ∨ ¬ v 89 ∨ v 1

structure Input10 (v : Nat → Prop) : Prop where
  c2455 : ¬ v 419 ∨ ¬ v 125 ∨ v 2
  c2456 : ¬ v 419 ∨ ¬ v 126 ∨ v 5
  c2461 : ¬ v 420 ∨ v 102
  c2463 : ¬ v 420 ∨ ¬ v 96 ∨ v 1
  c2470 : ¬ v 421 ∨ v 109
  c2478 : ¬ v 421 ∨ ¬ v 144 ∨ v 13
  c2479 : v 416 ∨ v 417 ∨ v 418 ∨ v 419 ∨ v 420 ∨ v 421
  c2483 : ¬ v 422 ∨ ¬ v 397 ∨ v 8
  c2486 : ¬ v 422 ∨ ¬ v 415 ∨ v 14
  c2488 : ¬ v 423 ∨ ¬ v 76
  c2496 : ¬ v 424 ∨ v 88
  c2505 : ¬ v 425 ∨ v 95
  c2506 : ¬ v 425 ∨ ¬ v 90
  c2514 : ¬ v 426 ∨ v 102
  c2523 : ¬ v 427 ∨ v 109
  c2532 : v 422 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426 ∨ v 427
  c2533 : ¬ v 428 ∨ ¬ v 379 ∨ v 15
  c2534 : ¬ v 428 ∨ ¬ v 385 ∨ v 16
  c2535 : ¬ v 428 ∨ ¬ v 391 ∨ v 17
  c2537 : ¬ v 428 ∨ ¬ v 403 ∨ v 19
  c2539 : ¬ v 428 ∨ ¬ v 415 ∨ v 21
  c2540 : ¬ v 429 ∨ v 81
  c2541 : ¬ v 429 ∨ ¬ v 77
  c2549 : ¬ v 430 ∨ v 88
  c2558 : ¬ v 431 ∨ v 95
  c2559 : ¬ v 431 ∨ ¬ v 91
  c2561 : ¬ v 431 ∨ ¬ v 125 ∨ v 16
  c2562 : ¬ v 431 ∨ ¬ v 126 ∨ v 17
  c2565 : ¬ v 431 ∨ ¬ v 129 ∨ v 20
  c2567 : ¬ v 432 ∨ v 102
  c2568 : ¬ v 432 ∨ ¬ v 98
  c2575 : ¬ v 432 ∨ ¬ v 137 ∨ v 21
  c2576 : ¬ v 433 ∨ v 109
  c2584 : ¬ v 433 ∨ ¬ v 144 ∨ v 21
  c2585 : v 428 ∨ v 429 ∨ v 430 ∨ v 431 ∨ v 432 ∨ v 433
  c2586 : ¬ v 434 ∨ ¬ v 379 ∨ v 22
  c2587 : ¬ v 434 ∨ ¬ v 385 ∨ v 23
  c2588 : ¬ v 434 ∨ ¬ v 391 ∨ v 24
  c2589 : ¬ v 434 ∨ ¬ v 397 ∨ v 25
  c2590 : ¬ v 434 ∨ ¬ v 403 ∨ v 26
  c2591 : ¬ v 434 ∨ ¬ v 409 ∨ v 27
  c2592 : ¬ v 434 ∨ ¬ v 415 ∨ v 28
  c2593 : ¬ v 435 ∨ v 81
  c2594 : ¬ v 435 ∨ ¬ v 78
  c2602 : ¬ v 436 ∨ v 88
  c2611 : ¬ v 437 ∨ v 95
  c2612 : ¬ v 437 ∨ ¬ v 92
  c2614 : ¬ v 437 ∨ ¬ v 125 ∨ v 23
  c2615 : ¬ v 437 ∨ ¬ v 126 ∨ v 24
  c2616 : ¬ v 437 ∨ ¬ v 127 ∨ v 25
  c2618 : ¬ v 437 ∨ ¬ v 129 ∨ v 27
  c2619 : ¬ v 437 ∨ ¬ v 130 ∨ v 28
  c2620 : ¬ v 438 ∨ v 102
  c2621 : ¬ v 438 ∨ ¬ v 99
  c2622 : ¬ v 438 ∨ ¬ v 96 ∨ v 22
  c2628 : ¬ v 438 ∨ ¬ v 137 ∨ v 28
  c2629 : ¬ v 439 ∨ v 109
  c2630 : ¬ v 439 ∨ ¬ v 106
  c2637 : ¬ v 439 ∨ ¬ v 144 ∨ v 28
  c2638 : v 434 ∨ v 435 ∨ v 436 ∨ v 437 ∨ v 438 ∨ v 439
  c2639 : ¬ v 440 ∨ ¬ v 379 ∨ v 29
  c2640 : ¬ v 440 ∨ ¬ v 385 ∨ v 30
  c2641 : ¬ v 440 ∨ ¬ v 391 ∨ v 31
  c2642 : ¬ v 440 ∨ ¬ v 397 ∨ v 32
  c2643 : ¬ v 440 ∨ ¬ v 403 ∨ v 33
  c2645 : ¬ v 440 ∨ ¬ v 415 ∨ v 35
  c2646 : ¬ v 441 ∨ v 81
  c2647 : ¬ v 441 ∨ ¬ v 79
  c2655 : ¬ v 442 ∨ v 88
  c2664 : ¬ v 443 ∨ v 95
  c2665 : ¬ v 443 ∨ ¬ v 93
  c2666 : ¬ v 443 ∨ ¬ v 89 ∨ v 29
  c2667 : ¬ v 443 ∨ ¬ v 125 ∨ v 30
  c2668 : ¬ v 443 ∨ ¬ v 126 ∨ v 31
  c2669 : ¬ v 443 ∨ ¬ v 127 ∨ v 32
  c2670 : ¬ v 443 ∨ ¬ v 128 ∨ v 33
  c2672 : ¬ v 443 ∨ ¬ v 130 ∨ v 35
  c2673 : ¬ v 444 ∨ v 102
  c2674 : ¬ v 444 ∨ ¬ v 100
  c2675 : ¬ v 444 ∨ ¬ v 96 ∨ v 29

structure Input11 (v : Nat → Prop) : Prop where
  c2676 : ¬ v 444 ∨ ¬ v 132 ∨ v 30
  c2677 : ¬ v 444 ∨ ¬ v 133 ∨ v 31
  c2679 : ¬ v 444 ∨ ¬ v 135 ∨ v 33
  c2681 : ¬ v 444 ∨ ¬ v 137 ∨ v 35
  c2682 : ¬ v 445 ∨ v 109
  c2683 : ¬ v 445 ∨ ¬ v 107
  c2690 : ¬ v 445 ∨ ¬ v 144 ∨ v 35
  c2691 : v 440 ∨ v 441 ∨ v 442 ∨ v 443 ∨ v 444 ∨ v 445
  c2692 : ¬ v 446 ∨ ¬ v 379 ∨ v 36
  c2694 : ¬ v 446 ∨ ¬ v 391 ∨ v 38
  c2695 : ¬ v 446 ∨ ¬ v 397 ∨ v 39
  c2697 : ¬ v 446 ∨ ¬ v 409 ∨ v 41
  c2698 : ¬ v 446 ∨ ¬ v 415 ∨ v 42
  c2699 : ¬ v 447 ∨ v 81
  c2700 : ¬ v 447 ∨ ¬ v 80
  c2708 : ¬ v 448 ∨ v 88
  c2717 : ¬ v 449 ∨ v 95
  c2718 : ¬ v 449 ∨ ¬ v 94
  c2719 : ¬ v 449 ∨ ¬ v 89 ∨ v 36
  c2720 : ¬ v 449 ∨ ¬ v 125 ∨ v 37
  c2721 : ¬ v 449 ∨ ¬ v 126 ∨ v 38
  c2724 : ¬ v 449 ∨ ¬ v 129 ∨ v 41
  c2726 : ¬ v 450 ∨ v 102
  c2727 : ¬ v 450 ∨ ¬ v 101
  c2728 : ¬ v 450 ∨ ¬ v 96 ∨ v 36
  c2730 : ¬ v 450 ∨ ¬ v 133 ∨ v 38
  c2733 : ¬ v 450 ∨ ¬ v 136 ∨ v 41
  c2734 : ¬ v 450 ∨ ¬ v 137 ∨ v 42
  c2735 : ¬ v 451 ∨ v 109
  c2736 : ¬ v 451 ∨ ¬ v 108
  c2743 : ¬ v 451 ∨ ¬ v 144 ∨ v 42
  c2744 : v 446 ∨ v 447 ∨ v 448 ∨ v 449 ∨ v 450 ∨ v 451
  c2759 : ¬ v 73 ∨ ¬ v 89
  c2760 : ¬ v 73 ∨ ¬ v 125
  c2761 : ¬ v 73 ∨ ¬ v 126
  c2762 : ¬ v 73 ∨ ¬ v 127
  c2763 : ¬ v 73 ∨ ¬ v 128
  c2764 : ¬ v 73 ∨ ¬ v 129
  c2765 : ¬ v 73 ∨ ¬ v 130
  c2766 : ¬ v 74 ∨ ¬ v 96
  c2767 : ¬ v 74 ∨ ¬ v 132
  c2768 : ¬ v 74 ∨ ¬ v 133
  c2769 : ¬ v 74 ∨ ¬ v 134
  c2770 : ¬ v 74 ∨ ¬ v 135
  c2771 : ¬ v 74 ∨ ¬ v 136
  c2772 : ¬ v 74 ∨ ¬ v 137
  c2779 : v 144
  c2780 : ¬ v 75
  c2781 : v 452 ∨ v 453 ∨ v 454 ∨ v 455 ∨ v 456
  c2782 : v 457 ∨ v 458 ∨ v 459 ∨ v 460
  c2783 : ¬ v 457 ∨ v 75
  c2785 : ¬ v 458 ∨ v 82
  c2787 : ¬ v 459 ∨ v 89
  c2788 : ¬ v 459 ∨ v 463
  c2789 : ¬ v 460 ∨ v 96
  c2790 : ¬ v 460 ∨ v 464
  c2791 : ¬ v 452 ∨ v 75
  c2799 : ¬ v 453 ∨ v 82
  c2801 : ¬ v 453 ∨ ¬ v 118 ∨ v 2
  c2802 : ¬ v 453 ∨ ¬ v 119 ∨ v 5
  c2803 : ¬ v 453 ∨ ¬ v 120 ∨ v 7
  c2805 : ¬ v 453 ∨ ¬ v 122 ∨ v 11
  c2806 : ¬ v 453 ∨ ¬ v 123 ∨ v 13
  c2807 : ¬ v 454 ∨ v 89
  c2808 : ¬ v 454 ∨ ¬ v 64
  c2810 : ¬ v 454 ∨ ¬ v 126 ∨ v 5
  c2811 : ¬ v 454 ∨ ¬ v 127 ∨ v 7
  c2812 : ¬ v 454 ∨ ¬ v 128 ∨ v 9
  c2813 : ¬ v 454 ∨ ¬ v 129 ∨ v 11
  c2814 : ¬ v 454 ∨ ¬ v 130 ∨ v 13
  c2815 : ¬ v 455 ∨ v 96
  c2816 : ¬ v 455 ∨ ¬ v 65
  c2817 : ¬ v 455 ∨ ¬ v 132 ∨ v 2
  c2819 : ¬ v 455 ∨ ¬ v 134 ∨ v 7
  c2820 : ¬ v 455 ∨ ¬ v 135 ∨ v 9
  c2821 : ¬ v 455 ∨ ¬ v 136 ∨ v 11
  c2822 : ¬ v 455 ∨ ¬ v 137 ∨ v 13
  c2823 : ¬ v 456 ∨ v 379
  c2826 : ¬ v 456 ∨ ¬ v 391 ∨ v 5
  c2827 : ¬ v 456 ∨ ¬ v 397 ∨ v 7

structure Input12 (v : Nat → Prop) : Prop where
  c2831 : ¬ v 465 ∨ v 75
  c2841 : ¬ v 466 ∨ ¬ v 118
  c2849 : ¬ v 467 ∨ v 89
  c2851 : ¬ v 467 ∨ ¬ v 64 ∨ v 2
  c2852 : ¬ v 467 ∨ ¬ v 90 ∨ v 4
  c2858 : ¬ v 468 ∨ v 96
  c2861 : ¬ v 468 ∨ ¬ v 97 ∨ v 4
  c2862 : ¬ v 468 ∨ ¬ v 98 ∨ v 16
  c2863 : ¬ v 468 ∨ ¬ v 99 ∨ v 23
  c2867 : ¬ v 469 ∨ v 379
  c2868 : ¬ v 469 ∨ ¬ v 385
  c2875 : ¬ v 469 ∨ ¬ v 56 ∨ v 44
  c2876 : v 2 ∨ v 465 ∨ v 466 ∨ v 467 ∨ v 468 ∨ v 469
  c2877 : ¬ v 470 ∨ v 75
  c2886 : ¬ v 471 ∨ v 82
  c2887 : ¬ v 471 ∨ ¬ v 119
  c2895 : ¬ v 472 ∨ v 89
  c2896 : ¬ v 472 ∨ ¬ v 126
  c2897 : ¬ v 472 ∨ ¬ v 64 ∨ v 5
  c2898 : ¬ v 472 ∨ ¬ v 90 ∨ v 6
  c2899 : ¬ v 472 ∨ ¬ v 91 ∨ v 17
  c2901 : ¬ v 472 ∨ ¬ v 93 ∨ v 31
  c2903 : ¬ v 472 ∨ ¬ v 95 ∨ v 45
  c2904 : ¬ v 473 ∨ v 96
  c2905 : ¬ v 473 ∨ ¬ v 133
  c2908 : ¬ v 473 ∨ ¬ v 98 ∨ v 17
  c2909 : ¬ v 473 ∨ ¬ v 99 ∨ v 24
  c2910 : ¬ v 473 ∨ ¬ v 100 ∨ v 31
  c2913 : ¬ v 474 ∨ v 379
  c2914 : ¬ v 474 ∨ ¬ v 391
  c2921 : ¬ v 474 ∨ ¬ v 56 ∨ v 45
  c2922 : v 5 ∨ v 470 ∨ v 471 ∨ v 472 ∨ v 473 ∨ v 474
  c2923 : ¬ v 475 ∨ v 75
  c2932 : ¬ v 476 ∨ v 82
  c2933 : ¬ v 476 ∨ ¬ v 120
  c2941 : ¬ v 477 ∨ v 89
  c2942 : ¬ v 477 ∨ ¬ v 127
  c2943 : ¬ v 477 ∨ ¬ v 64 ∨ v 7
  c2944 : ¬ v 477 ∨ ¬ v 90 ∨ v 8
  c2945 : ¬ v 477 ∨ ¬ v 91 ∨ v 18
  c2946 : ¬ v 477 ∨ ¬ v 92 ∨ v 25
  c2947 : ¬ v 477 ∨ ¬ v 93 ∨ v 32
  c2950 : ¬ v 478 ∨ v 96
  c2951 : ¬ v 478 ∨ ¬ v 134
  c2954 : ¬ v 478 ∨ ¬ v 98 ∨ v 18
  c2955 : ¬ v 478 ∨ ¬ v 99 ∨ v 25
  c2956 : ¬ v 478 ∨ ¬ v 100 ∨ v 32
  c2958 : ¬ v 478 ∨ ¬ v 102 ∨ v 46
  c2959 : ¬ v 479 ∨ v 379
  c2960 : ¬ v 479 ∨ ¬ v 397
  c2967 : ¬ v 479 ∨ ¬ v 56 ∨ v 46
  c2968 : v 7 ∨ v 475 ∨ v 476 ∨ v 477 ∨ v 478 ∨ v 479
  c2969 : ¬ v 480 ∨ v 75
  c2978 : ¬ v 481 ∨ v 82
  c2979 : ¬ v 481 ∨ ¬ v 121
  c2987 : ¬ v 482 ∨ v 89
  c2988 : ¬ v 482 ∨ ¬ v 128
  c2992 : ¬ v 482 ∨ ¬ v 92 ∨ v 26
  c2993 : ¬ v 482 ∨ ¬ v 93 ∨ v 33
  c2996 : ¬ v 483 ∨ v 96
  c3000 : ¬ v 483 ∨ ¬ v 98 ∨ v 19
  c3001 : ¬ v 483 ∨ ¬ v 99 ∨ v 26
  c3002 : ¬ v 483 ∨ ¬ v 100 ∨ v 33
  c3005 : ¬ v 484 ∨ v 379
  c3006 : ¬ v 484 ∨ ¬ v 403
  c3013 : ¬ v 484 ∨ ¬ v 56 ∨ v 47
  c3014 : v 9 ∨ v 480 ∨ v 481 ∨ v 482 ∨ v 483 ∨ v 484
  c3015 : ¬ v 485 ∨ v 75
  c3024 : ¬ v 486 ∨ v 82
  c3025 : ¬ v 486 ∨ ¬ v 122
  c3033 : ¬ v 487 ∨ v 89
  c3034 : ¬ v 487 ∨ ¬ v 129
  c3035 : ¬ v 487 ∨ ¬ v 64 ∨ v 11
  c3036 : ¬ v 487 ∨ ¬ v 90 ∨ v 12
  c3037 : ¬ v 487 ∨ ¬ v 91 ∨ v 20
  c3041 : ¬ v 487 ∨ ¬ v 95 ∨ v 48
  c3042 : ¬ v 488 ∨ v 96
  c3043 : ¬ v 488 ∨ ¬ v 136
  c3045 : ¬ v 488 ∨ ¬ v 97 ∨ v 12
  c3046 : ¬ v 488 ∨ ¬ v 98 ∨ v 20

structure Input13 (v : Nat → Prop) : Prop where
  c3047 : ¬ v 488 ∨ ¬ v 99 ∨ v 27
  c3048 : ¬ v 488 ∨ ¬ v 100 ∨ v 34
  c3050 : ¬ v 488 ∨ ¬ v 102 ∨ v 48
  c3051 : ¬ v 489 ∨ v 379
  c3052 : ¬ v 489 ∨ ¬ v 409
  c3059 : ¬ v 489 ∨ ¬ v 56 ∨ v 48
  c3060 : v 11 ∨ v 485 ∨ v 486 ∨ v 487 ∨ v 488 ∨ v 489
  c3061 : ¬ v 490 ∨ v 75
  c3070 : ¬ v 491 ∨ v 82
  c3071 : ¬ v 491 ∨ ¬ v 123
  c3079 : ¬ v 492 ∨ v 89
  c3080 : ¬ v 492 ∨ ¬ v 130
  c3088 : ¬ v 493 ∨ v 96
  c3089 : ¬ v 493 ∨ ¬ v 137
  c3097 : ¬ v 494 ∨ v 379
  c3098 : ¬ v 494 ∨ ¬ v 415
  c3106 : v 13 ∨ v 490 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494
  c3107 : ¬ v 111
  c3108 : v 495 ∨ v 496 ∨ v 497 ∨ v 498 ∨ v 499
  c3109 : v 500 ∨ v 501 ∨ v 502 ∨ v 503
  c3110 : ¬ v 500 ∨ v 111
  c3112 : ¬ v 501 ∨ v 118
  c3114 : ¬ v 502 ∨ v 125
  c3115 : ¬ v 502 ∨ v 463
  c3116 : ¬ v 503 ∨ v 132
  c3117 : ¬ v 503 ∨ v 464
  c3118 : ¬ v 495 ∨ v 111
  c3126 : ¬ v 496 ∨ v 118
  c3128 : ¬ v 496 ∨ ¬ v 82 ∨ v 3
  c3129 : ¬ v 496 ∨ ¬ v 119 ∨ v 6
  c3130 : ¬ v 496 ∨ ¬ v 120 ∨ v 8
  c3131 : ¬ v 496 ∨ ¬ v 121 ∨ v 10
  c3132 : ¬ v 496 ∨ ¬ v 122 ∨ v 12
  c3133 : ¬ v 496 ∨ ¬ v 123 ∨ v 14
  c3134 : ¬ v 497 ∨ v 125
  c3135 : ¬ v 497 ∨ ¬ v 90
  c3136 : ¬ v 497 ∨ ¬ v 89 ∨ v 3
  c3138 : ¬ v 497 ∨ ¬ v 127 ∨ v 8
  c3139 : ¬ v 497 ∨ ¬ v 128 ∨ v 10
  c3140 : ¬ v 497 ∨ ¬ v 129 ∨ v 12
  c3141 : ¬ v 497 ∨ ¬ v 130 ∨ v 14
  c3142 : ¬ v 498 ∨ v 132
  c3143 : ¬ v 498 ∨ ¬ v 97
  c3144 : ¬ v 498 ∨ ¬ v 96 ∨ v 3
  c3146 : ¬ v 498 ∨ ¬ v 134 ∨ v 8
  c3149 : ¬ v 498 ∨ ¬ v 137 ∨ v 14
  c3150 : ¬ v 499 ∨ v 385
  c3152 : ¬ v 499 ∨ ¬ v 379 ∨ v 3
  c3153 : ¬ v 499 ∨ ¬ v 391 ∨ v 6
  c3154 : ¬ v 499 ∨ ¬ v 397 ∨ v 8
  c3155 : ¬ v 499 ∨ ¬ v 403 ∨ v 10
  c3157 : ¬ v 499 ∨ ¬ v 415 ∨ v 14
  c3158 : ¬ v 504 ∨ v 111
  c3168 : ¬ v 505 ∨ ¬ v 82
  c3176 : ¬ v 506 ∨ v 125
  c3177 : ¬ v 506 ∨ ¬ v 89
  c3178 : ¬ v 506 ∨ ¬ v 64 ∨ v 1
  c3179 : ¬ v 506 ∨ ¬ v 90 ∨ v 3
  c3180 : ¬ v 506 ∨ ¬ v 91 ∨ v 15
  c3185 : ¬ v 507 ∨ v 132
  c3188 : ¬ v 507 ∨ ¬ v 97 ∨ v 3
  c3190 : ¬ v 507 ∨ ¬ v 99 ∨ v 22
  c3191 : ¬ v 507 ∨ ¬ v 100 ∨ v 29
  c3194 : ¬ v 508 ∨ v 385
  c3195 : ¬ v 508 ∨ ¬ v 379
  c3202 : ¬ v 508 ∨ ¬ v 56 ∨ v 43
  c3203 : v 3 ∨ v 504 ∨ v 505 ∨ v 506 ∨ v 507 ∨ v 508
  c3204 : ¬ v 509 ∨ v 111
  c3214 : ¬ v 510 ∨ ¬ v 119
  c3222 : ¬ v 511 ∨ v 125
  c3223 : ¬ v 511 ∨ ¬ v 126
  c3224 : ¬ v 511 ∨ ¬ v 64 ∨ v 5
  c3225 : ¬ v 511 ∨ ¬ v 90 ∨ v 6
  c3226 : ¬ v 511 ∨ ¬ v 91 ∨ v 17
  c3228 : ¬ v 511 ∨ ¬ v 93 ∨ v 31
  c3231 : ¬ v 512 ∨ v 132
  c3232 : ¬ v 512 ∨ ¬ v 133
  c3235 : ¬ v 512 ∨ ¬ v 98 ∨ v 17
  c3236 : ¬ v 512 ∨ ¬ v 99 ∨ v 24
  c3237 : ¬ v 512 ∨ ¬ v 100 ∨ v 31

structure Input14 (v : Nat → Prop) : Prop where
  c3240 : ¬ v 513 ∨ v 385
  c3241 : ¬ v 513 ∨ ¬ v 391
  c3248 : ¬ v 513 ∨ ¬ v 56 ∨ v 45
  c3249 : v 6 ∨ v 509 ∨ v 510 ∨ v 511 ∨ v 512 ∨ v 513
  c3250 : ¬ v 514 ∨ v 111
  c3260 : ¬ v 515 ∨ ¬ v 120
  c3268 : ¬ v 516 ∨ v 125
  c3269 : ¬ v 516 ∨ ¬ v 127
  c3270 : ¬ v 516 ∨ ¬ v 64 ∨ v 7
  c3271 : ¬ v 516 ∨ ¬ v 90 ∨ v 8
  c3272 : ¬ v 516 ∨ ¬ v 91 ∨ v 18
  c3273 : ¬ v 516 ∨ ¬ v 92 ∨ v 25
  c3274 : ¬ v 516 ∨ ¬ v 93 ∨ v 32
  c3276 : ¬ v 516 ∨ ¬ v 95 ∨ v 46
  c3277 : ¬ v 517 ∨ v 132
  c3281 : ¬ v 517 ∨ ¬ v 98 ∨ v 18
  c3282 : ¬ v 517 ∨ ¬ v 99 ∨ v 25
  c3283 : ¬ v 517 ∨ ¬ v 100 ∨ v 32
  c3286 : ¬ v 518 ∨ v 385
  c3287 : ¬ v 518 ∨ ¬ v 397
  c3294 : ¬ v 518 ∨ ¬ v 56 ∨ v 46
  c3295 : v 8 ∨ v 514 ∨ v 515 ∨ v 516 ∨ v 517 ∨ v 518
  c3296 : ¬ v 519 ∨ v 111
  c3305 : ¬ v 520 ∨ v 118
  c3306 : ¬ v 520 ∨ ¬ v 121
  c3314 : ¬ v 521 ∨ v 125
  c3315 : ¬ v 521 ∨ ¬ v 128
  c3317 : ¬ v 521 ∨ ¬ v 90 ∨ v 10
  c3323 : ¬ v 522 ∨ v 132
  c3324 : ¬ v 522 ∨ ¬ v 135
  c3329 : ¬ v 522 ∨ ¬ v 100 ∨ v 33
  c3333 : ¬ v 523 ∨ ¬ v 403
  c3340 : ¬ v 523 ∨ ¬ v 56 ∨ v 47
  c3341 : v 10 ∨ v 519 ∨ v 520 ∨ v 521 ∨ v 522 ∨ v 523
  c3342 : ¬ v 524 ∨ v 111
  c3352 : ¬ v 525 ∨ ¬ v 122
  c3360 : ¬ v 526 ∨ v 125
  c3361 : ¬ v 526 ∨ ¬ v 129
  c3362 : ¬ v 526 ∨ ¬ v 64 ∨ v 11
  c3363 : ¬ v 526 ∨ ¬ v 90 ∨ v 12
  c3364 : ¬ v 526 ∨ ¬ v 91 ∨ v 20
  c3369 : ¬ v 527 ∨ v 132
  c3373 : ¬ v 527 ∨ ¬ v 98 ∨ v 20
  c3375 : ¬ v 527 ∨ ¬ v 100 ∨ v 34
  c3377 : ¬ v 527 ∨ ¬ v 102 ∨ v 48
  c3378 : ¬ v 528 ∨ v 385
  c3379 : ¬ v 528 ∨ ¬ v 409
  c3386 : ¬ v 528 ∨ ¬ v 56 ∨ v 48
  c3387 : v 12 ∨ v 524 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 528
  c3388 : ¬ v 529 ∨ v 111
  c3398 : ¬ v 530 ∨ ¬ v 123
  c3406 : ¬ v 531 ∨ v 125
  c3415 : ¬ v 532 ∨ v 132
  c3416 : ¬ v 532 ∨ ¬ v 137
  c3424 : ¬ v 533 ∨ v 385
  c3425 : ¬ v 533 ∨ ¬ v 415
  c3433 : v 14 ∨ v 529 ∨ v 530 ∨ v 531 ∨ v 532 ∨ v 533
  c3434 : ¬ v 112
  c3435 : v 534 ∨ v 535 ∨ v 536 ∨ v 537 ∨ v 538
  c3436 : v 539 ∨ v 540 ∨ v 541 ∨ v 542
  c3437 : ¬ v 539 ∨ v 112
  c3439 : ¬ v 540 ∨ v 119
  c3441 : ¬ v 541 ∨ v 126
  c3442 : ¬ v 541 ∨ v 463
  c3443 : ¬ v 542 ∨ v 133
  c3444 : ¬ v 542 ∨ v 464
  c3445 : ¬ v 534 ∨ v 112
  c3453 : ¬ v 535 ∨ v 119
  c3455 : ¬ v 535 ∨ ¬ v 82 ∨ v 15
  c3456 : ¬ v 535 ∨ ¬ v 118 ∨ v 16
  c3457 : ¬ v 535 ∨ ¬ v 120 ∨ v 18
  c3458 : ¬ v 535 ∨ ¬ v 121 ∨ v 19
  c3459 : ¬ v 535 ∨ ¬ v 122 ∨ v 20
  c3460 : ¬ v 535 ∨ ¬ v 123 ∨ v 21
  c3461 : ¬ v 536 ∨ v 126
  c3462 : ¬ v 536 ∨ ¬ v 91
  c3463 : ¬ v 536 ∨ ¬ v 89 ∨ v 15
  c3464 : ¬ v 536 ∨ ¬ v 125 ∨ v 16
  c3465 : ¬ v 536 ∨ ¬ v 127 ∨ v 18
  c3466 : ¬ v 536 ∨ ¬ v 128 ∨ v 19

structure Input15 (v : Nat → Prop) : Prop where
  c3467 : ¬ v 536 ∨ ¬ v 129 ∨ v 20
  c3468 : ¬ v 536 ∨ ¬ v 130 ∨ v 21
  c3469 : ¬ v 537 ∨ v 133
  c3470 : ¬ v 537 ∨ ¬ v 98
  c3471 : ¬ v 537 ∨ ¬ v 96 ∨ v 15
  c3472 : ¬ v 537 ∨ ¬ v 132 ∨ v 16
  c3473 : ¬ v 537 ∨ ¬ v 134 ∨ v 18
  c3474 : ¬ v 537 ∨ ¬ v 135 ∨ v 19
  c3475 : ¬ v 537 ∨ ¬ v 136 ∨ v 20
  c3476 : ¬ v 537 ∨ ¬ v 137 ∨ v 21
  c3477 : ¬ v 538 ∨ v 391
  c3479 : ¬ v 538 ∨ ¬ v 379 ∨ v 15
  c3480 : ¬ v 538 ∨ ¬ v 385 ∨ v 16
  c3481 : ¬ v 538 ∨ ¬ v 397 ∨ v 18
  c3482 : ¬ v 538 ∨ ¬ v 403 ∨ v 19
  c3483 : ¬ v 538 ∨ ¬ v 409 ∨ v 20
  c3484 : ¬ v 538 ∨ ¬ v 415 ∨ v 21
  c3485 : ¬ v 543 ∨ v 112
  c3494 : ¬ v 544 ∨ v 119
  c3495 : ¬ v 544 ∨ ¬ v 82
  c3503 : ¬ v 545 ∨ v 126
  c3504 : ¬ v 545 ∨ ¬ v 89
  c3505 : ¬ v 545 ∨ ¬ v 64 ∨ v 1
  c3506 : ¬ v 545 ∨ ¬ v 90 ∨ v 3
  c3507 : ¬ v 545 ∨ ¬ v 91 ∨ v 15
  c3509 : ¬ v 545 ∨ ¬ v 93 ∨ v 29
  c3512 : ¬ v 546 ∨ v 133
  c3513 : ¬ v 546 ∨ ¬ v 96
  c3516 : ¬ v 546 ∨ ¬ v 98 ∨ v 15
  c3517 : ¬ v 546 ∨ ¬ v 99 ∨ v 22
  c3518 : ¬ v 546 ∨ ¬ v 100 ∨ v 29
  c3519 : ¬ v 546 ∨ ¬ v 101 ∨ v 36
  c3520 : ¬ v 546 ∨ ¬ v 102 ∨ v 43
  c3521 : ¬ v 547 ∨ v 391
  c3522 : ¬ v 547 ∨ ¬ v 379
  c3529 : ¬ v 547 ∨ ¬ v 56 ∨ v 43
  c3530 : v 15 ∨ v 543 ∨ v 544 ∨ v 545 ∨ v 546 ∨ v 547
  c3531 : ¬ v 548 ∨ v 112
  c3541 : ¬ v 549 ∨ ¬ v 118
  c3549 : ¬ v 550 ∨ v 126
  c3550 : ¬ v 550 ∨ ¬ v 125
  c3552 : ¬ v 550 ∨ ¬ v 90 ∨ v 4
  c3553 : ¬ v 550 ∨ ¬ v 91 ∨ v 16
  c3554 : ¬ v 550 ∨ ¬ v 92 ∨ v 23
  c3555 : ¬ v 550 ∨ ¬ v 93 ∨ v 30
  c3557 : ¬ v 550 ∨ ¬ v 95 ∨ v 44
  c3558 : ¬ v 551 ∨ v 133
  c3559 : ¬ v 551 ∨ ¬ v 132
  c3562 : ¬ v 551 ∨ ¬ v 98 ∨ v 16
  c3564 : ¬ v 551 ∨ ¬ v 100 ∨ v 30
  c3567 : ¬ v 552 ∨ v 391
  c3568 : ¬ v 552 ∨ ¬ v 385
  c3575 : ¬ v 552 ∨ ¬ v 56 ∨ v 44
  c3576 : v 16 ∨ v 548 ∨ v 549 ∨ v 550 ∨ v 551 ∨ v 552
  c3577 : ¬ v 553 ∨ v 112
  c3586 : ¬ v 554 ∨ v 119
  c3587 : ¬ v 554 ∨ ¬ v 120
  c3595 : ¬ v 555 ∨ v 126
  c3596 : ¬ v 555 ∨ ¬ v 127
  c3597 : ¬ v 555 ∨ ¬ v 64 ∨ v 7
  c3598 : ¬ v 555 ∨ ¬ v 90 ∨ v 8
  c3599 : ¬ v 555 ∨ ¬ v 91 ∨ v 18
  c3600 : ¬ v 555 ∨ ¬ v 92 ∨ v 25
  c3603 : ¬ v 555 ∨ ¬ v 95 ∨ v 46
  c3604 : ¬ v 556 ∨ v 133
  c3608 : ¬ v 556 ∨ ¬ v 98 ∨ v 18
  c3609 : ¬ v 556 ∨ ¬ v 99 ∨ v 25
  c3612 : ¬ v 556 ∨ ¬ v 102 ∨ v 46
  c3613 : ¬ v 557 ∨ v 391
  c3614 : ¬ v 557 ∨ ¬ v 397
  c3621 : ¬ v 557 ∨ ¬ v 56 ∨ v 46
  c3622 : v 18 ∨ v 553 ∨ v 554 ∨ v 555 ∨ v 556 ∨ v 557
  c3623 : ¬ v 558 ∨ v 112
  c3632 : ¬ v 559 ∨ v 119
  c3633 : ¬ v 559 ∨ ¬ v 121
  c3641 : ¬ v 560 ∨ v 126
  c3642 : ¬ v 560 ∨ ¬ v 128
  c3643 : ¬ v 560 ∨ ¬ v 64 ∨ v 9
  c3645 : ¬ v 560 ∨ ¬ v 91 ∨ v 19
  c3647 : ¬ v 560 ∨ ¬ v 93 ∨ v 33

structure Input16 (v : Nat → Prop) : Prop where
  c3650 : ¬ v 561 ∨ v 133
  c3656 : ¬ v 561 ∨ ¬ v 100 ∨ v 33
  c3659 : ¬ v 562 ∨ v 391
  c3660 : ¬ v 562 ∨ ¬ v 403
  c3667 : ¬ v 562 ∨ ¬ v 56 ∨ v 47
  c3668 : v 19 ∨ v 558 ∨ v 559 ∨ v 560 ∨ v 561 ∨ v 562
  c3669 : ¬ v 563 ∨ v 112
  c3678 : ¬ v 564 ∨ v 119
  c3679 : ¬ v 564 ∨ ¬ v 122
  c3687 : ¬ v 565 ∨ v 126
  c3688 : ¬ v 565 ∨ ¬ v 129
  c3689 : ¬ v 565 ∨ ¬ v 64 ∨ v 11
  c3690 : ¬ v 565 ∨ ¬ v 90 ∨ v 12
  c3691 : ¬ v 565 ∨ ¬ v 91 ∨ v 20
  c3694 : ¬ v 565 ∨ ¬ v 94 ∨ v 41
  c3695 : ¬ v 565 ∨ ¬ v 95 ∨ v 48
  c3696 : ¬ v 566 ∨ v 133
  c3697 : ¬ v 566 ∨ ¬ v 136
  c3700 : ¬ v 566 ∨ ¬ v 98 ∨ v 20
  c3701 : ¬ v 566 ∨ ¬ v 99 ∨ v 27
  c3702 : ¬ v 566 ∨ ¬ v 100 ∨ v 34
  c3703 : ¬ v 566 ∨ ¬ v 101 ∨ v 41
  c3705 : ¬ v 567 ∨ v 391
  c3706 : ¬ v 567 ∨ ¬ v 409
  c3713 : ¬ v 567 ∨ ¬ v 56 ∨ v 48
  c3714 : v 20 ∨ v 563 ∨ v 564 ∨ v 565 ∨ v 566 ∨ v 567
  c3715 : ¬ v 568 ∨ v 112
  c3724 : ¬ v 569 ∨ v 119
  c3725 : ¬ v 569 ∨ ¬ v 123
  c3733 : ¬ v 570 ∨ v 126
  c3734 : ¬ v 570 ∨ ¬ v 130
  c3741 : ¬ v 570 ∨ ¬ v 95 ∨ v 49
  c3742 : ¬ v 571 ∨ v 133
  c3743 : ¬ v 571 ∨ ¬ v 137
  c3747 : ¬ v 571 ∨ ¬ v 99 ∨ v 28
  c3748 : ¬ v 571 ∨ ¬ v 100 ∨ v 35
  c3751 : ¬ v 572 ∨ v 391
  c3752 : ¬ v 572 ∨ ¬ v 415
  c3759 : ¬ v 572 ∨ ¬ v 56 ∨ v 49
  c3760 : v 21 ∨ v 568 ∨ v 569 ∨ v 570 ∨ v 571 ∨ v 572
  c3761 : ¬ v 113
  c3762 : v 573 ∨ v 574 ∨ v 575 ∨ v 576 ∨ v 577
  c3763 : v 578 ∨ v 579 ∨ v 580 ∨ v 581
  c3764 : ¬ v 578 ∨ v 113
  c3766 : ¬ v 579 ∨ v 120
  c3768 : ¬ v 580 ∨ v 127
  c3769 : ¬ v 580 ∨ v 463
  c3770 : ¬ v 581 ∨ v 134
  c3771 : ¬ v 581 ∨ v 464
  c3772 : ¬ v 573 ∨ v 113
  c3780 : ¬ v 574 ∨ v 120
  c3782 : ¬ v 574 ∨ ¬ v 82 ∨ v 22
  c3784 : ¬ v 574 ∨ ¬ v 119 ∨ v 24
  c3786 : ¬ v 574 ∨ ¬ v 122 ∨ v 27
  c3787 : ¬ v 574 ∨ ¬ v 123 ∨ v 28
  c3788 : ¬ v 575 ∨ v 127
  c3789 : ¬ v 575 ∨ ¬ v 92
  c3790 : ¬ v 575 ∨ ¬ v 89 ∨ v 22
  c3792 : ¬ v 575 ∨ ¬ v 126 ∨ v 24
  c3794 : ¬ v 575 ∨ ¬ v 129 ∨ v 27
  c3795 : ¬ v 575 ∨ ¬ v 130 ∨ v 28
  c3796 : ¬ v 576 ∨ v 134
  c3797 : ¬ v 576 ∨ ¬ v 99
  c3798 : ¬ v 576 ∨ ¬ v 96 ∨ v 22
  c3801 : ¬ v 576 ∨ ¬ v 135 ∨ v 26
  c3802 : ¬ v 576 ∨ ¬ v 136 ∨ v 27
  c3803 : ¬ v 576 ∨ ¬ v 137 ∨ v 28
  c3804 : ¬ v 577 ∨ v 397
  c3806 : ¬ v 577 ∨ ¬ v 379 ∨ v 22
  c3807 : ¬ v 577 ∨ ¬ v 385 ∨ v 23
  c3809 : ¬ v 577 ∨ ¬ v 403 ∨ v 26
  c3810 : ¬ v 577 ∨ ¬ v 409 ∨ v 27
  c3811 : ¬ v 577 ∨ ¬ v 415 ∨ v 28
  c3812 : ¬ v 582 ∨ v 113
  c3821 : ¬ v 583 ∨ v 120
  c3822 : ¬ v 583 ∨ ¬ v 82
  c3830 : ¬ v 584 ∨ v 127
  c3831 : ¬ v 584 ∨ ¬ v 89
  c3832 : ¬ v 584 ∨ ¬ v 64 ∨ v 1
  c3833 : ¬ v 584 ∨ ¬ v 90 ∨ v 3

structure Input17 (v : Nat → Prop) : Prop where
  c3834 : ¬ v 584 ∨ ¬ v 91 ∨ v 15
  c3835 : ¬ v 584 ∨ ¬ v 92 ∨ v 22
  c3836 : ¬ v 584 ∨ ¬ v 93 ∨ v 29
  c3838 : ¬ v 584 ∨ ¬ v 95 ∨ v 43
  c3839 : ¬ v 585 ∨ v 134
  c3840 : ¬ v 585 ∨ ¬ v 96
  c3841 : ¬ v 585 ∨ ¬ v 65 ∨ v 1
  c3842 : ¬ v 585 ∨ ¬ v 97 ∨ v 3
  c3844 : ¬ v 585 ∨ ¬ v 99 ∨ v 22
  c3845 : ¬ v 585 ∨ ¬ v 100 ∨ v 29
  c3846 : ¬ v 585 ∨ ¬ v 101 ∨ v 36
  c3847 : ¬ v 585 ∨ ¬ v 102 ∨ v 43
  c3848 : ¬ v 586 ∨ v 397
  c3849 : ¬ v 586 ∨ ¬ v 379
  c3856 : ¬ v 586 ∨ ¬ v 56 ∨ v 43
  c3857 : v 22 ∨ v 582 ∨ v 583 ∨ v 584 ∨ v 585 ∨ v 586
  c3858 : ¬ v 587 ∨ v 113
  c3868 : ¬ v 588 ∨ ¬ v 118
  c3876 : ¬ v 589 ∨ v 127
  c3879 : ¬ v 589 ∨ ¬ v 90 ∨ v 4
  c3880 : ¬ v 589 ∨ ¬ v 91 ∨ v 16
  c3882 : ¬ v 589 ∨ ¬ v 93 ∨ v 30
  c3884 : ¬ v 589 ∨ ¬ v 95 ∨ v 44
  c3885 : ¬ v 590 ∨ v 134
  c3889 : ¬ v 590 ∨ ¬ v 98 ∨ v 16
  c3891 : ¬ v 590 ∨ ¬ v 100 ∨ v 30
  c3893 : ¬ v 590 ∨ ¬ v 102 ∨ v 44
  c3894 : ¬ v 591 ∨ v 397
  c3895 : ¬ v 591 ∨ ¬ v 385
  c3902 : ¬ v 591 ∨ ¬ v 56 ∨ v 44
  c3903 : v 23 ∨ v 587 ∨ v 588 ∨ v 589 ∨ v 590 ∨ v 591
  c3904 : ¬ v 592 ∨ v 113
  c3913 : ¬ v 593 ∨ v 120
  c3914 : ¬ v 593 ∨ ¬ v 119
  c3922 : ¬ v 594 ∨ v 127
  c3923 : ¬ v 594 ∨ ¬ v 126
  c3924 : ¬ v 594 ∨ ¬ v 64 ∨ v 5
  c3926 : ¬ v 594 ∨ ¬ v 91 ∨ v 17
  c3927 : ¬ v 594 ∨ ¬ v 92 ∨ v 24
  c3928 : ¬ v 594 ∨ ¬ v 93 ∨ v 31
  c3929 : ¬ v 594 ∨ ¬ v 94 ∨ v 38
  c3930 : ¬ v 594 ∨ ¬ v 95 ∨ v 45
  c3931 : ¬ v 595 ∨ v 134
  c3932 : ¬ v 595 ∨ ¬ v 133
  c3935 : ¬ v 595 ∨ ¬ v 98 ∨ v 17
  c3936 : ¬ v 595 ∨ ¬ v 99 ∨ v 24
  c3937 : ¬ v 595 ∨ ¬ v 100 ∨ v 31
  c3938 : ¬ v 595 ∨ ¬ v 101 ∨ v 38
  c3939 : ¬ v 595 ∨ ¬ v 102 ∨ v 45
  c3940 : ¬ v 596 ∨ v 397
  c3941 : ¬ v 596 ∨ ¬ v 391
  c3948 : ¬ v 596 ∨ ¬ v 56 ∨ v 45
  c3949 : v 24 ∨ v 592 ∨ v 593 ∨ v 594 ∨ v 595 ∨ v 596
  c3950 : ¬ v 597 ∨ v 113
  c3959 : ¬ v 598 ∨ v 120
  c3960 : ¬ v 598 ∨ ¬ v 121
  c3968 : ¬ v 599 ∨ v 127
  c3969 : ¬ v 599 ∨ ¬ v 128
  c3972 : ¬ v 599 ∨ ¬ v 91 ∨ v 19
  c3974 : ¬ v 599 ∨ ¬ v 93 ∨ v 33
  c3977 : ¬ v 600 ∨ v 134
  c3978 : ¬ v 600 ∨ ¬ v 135
  c3982 : ¬ v 600 ∨ ¬ v 99 ∨ v 26
  c3983 : ¬ v 600 ∨ ¬ v 100 ∨ v 33
  c3986 : ¬ v 601 ∨ v 397
  c3987 : ¬ v 601 ∨ ¬ v 403
  c3994 : ¬ v 601 ∨ ¬ v 56 ∨ v 47
  c3995 : v 26 ∨ v 597 ∨ v 598 ∨ v 599 ∨ v 600 ∨ v 601
  c3996 : ¬ v 602 ∨ v 113
  c4005 : ¬ v 603 ∨ v 120
  c4006 : ¬ v 603 ∨ ¬ v 122
  c4014 : ¬ v 604 ∨ v 127
  c4015 : ¬ v 604 ∨ ¬ v 129
  c4016 : ¬ v 604 ∨ ¬ v 64 ∨ v 11
  c4017 : ¬ v 604 ∨ ¬ v 90 ∨ v 12
  c4018 : ¬ v 604 ∨ ¬ v 91 ∨ v 20
  c4019 : ¬ v 604 ∨ ¬ v 92 ∨ v 27
  c4021 : ¬ v 604 ∨ ¬ v 94 ∨ v 41
  c4022 : ¬ v 604 ∨ ¬ v 95 ∨ v 48
  c4023 : ¬ v 605 ∨ v 134

structure Input18 (v : Nat → Prop) : Prop where
  c4024 : ¬ v 605 ∨ ¬ v 136
  c4027 : ¬ v 605 ∨ ¬ v 98 ∨ v 20
  c4028 : ¬ v 605 ∨ ¬ v 99 ∨ v 27
  c4030 : ¬ v 605 ∨ ¬ v 101 ∨ v 41
  c4032 : ¬ v 606 ∨ v 397
  c4033 : ¬ v 606 ∨ ¬ v 409
  c4040 : ¬ v 606 ∨ ¬ v 56 ∨ v 48
  c4041 : v 27 ∨ v 602 ∨ v 603 ∨ v 604 ∨ v 605 ∨ v 606
  c4042 : ¬ v 607 ∨ v 113
  c4051 : ¬ v 608 ∨ v 120
  c4052 : ¬ v 608 ∨ ¬ v 123
  c4060 : ¬ v 609 ∨ v 127
  c4061 : ¬ v 609 ∨ ¬ v 130
  c4064 : ¬ v 609 ∨ ¬ v 91 ∨ v 21
  c4068 : ¬ v 609 ∨ ¬ v 95 ∨ v 49
  c4069 : ¬ v 610 ∨ v 134
  c4070 : ¬ v 610 ∨ ¬ v 137
  c4078 : ¬ v 611 ∨ v 397
  c4079 : ¬ v 611 ∨ ¬ v 415
  c4086 : ¬ v 611 ∨ ¬ v 56 ∨ v 49
  c4087 : v 28 ∨ v 607 ∨ v 608 ∨ v 609 ∨ v 610 ∨ v 611
  c4088 : ¬ v 114
  c4089 : v 612 ∨ v 613 ∨ v 614 ∨ v 615 ∨ v 616
  c4090 : v 617 ∨ v 618 ∨ v 619 ∨ v 620
  c4091 : ¬ v 617 ∨ v 114
  c4093 : ¬ v 618 ∨ v 121
  c4095 : ¬ v 619 ∨ v 128
  c4096 : ¬ v 619 ∨ v 463
  c4097 : ¬ v 620 ∨ v 135
  c4098 : ¬ v 620 ∨ v 464
  c4099 : ¬ v 612 ∨ v 114
  c4107 : ¬ v 613 ∨ v 121
  c4109 : ¬ v 613 ∨ ¬ v 82 ∨ v 29
  c4110 : ¬ v 613 ∨ ¬ v 118 ∨ v 30
  c4111 : ¬ v 613 ∨ ¬ v 119 ∨ v 31
  c4112 : ¬ v 613 ∨ ¬ v 120 ∨ v 32
  c4114 : ¬ v 613 ∨ ¬ v 123 ∨ v 35
  c4115 : ¬ v 614 ∨ v 128
  c4116 : ¬ v 614 ∨ ¬ v 93
  c4117 : ¬ v 614 ∨ ¬ v 89 ∨ v 29
  c4118 : ¬ v 614 ∨ ¬ v 125 ∨ v 30
  c4119 : ¬ v 614 ∨ ¬ v 126 ∨ v 31
  c4120 : ¬ v 614 ∨ ¬ v 127 ∨ v 32
  c4121 : ¬ v 614 ∨ ¬ v 129 ∨ v 34
  c4122 : ¬ v 614 ∨ ¬ v 130 ∨ v 35
  c4123 : ¬ v 615 ∨ v 135
  c4124 : ¬ v 615 ∨ ¬ v 100
  c4125 : ¬ v 615 ∨ ¬ v 96 ∨ v 29
  c4126 : ¬ v 615 ∨ ¬ v 132 ∨ v 30
  c4127 : ¬ v 615 ∨ ¬ v 133 ∨ v 31
  c4128 : ¬ v 615 ∨ ¬ v 134 ∨ v 32
  c4130 : ¬ v 615 ∨ ¬ v 137 ∨ v 35
  c4131 : ¬ v 616 ∨ v 403
  c4133 : ¬ v 616 ∨ ¬ v 379 ∨ v 29
  c4134 : ¬ v 616 ∨ ¬ v 385 ∨ v 30
  c4135 : ¬ v 616 ∨ ¬ v 391 ∨ v 31
  c4136 : ¬ v 616 ∨ ¬ v 397 ∨ v 32
  c4137 : ¬ v 616 ∨ ¬ v 409 ∨ v 34
  c4138 : ¬ v 616 ∨ ¬ v 415 ∨ v 35
  c4139 : ¬ v 621 ∨ v 114
  c4148 : ¬ v 622 ∨ v 121
  c4149 : ¬ v 622 ∨ ¬ v 82
  c4157 : ¬ v 623 ∨ v 128
  c4158 : ¬ v 623 ∨ ¬ v 89
  c4159 : ¬ v 623 ∨ ¬ v 64 ∨ v 1
  c4160 : ¬ v 623 ∨ ¬ v 90 ∨ v 3
  c4161 : ¬ v 623 ∨ ¬ v 91 ∨ v 15
  c4162 : ¬ v 623 ∨ ¬ v 92 ∨ v 22
  c4163 : ¬ v 623 ∨ ¬ v 93 ∨ v 29
  c4165 : ¬ v 623 ∨ ¬ v 95 ∨ v 43
  c4166 : ¬ v 624 ∨ v 135
  c4167 : ¬ v 624 ∨ ¬ v 96
  c4168 : ¬ v 624 ∨ ¬ v 65 ∨ v 1
  c4169 : ¬ v 624 ∨ ¬ v 97 ∨ v 3
  c4170 : ¬ v 624 ∨ ¬ v 98 ∨ v 15
  c4171 : ¬ v 624 ∨ ¬ v 99 ∨ v 22
  c4172 : ¬ v 624 ∨ ¬ v 100 ∨ v 29
  c4174 : ¬ v 624 ∨ ¬ v 102 ∨ v 43
  c4175 : ¬ v 625 ∨ v 403
  c4176 : ¬ v 625 ∨ ¬ v 379

structure Input19 (v : Nat → Prop) : Prop where
  c4183 : ¬ v 625 ∨ ¬ v 56 ∨ v 43
  c4184 : v 29 ∨ v 621 ∨ v 622 ∨ v 623 ∨ v 624 ∨ v 625
  c4185 : ¬ v 626 ∨ v 114
  c4194 : ¬ v 627 ∨ v 121
  c4195 : ¬ v 627 ∨ ¬ v 118
  c4203 : ¬ v 628 ∨ v 128
  c4204 : ¬ v 628 ∨ ¬ v 125
  c4206 : ¬ v 628 ∨ ¬ v 90 ∨ v 4
  c4207 : ¬ v 628 ∨ ¬ v 91 ∨ v 16
  c4209 : ¬ v 628 ∨ ¬ v 93 ∨ v 30
  c4212 : ¬ v 629 ∨ v 135
  c4213 : ¬ v 629 ∨ ¬ v 132
  c4215 : ¬ v 629 ∨ ¬ v 97 ∨ v 4
  c4217 : ¬ v 629 ∨ ¬ v 99 ∨ v 23
  c4218 : ¬ v 629 ∨ ¬ v 100 ∨ v 30
  c4221 : ¬ v 630 ∨ v 403
  c4222 : ¬ v 630 ∨ ¬ v 385
  c4229 : ¬ v 630 ∨ ¬ v 56 ∨ v 44
  c4230 : v 30 ∨ v 626 ∨ v 627 ∨ v 628 ∨ v 629 ∨ v 630
  c4231 : ¬ v 631 ∨ v 114
  c4241 : ¬ v 632 ∨ ¬ v 119
  c4249 : ¬ v 633 ∨ v 128
  c4250 : ¬ v 633 ∨ ¬ v 126
  c4251 : ¬ v 633 ∨ ¬ v 64 ∨ v 5
  c4252 : ¬ v 633 ∨ ¬ v 90 ∨ v 6
  c4253 : ¬ v 633 ∨ ¬ v 91 ∨ v 17
  c4255 : ¬ v 633 ∨ ¬ v 93 ∨ v 31
  c4257 : ¬ v 633 ∨ ¬ v 95 ∨ v 45
  c4258 : ¬ v 634 ∨ v 135
  c4259 : ¬ v 634 ∨ ¬ v 133
  c4262 : ¬ v 634 ∨ ¬ v 98 ∨ v 17
  c4264 : ¬ v 634 ∨ ¬ v 100 ∨ v 31
  c4267 : ¬ v 635 ∨ v 403
  c4268 : ¬ v 635 ∨ ¬ v 391
  c4275 : ¬ v 635 ∨ ¬ v 56 ∨ v 45
  c4276 : v 31 ∨ v 631 ∨ v 632 ∨ v 633 ∨ v 634 ∨ v 635
  c4277 : ¬ v 636 ∨ v 114
  c4286 : ¬ v 637 ∨ v 121
  c4287 : ¬ v 637 ∨ ¬ v 120
  c4295 : ¬ v 638 ∨ v 128
  c4296 : ¬ v 638 ∨ ¬ v 127
  c4297 : ¬ v 638 ∨ ¬ v 64 ∨ v 7
  c4298 : ¬ v 638 ∨ ¬ v 90 ∨ v 8
  c4300 : ¬ v 638 ∨ ¬ v 92 ∨ v 25
  c4301 : ¬ v 638 ∨ ¬ v 93 ∨ v 32
  c4303 : ¬ v 638 ∨ ¬ v 95 ∨ v 46
  c4304 : ¬ v 639 ∨ v 135
  c4305 : ¬ v 639 ∨ ¬ v 134
  c4309 : ¬ v 639 ∨ ¬ v 99 ∨ v 25
  c4310 : ¬ v 639 ∨ ¬ v 100 ∨ v 32
  c4313 : ¬ v 640 ∨ v 403
  c4314 : ¬ v 640 ∨ ¬ v 397
  c4321 : ¬ v 640 ∨ ¬ v 56 ∨ v 46
  c4322 : v 32 ∨ v 636 ∨ v 637 ∨ v 638 ∨ v 639 ∨ v 640
  c4323 : ¬ v 641 ∨ v 114
  c4333 : ¬ v 642 ∨ ¬ v 122
  c4341 : ¬ v 643 ∨ v 128
  c4345 : ¬ v 643 ∨ ¬ v 91 ∨ v 20
  c4350 : ¬ v 644 ∨ v 135
  c4351 : ¬ v 644 ∨ ¬ v 136
  c4359 : ¬ v 645 ∨ v 403
  c4360 : ¬ v 645 ∨ ¬ v 409
  c4367 : ¬ v 645 ∨ ¬ v 56 ∨ v 48
  c4368 : v 34 ∨ v 641 ∨ v 642 ∨ v 643 ∨ v 644 ∨ v 645
  c4369 : ¬ v 646 ∨ v 114
  c4378 : ¬ v 647 ∨ v 121
  c4379 : ¬ v 647 ∨ ¬ v 123
  c4387 : ¬ v 648 ∨ v 128
  c4388 : ¬ v 648 ∨ ¬ v 130
  c4389 : ¬ v 648 ∨ ¬ v 64 ∨ v 13
  c4392 : ¬ v 648 ∨ ¬ v 92 ∨ v 28
  c4395 : ¬ v 648 ∨ ¬ v 95 ∨ v 49
  c4396 : ¬ v 649 ∨ v 135
  c4397 : ¬ v 649 ∨ ¬ v 137
  c4405 : ¬ v 650 ∨ v 403
  c4406 : ¬ v 650 ∨ ¬ v 415
  c4413 : ¬ v 650 ∨ ¬ v 56 ∨ v 49
  c4414 : v 35 ∨ v 646 ∨ v 647 ∨ v 648 ∨ v 649 ∨ v 650
  c4415 : ¬ v 115
  c4416 : v 651 ∨ v 652 ∨ v 653 ∨ v 654 ∨ v 655

structure Input20 (v : Nat → Prop) : Prop where
  c4417 : v 656 ∨ v 657 ∨ v 658 ∨ v 659
  c4418 : ¬ v 656 ∨ v 115
  c4420 : ¬ v 657 ∨ v 122
  c4422 : ¬ v 658 ∨ v 129
  c4423 : ¬ v 658 ∨ v 463
  c4424 : ¬ v 659 ∨ v 136
  c4425 : ¬ v 659 ∨ v 464
  c4426 : ¬ v 651 ∨ v 115
  c4434 : ¬ v 652 ∨ v 122
  c4436 : ¬ v 652 ∨ ¬ v 82 ∨ v 36
  c4437 : ¬ v 652 ∨ ¬ v 118 ∨ v 37
  c4438 : ¬ v 652 ∨ ¬ v 119 ∨ v 38
  c4439 : ¬ v 652 ∨ ¬ v 120 ∨ v 39
  c4441 : ¬ v 652 ∨ ¬ v 123 ∨ v 42
  c4442 : ¬ v 653 ∨ v 129
  c4444 : ¬ v 653 ∨ ¬ v 89 ∨ v 36
  c4446 : ¬ v 653 ∨ ¬ v 126 ∨ v 38
  c4449 : ¬ v 653 ∨ ¬ v 130 ∨ v 42
  c4450 : ¬ v 654 ∨ v 136
  c4451 : ¬ v 654 ∨ ¬ v 101
  c4452 : ¬ v 654 ∨ ¬ v 96 ∨ v 36
  c4455 : ¬ v 654 ∨ ¬ v 134 ∨ v 39
  c4457 : ¬ v 654 ∨ ¬ v 137 ∨ v 42
  c4458 : ¬ v 655 ∨ v 409
  c4460 : ¬ v 655 ∨ ¬ v 379 ∨ v 36
  c4461 : ¬ v 655 ∨ ¬ v 385 ∨ v 37
  c4462 : ¬ v 655 ∨ ¬ v 391 ∨ v 38
  c4463 : ¬ v 655 ∨ ¬ v 397 ∨ v 39
  c4465 : ¬ v 655 ∨ ¬ v 415 ∨ v 42
  c4466 : ¬ v 660 ∨ v 115
  c4475 : ¬ v 661 ∨ v 122
  c4476 : ¬ v 661 ∨ ¬ v 82
  c4484 : ¬ v 662 ∨ v 129
  c4485 : ¬ v 662 ∨ ¬ v 89
  c4486 : ¬ v 662 ∨ ¬ v 64 ∨ v 1
  c4488 : ¬ v 662 ∨ ¬ v 91 ∨ v 15
  c4490 : ¬ v 662 ∨ ¬ v 93 ∨ v 29
  c4492 : ¬ v 662 ∨ ¬ v 95 ∨ v 43
  c4493 : ¬ v 663 ∨ v 136
  c4494 : ¬ v 663 ∨ ¬ v 96
  c4495 : ¬ v 663 ∨ ¬ v 65 ∨ v 1
  c4498 : ¬ v 663 ∨ ¬ v 99 ∨ v 22
  c4499 : ¬ v 663 ∨ ¬ v 100 ∨ v 29
  c4501 : ¬ v 663 ∨ ¬ v 102 ∨ v 43
  c4502 : ¬ v 664 ∨ v 409
  c4503 : ¬ v 664 ∨ ¬ v 379
  c4510 : ¬ v 664 ∨ ¬ v 56 ∨ v 43
  c4511 : v 36 ∨ v 660 ∨ v 661 ∨ v 662 ∨ v 663 ∨ v 664
  c4512 : ¬ v 665 ∨ v 115
  c4522 : ¬ v 666 ∨ ¬ v 118
  c4530 : ¬ v 667 ∨ v 129
  c4535 : ¬ v 667 ∨ ¬ v 92 ∨ v 23
  c4539 : ¬ v 668 ∨ v 136
  c4548 : ¬ v 669 ∨ v 409
  c4549 : ¬ v 669 ∨ ¬ v 385
  c4557 : v 37 ∨ v 665 ∨ v 666 ∨ v 667 ∨ v 668 ∨ v 669
  c4558 : ¬ v 670 ∨ v 115
  c4567 : ¬ v 671 ∨ v 122
  c4568 : ¬ v 671 ∨ ¬ v 119
  c4576 : ¬ v 672 ∨ v 129
  c4577 : ¬ v 672 ∨ ¬ v 126
  c4579 : ¬ v 672 ∨ ¬ v 90 ∨ v 6
  c4580 : ¬ v 672 ∨ ¬ v 91 ∨ v 17
  c4582 : ¬ v 672 ∨ ¬ v 93 ∨ v 31
  c4584 : ¬ v 672 ∨ ¬ v 95 ∨ v 45
  c4585 : ¬ v 673 ∨ v 136
  c4586 : ¬ v 673 ∨ ¬ v 133
  c4589 : ¬ v 673 ∨ ¬ v 98 ∨ v 17
  c4591 : ¬ v 673 ∨ ¬ v 100 ∨ v 31
  c4594 : ¬ v 674 ∨ v 409
  c4595 : ¬ v 674 ∨ ¬ v 391
  c4602 : ¬ v 674 ∨ ¬ v 56 ∨ v 45
  c4603 : v 38 ∨ v 670 ∨ v 671 ∨ v 672 ∨ v 673 ∨ v 674
  c4604 : ¬ v 675 ∨ v 115
  c4613 : ¬ v 676 ∨ v 122
  c4614 : ¬ v 676 ∨ ¬ v 120
  c4622 : ¬ v 677 ∨ v 129
  c4623 : ¬ v 677 ∨ ¬ v 127
  c4625 : ¬ v 677 ∨ ¬ v 90 ∨ v 8
  c4626 : ¬ v 677 ∨ ¬ v 91 ∨ v 18

structure Input21 (v : Nat → Prop) : Prop where
  c4627 : ¬ v 677 ∨ ¬ v 92 ∨ v 25
  c4630 : ¬ v 677 ∨ ¬ v 95 ∨ v 46
  c4631 : ¬ v 678 ∨ v 136
  c4632 : ¬ v 678 ∨ ¬ v 134
  c4636 : ¬ v 678 ∨ ¬ v 99 ∨ v 25
  c4638 : ¬ v 678 ∨ ¬ v 101 ∨ v 39
  c4639 : ¬ v 678 ∨ ¬ v 102 ∨ v 46
  c4640 : ¬ v 679 ∨ v 409
  c4641 : ¬ v 679 ∨ ¬ v 397
  c4648 : ¬ v 679 ∨ ¬ v 56 ∨ v 46
  c4649 : v 39 ∨ v 675 ∨ v 676 ∨ v 677 ∨ v 678 ∨ v 679
  c4650 : ¬ v 680 ∨ v 115
  c4660 : ¬ v 681 ∨ ¬ v 121
  c4668 : ¬ v 682 ∨ v 129
  c4669 : ¬ v 682 ∨ ¬ v 128
  c4672 : ¬ v 682 ∨ ¬ v 91 ∨ v 19
  c4674 : ¬ v 682 ∨ ¬ v 93 ∨ v 33
  c4676 : ¬ v 682 ∨ ¬ v 95 ∨ v 47
  c4677 : ¬ v 683 ∨ v 136
  c4683 : ¬ v 683 ∨ ¬ v 100 ∨ v 33
  c4686 : ¬ v 684 ∨ v 409
  c4687 : ¬ v 684 ∨ ¬ v 403
  c4694 : ¬ v 684 ∨ ¬ v 56 ∨ v 47
  c4695 : v 40 ∨ v 680 ∨ v 681 ∨ v 682 ∨ v 683 ∨ v 684
  c4696 : ¬ v 685 ∨ v 115
  c4705 : ¬ v 686 ∨ v 122
  c4706 : ¬ v 686 ∨ ¬ v 123
  c4714 : ¬ v 687 ∨ v 129
  c4715 : ¬ v 687 ∨ ¬ v 130
  c4722 : ¬ v 687 ∨ ¬ v 95 ∨ v 49
  c4723 : ¬ v 688 ∨ v 136
  c4724 : ¬ v 688 ∨ ¬ v 137
  c4732 : ¬ v 689 ∨ v 409
  c4733 : ¬ v 689 ∨ ¬ v 415
  c4741 : v 42 ∨ v 685 ∨ v 686 ∨ v 687 ∨ v 688 ∨ v 689
  c4742 : ¬ v 116
  c4744 : v 695 ∨ v 696 ∨ v 697 ∨ v 698
  c4745 : ¬ v 695 ∨ v 116
  c4747 : ¬ v 696 ∨ v 123
  c4749 : ¬ v 697 ∨ v 130
  c4750 : ¬ v 697 ∨ v 463
  c4751 : ¬ v 698 ∨ v 137
  c4752 : ¬ v 698 ∨ v 464
  c4761 : ¬ v 734 ∨ ¬ v 106 ∨ v 22
  c4762 : ¬ v 734 ∨ ¬ v 107 ∨ v 29
  c4763 : ¬ v 734 ∨ ¬ v 108 ∨ v 36
  c4765 : ¬ v 735 ∨ v 116
  c4774 : ¬ v 736 ∨ v 123
  c4775 : ¬ v 736 ∨ ¬ v 82
  c4783 : ¬ v 737 ∨ v 130
  c4784 : ¬ v 737 ∨ ¬ v 89
  c4785 : ¬ v 737 ∨ ¬ v 64 ∨ v 1
  c4786 : ¬ v 737 ∨ ¬ v 90 ∨ v 3
  c4788 : ¬ v 737 ∨ ¬ v 92 ∨ v 22
  c4789 : ¬ v 737 ∨ ¬ v 93 ∨ v 29
  c4791 : ¬ v 737 ∨ ¬ v 95 ∨ v 43
  c4792 : ¬ v 738 ∨ v 137
  c4793 : ¬ v 738 ∨ ¬ v 96
  c4794 : ¬ v 738 ∨ ¬ v 65 ∨ v 1
  c4795 : ¬ v 738 ∨ ¬ v 97 ∨ v 3
  c4796 : ¬ v 738 ∨ ¬ v 98 ∨ v 15
  c4797 : ¬ v 738 ∨ ¬ v 99 ∨ v 22
  c4798 : ¬ v 738 ∨ ¬ v 100 ∨ v 29
  c4800 : ¬ v 738 ∨ ¬ v 102 ∨ v 43
  c4801 : ¬ v 739 ∨ v 415
  c4802 : ¬ v 739 ∨ ¬ v 379
  c4809 : ¬ v 739 ∨ ¬ v 56 ∨ v 43
  c4810 : v 734 ∨ v 735 ∨ v 736 ∨ v 737 ∨ v 738 ∨ v 739
  c4815 : ¬ v 740 ∨ ¬ v 107 ∨ v 30
  c4816 : ¬ v 740 ∨ ¬ v 108 ∨ v 37
  c4818 : ¬ v 741 ∨ v 116
  c4827 : ¬ v 742 ∨ v 123
  c4828 : ¬ v 742 ∨ ¬ v 118
  c4836 : ¬ v 743 ∨ v 130
  c4839 : ¬ v 743 ∨ ¬ v 90 ∨ v 4
  c4844 : ¬ v 743 ∨ ¬ v 95 ∨ v 44
  c4845 : ¬ v 744 ∨ v 137
  c4846 : ¬ v 744 ∨ ¬ v 132
  c4848 : ¬ v 744 ∨ ¬ v 97 ∨ v 4
  c4851 : ¬ v 744 ∨ ¬ v 100 ∨ v 30

structure Input22 (v : Nat → Prop) : Prop where
  c4854 : ¬ v 745 ∨ v 415
  c4855 : ¬ v 745 ∨ ¬ v 385
  c4862 : ¬ v 745 ∨ ¬ v 56 ∨ v 44
  c4863 : v 740 ∨ v 741 ∨ v 742 ∨ v 743 ∨ v 744 ∨ v 745
  c4867 : ¬ v 746 ∨ ¬ v 106 ∨ v 24
  c4868 : ¬ v 746 ∨ ¬ v 107 ∨ v 31
  c4869 : ¬ v 746 ∨ ¬ v 108 ∨ v 38
  c4870 : ¬ v 746 ∨ ¬ v 109 ∨ v 45
  c4871 : ¬ v 747 ∨ v 116
  c4880 : ¬ v 748 ∨ v 123
  c4881 : ¬ v 748 ∨ ¬ v 119
  c4889 : ¬ v 749 ∨ v 130
  c4890 : ¬ v 749 ∨ ¬ v 126
  c4893 : ¬ v 749 ∨ ¬ v 91 ∨ v 17
  c4894 : ¬ v 749 ∨ ¬ v 92 ∨ v 24
  c4895 : ¬ v 749 ∨ ¬ v 93 ∨ v 31
  c4898 : ¬ v 750 ∨ v 137
  c4899 : ¬ v 750 ∨ ¬ v 133
  c4902 : ¬ v 750 ∨ ¬ v 98 ∨ v 17
  c4903 : ¬ v 750 ∨ ¬ v 99 ∨ v 24
  c4904 : ¬ v 750 ∨ ¬ v 100 ∨ v 31
  c4907 : ¬ v 751 ∨ v 415
  c4908 : ¬ v 751 ∨ ¬ v 391
  c4915 : ¬ v 751 ∨ ¬ v 56 ∨ v 45
  c4916 : v 746 ∨ v 747 ∨ v 748 ∨ v 749 ∨ v 750 ∨ v 751
  c4920 : ¬ v 752 ∨ ¬ v 106 ∨ v 25
  c4921 : ¬ v 752 ∨ ¬ v 107 ∨ v 32
  c4922 : ¬ v 752 ∨ ¬ v 108 ∨ v 39
  c4923 : ¬ v 752 ∨ ¬ v 109 ∨ v 46
  c4924 : ¬ v 753 ∨ v 116
  c4933 : ¬ v 754 ∨ v 123
  c4934 : ¬ v 754 ∨ ¬ v 120
  c4942 : ¬ v 755 ∨ v 130
  c4943 : ¬ v 755 ∨ ¬ v 127
  c4944 : ¬ v 755 ∨ ¬ v 64 ∨ v 7
  c4945 : ¬ v 755 ∨ ¬ v 90 ∨ v 8
  c4946 : ¬ v 755 ∨ ¬ v 91 ∨ v 18
  c4947 : ¬ v 755 ∨ ¬ v 92 ∨ v 25
  c4950 : ¬ v 755 ∨ ¬ v 95 ∨ v 46
  c4951 : ¬ v 756 ∨ v 137
  c4952 : ¬ v 756 ∨ ¬ v 134
  c4955 : ¬ v 756 ∨ ¬ v 98 ∨ v 18
  c4956 : ¬ v 756 ∨ ¬ v 99 ∨ v 25
  c4957 : ¬ v 756 ∨ ¬ v 100 ∨ v 32
  c4960 : ¬ v 757 ∨ v 415
  c4961 : ¬ v 757 ∨ ¬ v 397
  c4968 : ¬ v 757 ∨ ¬ v 56 ∨ v 46
  c4969 : v 752 ∨ v 753 ∨ v 754 ∨ v 755 ∨ v 756 ∨ v 757
  c4974 : ¬ v 758 ∨ ¬ v 107 ∨ v 33
  c4975 : ¬ v 758 ∨ ¬ v 108 ∨ v 40
  c4976 : ¬ v 758 ∨ ¬ v 109 ∨ v 47
  c4977 : ¬ v 759 ∨ v 116
  c4986 : ¬ v 760 ∨ v 123
  c4987 : ¬ v 760 ∨ ¬ v 121
  c4995 : ¬ v 761 ∨ v 130
  c4996 : ¬ v 761 ∨ ¬ v 128
  c4997 : ¬ v 761 ∨ ¬ v 64 ∨ v 9
  c4998 : ¬ v 761 ∨ ¬ v 90 ∨ v 10
  c5001 : ¬ v 761 ∨ ¬ v 93 ∨ v 33
  c5004 : ¬ v 762 ∨ v 137
  c5005 : ¬ v 762 ∨ ¬ v 135
  c5008 : ¬ v 762 ∨ ¬ v 98 ∨ v 19
  c5010 : ¬ v 762 ∨ ¬ v 100 ∨ v 33
  c5012 : ¬ v 762 ∨ ¬ v 102 ∨ v 47
  c5013 : ¬ v 763 ∨ v 415
  c5014 : ¬ v 763 ∨ ¬ v 403
  c5021 : ¬ v 763 ∨ ¬ v 56 ∨ v 47
  c5022 : v 758 ∨ v 759 ∨ v 760 ∨ v 761 ∨ v 762 ∨ v 763
  c5028 : ¬ v 764 ∨ ¬ v 108 ∨ v 41
  c5030 : ¬ v 765 ∨ v 116
  c5039 : ¬ v 766 ∨ v 123
  c5040 : ¬ v 766 ∨ ¬ v 122
  c5048 : ¬ v 767 ∨ v 130
  c5049 : ¬ v 767 ∨ ¬ v 129
  c5050 : ¬ v 767 ∨ ¬ v 64 ∨ v 11
  c5051 : ¬ v 767 ∨ ¬ v 90 ∨ v 12
  c5052 : ¬ v 767 ∨ ¬ v 91 ∨ v 20
  c5055 : ¬ v 767 ∨ ¬ v 94 ∨ v 41
  c5056 : ¬ v 767 ∨ ¬ v 95 ∨ v 48
  c5057 : ¬ v 768 ∨ v 137

structure Input23 (v : Nat → Prop) : Prop where
  c5058 : ¬ v 768 ∨ ¬ v 136
  c5059 : ¬ v 768 ∨ ¬ v 65 ∨ v 11
  c5061 : ¬ v 768 ∨ ¬ v 98 ∨ v 20
  c5062 : ¬ v 768 ∨ ¬ v 99 ∨ v 27
  c5063 : ¬ v 768 ∨ ¬ v 100 ∨ v 34
  c5064 : ¬ v 768 ∨ ¬ v 101 ∨ v 41
  c5065 : ¬ v 768 ∨ ¬ v 102 ∨ v 48
  c5066 : ¬ v 769 ∨ v 415
  c5067 : ¬ v 769 ∨ ¬ v 409
  c5074 : ¬ v 769 ∨ ¬ v 56 ∨ v 48
  c5075 : v 764 ∨ v 765 ∨ v 766 ∨ v 767 ∨ v 768 ∨ v 769
  c5090 : ¬ v 463 ∨ ¬ v 64
  c5091 : ¬ v 463 ∨ ¬ v 90
  c5092 : ¬ v 463 ∨ ¬ v 91
  c5093 : ¬ v 463 ∨ ¬ v 92
  c5094 : ¬ v 463 ∨ ¬ v 93
  c5095 : ¬ v 463 ∨ ¬ v 94
  c5096 : ¬ v 463 ∨ ¬ v 95
  c5097 : ¬ v 464 ∨ ¬ v 65
  c5098 : ¬ v 464 ∨ ¬ v 97
  c5099 : ¬ v 464 ∨ ¬ v 98
  c5100 : ¬ v 464 ∨ ¬ v 99
  c5101 : ¬ v 464 ∨ ¬ v 100
  c5102 : ¬ v 464 ∨ ¬ v 101
  c5103 : ¬ v 464 ∨ ¬ v 102
  c5106 : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 454 ∨ ¬ v 496
  c5108 : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 455 ∨ ¬ v 496
  c5111 : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 456 ∨ ¬ v 496
  c5113 : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 456 ∨ ¬ v 498
  c5125 : ¬ v 60 ∨ ¬ v 170
  c5131 : ¬ v 60 ∨ ¬ v 172 ∨ ¬ v 455 ∨ ¬ v 496
  c5136 : ¬ v 60 ∨ ¬ v 172 ∨ ¬ v 456 ∨ ¬ v 498
  c5137 : ¬ v 61 ∨ ¬ v 170
  c5139 : ¬ v 61 ∨ ¬ v 172
  c5142 : ¬ v 61 ∨ ¬ v 173 ∨ ¬ v 454 ∨ ¬ v 496
  c5150 : ¬ v 62 ∨ ¬ v 170
  c5152 : ¬ v 62 ∨ ¬ v 172
  c5153 : ¬ v 62 ∨ ¬ v 173
  c5166 : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 497 ∨ ¬ v 535
  c5168 : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 498 ∨ ¬ v 535
  c5171 : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 499 ∨ ¬ v 535
  c5185 : ¬ v 172 ∨ ¬ v 209
  c5191 : ¬ v 172 ∨ ¬ v 211 ∨ ¬ v 498 ∨ ¬ v 535
  c5194 : ¬ v 172 ∨ ¬ v 211 ∨ ¬ v 499 ∨ ¬ v 535
  c5196 : ¬ v 172 ∨ ¬ v 211 ∨ ¬ v 499 ∨ ¬ v 537
  c5197 : ¬ v 173 ∨ ¬ v 209
  c5199 : ¬ v 173 ∨ ¬ v 211
  c5202 : ¬ v 173 ∨ ¬ v 212 ∨ ¬ v 497 ∨ ¬ v 535
  c5207 : ¬ v 173 ∨ ¬ v 212 ∨ ¬ v 499 ∨ ¬ v 535
  c5210 : ¬ v 174 ∨ ¬ v 209
  c5212 : ¬ v 174 ∨ ¬ v 211
  c5213 : ¬ v 174 ∨ ¬ v 212
  c5245 : ¬ v 211 ∨ ¬ v 248
  c5251 : ¬ v 211 ∨ ¬ v 250 ∨ ¬ v 537 ∨ ¬ v 574
  c5254 : ¬ v 211 ∨ ¬ v 250 ∨ ¬ v 538 ∨ ¬ v 574
  c5256 : ¬ v 211 ∨ ¬ v 250 ∨ ¬ v 538 ∨ ¬ v 576
  c5257 : ¬ v 212 ∨ ¬ v 248
  c5259 : ¬ v 212 ∨ ¬ v 250
  c5262 : ¬ v 212 ∨ ¬ v 251 ∨ ¬ v 536 ∨ ¬ v 574
  c5267 : ¬ v 212 ∨ ¬ v 251 ∨ ¬ v 538 ∨ ¬ v 574
  c5268 : ¬ v 212 ∨ ¬ v 251 ∨ ¬ v 538 ∨ ¬ v 575
  c5270 : ¬ v 213 ∨ ¬ v 248
  c5272 : ¬ v 213 ∨ ¬ v 250
  c5273 : ¬ v 213 ∨ ¬ v 251
  c5305 : ¬ v 250 ∨ ¬ v 287
  c5314 : ¬ v 250 ∨ ¬ v 289 ∨ ¬ v 577 ∨ ¬ v 613
  c5317 : ¬ v 251 ∨ ¬ v 287
  c5319 : ¬ v 251 ∨ ¬ v 289
  c5328 : ¬ v 251 ∨ ¬ v 290 ∨ ¬ v 577 ∨ ¬ v 614
  c5330 : ¬ v 252 ∨ ¬ v 287
  c5332 : ¬ v 252 ∨ ¬ v 289
  c5333 : ¬ v 252 ∨ ¬ v 290
  c5336 : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 575 ∨ ¬ v 613
  c5338 : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 576 ∨ ¬ v 613
  c5341 : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 577 ∨ ¬ v 613
  c5342 : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 577 ∨ ¬ v 614
  c5365 : ¬ v 289 ∨ ¬ v 326
  c5377 : ¬ v 290 ∨ ¬ v 326
  c5379 : ¬ v 290 ∨ ¬ v 328
  c5382 : ¬ v 290 ∨ ¬ v 329 ∨ ¬ v 614 ∨ ¬ v 652

structure Input24 (v : Nat → Prop) : Prop where
  c5390 : ¬ v 291 ∨ ¬ v 326
  c5392 : ¬ v 291 ∨ ¬ v 328
  c5393 : ¬ v 291 ∨ ¬ v 329
  c5396 : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 614 ∨ ¬ v 652
  c5398 : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 615 ∨ ¬ v 652
  c5399 : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 615 ∨ ¬ v 653
  c5401 : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 616 ∨ ¬ v 652
  c5402 : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 616 ∨ ¬ v 653
  c5403 : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 616 ∨ ¬ v 654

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
theorem i1 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4 := h.g0.c1
theorem i2 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 := h.g0.c2
theorem i3 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8 := h.g0.c3
theorem i4 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10 := h.g0.c4
theorem i5 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12 := h.g0.c5
theorem i7 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6 := h.g0.c7
theorem i10 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12 := h.g0.c10
theorem i12 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8 := h.g0.c12
theorem i13 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10 := h.g0.c13
theorem i14 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12 := h.g0.c14
theorem i15 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14 := h.g0.c15
theorem i22 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c22
theorem i23 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 17 := h.g0.c23
theorem i24 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 18 := h.g0.c24
theorem i25 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 19 := h.g0.c25
theorem i28 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 16 ∨ ¬ v 17 := h.g0.c28
theorem i29 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18 := h.g0.c29
theorem i30 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 19 := h.g0.c30
theorem i31 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20 := h.g0.c31
theorem i32 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 21 := h.g0.c32
theorem i33 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 18 := h.g0.c33
theorem i37 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 19 := h.g0.c37
theorem i38 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 20 := h.g0.c38
theorem i39 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 21 := h.g0.c39
theorem i41 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 21 := h.g0.c41
theorem i43 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 23 := h.g0.c43
theorem i44 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 24 := h.g0.c44
theorem i45 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 22 ∨ ¬ v 25 := h.g0.c45
theorem i48 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 28 := h.g0.c48
theorem i49 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24 := h.g0.c49
theorem i51 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 26 := h.g0.c51
theorem i54 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 24 ∨ ¬ v 25 := h.g0.c54
theorem i55 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 26 := h.g0.c55
theorem i57 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 28 := h.g0.c57
theorem i61 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 27 := h.g0.c61
theorem i64 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c64
theorem i65 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 31 := h.g0.c65
theorem i66 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 32 := h.g0.c66
theorem i67 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 29 ∨ ¬ v 33 := h.g0.c67
theorem i68 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 34 := h.g0.c68
theorem i69 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 35 := h.g0.c69
theorem i70 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 31 := h.g0.c70
theorem i71 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 32 := h.g0.c71
theorem i72 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 33 := h.g0.c72
theorem i73 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34 := h.g0.c73
theorem i75 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32 := h.g0.c75
theorem i76 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 33 := h.g0.c76
theorem i77 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34 := h.g0.c77
theorem i78 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 35 := h.g0.c78
theorem i79 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 33 := h.g0.c79
theorem i80 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34 := h.g0.c80
theorem i81 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 35 := h.g0.c81
theorem i82 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 34 := h.g0.c82
theorem i84 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 34 ∨ ¬ v 35 := h.g0.c84
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 39 := h.g0.c87
theorem i91 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 38 := h.g0.c91
theorem i92 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 39 := h.g0.c92
theorem i93 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 40 := h.g0.c93
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 39 := h.g0.c96
theorem i97 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 40 := h.g0.c97
theorem i100 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 40 := h.g0.c100
theorem i106 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 44 := h.g0.c106
theorem i107 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45 := h.g0.c107
theorem i108 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 46 := h.g0.c108
theorem i110 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 48 := h.g0.c110
theorem i111 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 43 ∨ ¬ v 49 := h.g0.c111
theorem i112 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c112
theorem i113 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46 := h.g0.c113
theorem i117 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 45 ∨ ¬ v 46 := h.g0.c117
theorem i118 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c118
theorem i119 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c119
theorem i120 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 49 := h.g0.c120
theorem i122 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 48 := h.g0.c122
theorem i124 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c124
theorem i125 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 47 ∨ ¬ v 49 := h.g0.c125
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 49 := h.g0.c126
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c127
theorem i128 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 15 ∨ ¬ v 17 := h.g0.c128
theorem i129 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18 := h.g0.c129
theorem i130 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 19 := h.g0.c130
theorem i131 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20 := h.g1.c131
theorem i132 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21 := h.g1.c132
theorem i133 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 17 := h.g1.c133
theorem i134 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 18 := h.g1.c134
theorem i135 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 19 := h.g1.c135
theorem i137 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 21 := h.g1.c137
theorem i138 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 18 := h.g1.c138
theorem i139 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 19 := h.g1.c139
theorem i140 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 20 := h.g1.c140
theorem i142 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 19 := h.g1.c142
theorem i143 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20 := h.g1.c143
theorem i149 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24 := h.g1.c149
theorem i151 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 26 := h.g1.c151
theorem i152 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27 := h.g1.c152
theorem i154 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 24 := h.g1.c154
theorem i159 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 24 ∨ ¬ v 25 := h.g1.c159
theorem i160 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 26 := h.g1.c160
theorem i162 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28 := h.g1.c162
theorem i169 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 29 ∨ ¬ v 30 := h.g1.c169
theorem i170 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31 := h.g1.c170
theorem i171 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32 := h.g1.c171
theorem i172 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 33 := h.g1.c172
theorem i173 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34 := h.g1.c173
theorem i174 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 35 := h.g1.c174
theorem i178 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 30 ∨ ¬ v 34 := h.g1.c178
theorem i180 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32 := h.g1.c180
theorem i182 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 34 := h.g1.c182
theorem i183 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 35 := h.g1.c183
theorem i185 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34 := h.g1.c185
theorem i189 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c189
theorem i191 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38 := h.g1.c191
theorem i192 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 39 := h.g1.c192
theorem i193 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 40 := h.g1.c193
theorem i201 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 39 := h.g1.c201
theorem i205 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 40 := h.g1.c205
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45 := h.g1.c212
theorem i213 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46 := h.g1.c213
theorem i215 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 48 := h.g1.c215
theorem i222 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46 := h.g1.c222
theorem i223 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 47 := h.g1.c223
theorem i232 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 23 := h.g1.c232
theorem i233 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 24 := h.g1.c233
theorem i234 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 25 := h.g1.c234
theorem i235 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 26 := h.g1.c235
theorem i236 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 27 := h.g1.c236
theorem i237 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 28 := h.g1.c237
theorem i238 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 24 := h.g1.c238
theorem i239 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 25 := h.g1.c239
theorem i240 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 26 := h.g1.c240
theorem i241 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 27 := h.g1.c241
theorem i242 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 28 := h.g1.c242
theorem i243 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 25 := h.g1.c243
theorem i244 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 26 := h.g1.c244
theorem i245 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 27 := h.g1.c245
theorem i246 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 28 := h.g1.c246
theorem i247 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 26 := h.g1.c247
theorem i248 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 27 := h.g1.c248
theorem i249 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 28 := h.g1.c249
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 27 := h.g1.c250
theorem i251 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 28 := h.g1.c251
theorem i253 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30 := h.g1.c253
theorem i254 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 31 := h.g1.c254
theorem i255 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32 := h.g1.c255
theorem i257 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 29 ∨ ¬ v 34 := h.g1.c257
theorem i258 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 35 := h.g1.c258
theorem i260 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32 := h.g1.c260
theorem i262 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 30 ∨ ¬ v 34 := h.g1.c262
theorem i264 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 32 := h.g1.c264
theorem i266 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 34 := h.g1.c266
theorem i267 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 35 := h.g1.c267
theorem i268 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 32 ∨ ¬ v 33 := h.g1.c268
theorem i269 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34 := h.g1.c269
theorem i270 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35 := h.g1.c270
theorem i273 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c273
theorem i274 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 37 := h.g1.c274
theorem i275 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 36 ∨ ¬ v 38 := h.g1.c275
theorem i276 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 39 := h.g1.c276
theorem i277 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 40 := h.g1.c277
theorem i278 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 36 ∨ ¬ v 41 := h.g1.c278
theorem i279 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 42 := h.g1.c279
theorem i281 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 39 := h.g2.c281
theorem i282 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 37 ∨ ¬ v 40 := h.g2.c282
theorem i285 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c285
theorem i289 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 39 ∨ ¬ v 40 := h.g2.c289
theorem i290 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 39 ∨ ¬ v 41 := h.g2.c290
theorem i293 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c293
theorem i295 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44 := h.g2.c295
theorem i297 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 46 := h.g2.c297
theorem i299 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 48 := h.g2.c299
theorem i300 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 49 := h.g2.c300
theorem i301 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45 := h.g2.c301
theorem i302 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 46 := h.g2.c302
theorem i306 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 45 ∨ ¬ v 46 := h.g2.c306
theorem i310 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 47 := h.g2.c310
theorem i311 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 48 := h.g2.c311
theorem i316 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c316
theorem i317 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 31 := h.g2.c317
theorem i318 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 32 := h.g2.c318
theorem i319 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 33 := h.g2.c319
theorem i320 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 34 := h.g2.c320
theorem i321 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 35 := h.g2.c321
theorem i322 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 31 := h.g2.c322
theorem i323 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 32 := h.g2.c323
theorem i325 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 34 := h.g2.c325
theorem i326 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 35 := h.g2.c326
theorem i327 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c327
theorem i328 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 33 := h.g2.c328
theorem i329 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 34 := h.g2.c329
theorem i330 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 35 := h.g2.c330
theorem i331 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 33 := h.g2.c331
theorem i332 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 34 := h.g2.c332
theorem i333 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 35 := h.g2.c333
theorem i334 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c334
theorem i335 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 35 := h.g2.c335
theorem i336 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c336
theorem i338 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 38 := h.g2.c338
theorem i340 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 36 ∨ ¬ v 40 := h.g2.c340
theorem i342 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 42 := h.g2.c342
theorem i348 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c348
theorem i349 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 40 := h.g2.c349
theorem i350 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 41 := h.g2.c350
theorem i351 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 42 := h.g2.c351
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 40 := h.g2.c352
theorem i355 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 41 := h.g2.c355
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c356
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 45 := h.g2.c359
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 48 := h.g2.c362
theorem i363 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 43 ∨ ¬ v 49 := h.g2.c363
theorem i364 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 45 := h.g2.c364
theorem i366 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 47 := h.g2.c366
theorem i369 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 45 ∨ ¬ v 46 := h.g2.c369
theorem i370 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 47 := h.g2.c370
theorem i371 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 45 ∨ ¬ v 48 := h.g2.c371
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 49 := h.g2.c372
theorem i373 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 47 := h.g2.c373
theorem i376 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 47 ∨ ¬ v 48 := h.g2.c376
theorem i378 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 48 ∨ ¬ v 49 := h.g2.c378
theorem i379 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 37 := h.g2.c379
theorem i380 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 38 := h.g2.c380
theorem i381 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 39 := h.g2.c381
theorem i382 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 40 := h.g2.c382
theorem i383 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41 := h.g2.c383
theorem i384 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 42 := h.g2.c384
theorem i386 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 39 := h.g2.c386
theorem i387 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 40 := h.g2.c387
theorem i388 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 41 := h.g2.c388
theorem i390 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c390
theorem i391 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 40 := h.g2.c391
theorem i392 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 41 := h.g2.c392
theorem i393 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 42 := h.g2.c393
theorem i394 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 40 := h.g2.c394
theorem i395 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 41 := h.g2.c395
theorem i396 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 42 := h.g2.c396
theorem i397 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 41 := h.g2.c397
theorem i398 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c398
theorem i399 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 42 := h.g2.c399
theorem i400 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 44 := h.g2.c400
theorem i401 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 45 := h.g2.c401
theorem i402 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 46 := h.g2.c402
theorem i404 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 48 := h.g2.c404
theorem i405 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 49 := h.g3.c405
theorem i406 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 45 := h.g3.c406
theorem i407 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 46 := h.g3.c407
theorem i409 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 48 := h.g3.c409
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 46 := h.g3.c411
theorem i413 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 48 := h.g3.c413
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 45 ∨ ¬ v 49 := h.g3.c414
theorem i415 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 47 := h.g3.c415
theorem i416 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 48 := h.g3.c416
theorem i417 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 46 ∨ ¬ v 49 := h.g3.c417
theorem i418 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 48 := h.g3.c418
theorem i420 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 48 ∨ ¬ v 49 := h.g3.c420
theorem i421 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 44 := h.g3.c421
theorem i422 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 45 := h.g3.c422
theorem i423 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 46 := h.g3.c423
theorem i424 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 47 := h.g3.c424
theorem i425 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 48 := h.g3.c425
theorem i426 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 49 := h.g3.c426
theorem i432 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46 := h.g3.c432
theorem i433 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 47 := h.g3.c433
theorem i436 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 47 := h.g3.c436
theorem i438 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 49 := h.g3.c438
theorem i439 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 48 := h.g3.c439
theorem i441 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 49 := h.g3.c441
theorem i448 (v : Nat → Prop) (h : Inputs v) : v 56 := h.g3.c448
theorem i449 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 := h.g3.c449
theorem i450 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 61 ∨ v 62 := h.g3.c450
theorem i451 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 69 ∨ v 70 := h.g3.c451
theorem i452 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ v 63 := h.g3.c452
theorem i454 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ v 57 := h.g3.c454
theorem i456 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 64 := h.g3.c456
theorem i457 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 73 := h.g3.c457
theorem i458 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 65 := h.g3.c458
theorem i459 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 74 := h.g3.c459
theorem i460 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ v 63 := h.g3.c460
theorem i462 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 76 ∨ v 3 := h.g3.c462
theorem i463 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 77 ∨ v 15 := h.g3.c463
theorem i464 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 78 ∨ v 22 := h.g3.c464
theorem i465 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 79 ∨ v 29 := h.g3.c465
theorem i466 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 80 ∨ v 36 := h.g3.c466
theorem i467 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 81 ∨ v 43 := h.g3.c467
theorem i468 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ v 57 := h.g3.c468
theorem i476 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 64 := h.g3.c476
theorem i477 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 89 := h.g3.c477
theorem i478 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 90 ∨ v 3 := h.g3.c478
theorem i479 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 91 ∨ v 15 := h.g3.c479
theorem i480 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 92 ∨ v 22 := h.g3.c480
theorem i481 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 93 ∨ v 29 := h.g3.c481
theorem i482 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 94 ∨ v 36 := h.g3.c482
theorem i483 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 95 ∨ v 43 := h.g3.c483
theorem i484 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 65 := h.g3.c484
theorem i485 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 96 := h.g3.c485
theorem i486 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 97 ∨ v 3 := h.g3.c486
theorem i487 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 98 ∨ v 15 := h.g3.c487
theorem i488 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 99 ∨ v 22 := h.g3.c488
theorem i489 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 100 ∨ v 29 := h.g3.c489
theorem i490 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 101 ∨ v 36 := h.g3.c490
theorem i491 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 102 ∨ v 43 := h.g3.c491
theorem i492 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 66 := h.g3.c492
theorem i496 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 106 ∨ v 22 := h.g3.c496
theorem i497 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 107 ∨ v 29 := h.g3.c497
theorem i498 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 108 ∨ v 36 := h.g3.c498
theorem i547 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 77 := h.g3.c547
theorem i555 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 57 := h.g3.c555
theorem i571 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 129 ∨ v 20 := h.g3.c571
theorem i574 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 98 := h.g3.c574
theorem i582 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 66 := h.g3.c582
theorem i591 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149 := h.g3.c591
theorem i593 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 78 := h.g3.c593
theorem i601 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 57 := h.g3.c601
theorem i614 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 126 ∨ v 24 := h.g3.c614
theorem i615 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 127 ∨ v 25 := h.g3.c615
theorem i617 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 129 ∨ v 27 := h.g3.c617
theorem i619 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 65 := h.g3.c619
theorem i620 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 99 := h.g3.c620
theorem i624 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 134 ∨ v 25 := h.g3.c624
theorem i628 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 66 := h.g3.c628
theorem i629 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ ¬ v 106 := h.g3.c629
theorem i637 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154 := h.g3.c637
theorem i639 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 79 := h.g3.c639
theorem i647 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 57 := h.g4.c647
theorem i656 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 64 := h.g4.c656
theorem i658 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 89 ∨ v 29 := h.g4.c658
theorem i659 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 125 ∨ v 30 := h.g4.c659
theorem i660 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 126 ∨ v 31 := h.g4.c660
theorem i661 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 127 ∨ v 32 := h.g4.c661
theorem i662 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 128 ∨ v 33 := h.g4.c662
theorem i665 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 65 := h.g4.c665
theorem i667 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 96 ∨ v 29 := h.g4.c667
theorem i671 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 135 ∨ v 33 := h.g4.c671
theorem i675 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 107 := h.g4.c675
theorem i683 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158 ∨ v 159 := h.g4.c683
theorem i685 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 80 := h.g4.c685
theorem i693 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 57 := h.g4.c693
theorem i702 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 64 := h.g4.c702
theorem i706 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 126 ∨ v 38 := h.g4.c706
theorem i709 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 129 ∨ v 41 := h.g4.c709
theorem i711 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 65 := h.g4.c711
theorem i713 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 96 ∨ v 36 := h.g4.c713
theorem i718 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 136 ∨ v 41 := h.g4.c718
theorem i721 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 108 := h.g4.c721
theorem i729 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164 := h.g4.c729
theorem i731 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 81 := h.g4.c731
theorem i739 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 57 := h.g4.c739
theorem i748 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 64 := h.g4.c748
theorem i749 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 95 := h.g4.c749
theorem i763 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 135 ∨ v 47 := h.g4.c763
theorem i765 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 137 ∨ v 49 := h.g4.c765
theorem i766 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 66 := h.g4.c766
theorem i774 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 144 ∨ v 49 := h.g4.c774
theorem i775 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169 := h.g4.c775
theorem i776 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 := h.g4.c776
theorem i777 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174 := h.g4.c777
theorem i778 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ v 176 ∨ v 177 ∨ v 178 := h.g4.c778
theorem i779 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 76 := h.g4.c779
theorem i781 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 83 := h.g4.c781
theorem i783 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 90 := h.g4.c783
theorem i784 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 73 := h.g4.c784
theorem i785 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 97 := h.g4.c785
theorem i786 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 74 := h.g4.c786
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 76 := h.g4.c787
theorem i789 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 63 ∨ v 2 := h.g4.c789
theorem i790 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 77 ∨ v 16 := h.g4.c790
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 78 ∨ v 23 := h.g4.c791
theorem i792 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 79 ∨ v 30 := h.g4.c792
theorem i793 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 80 ∨ v 37 := h.g4.c793
theorem i794 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 81 ∨ v 44 := h.g4.c794
theorem i795 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 83 := h.g4.c795
theorem i803 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 90 := h.g4.c803
theorem i804 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 125 := h.g4.c804
theorem i805 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 64 ∨ v 2 := h.g4.c805
theorem i806 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 91 ∨ v 16 := h.g4.c806
theorem i807 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 92 ∨ v 23 := h.g4.c807
theorem i808 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 93 ∨ v 30 := h.g4.c808
theorem i809 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 94 ∨ v 37 := h.g4.c809
theorem i810 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 95 ∨ v 44 := h.g4.c810
theorem i811 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 97 := h.g4.c811
theorem i812 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 132 := h.g4.c812
theorem i813 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 65 ∨ v 2 := h.g4.c813
theorem i814 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 98 ∨ v 16 := h.g4.c814
theorem i815 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 99 ∨ v 23 := h.g4.c815
theorem i816 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 100 ∨ v 30 := h.g4.c816
theorem i817 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 101 ∨ v 37 := h.g4.c817
theorem i818 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 102 ∨ v 44 := h.g4.c818
theorem i819 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 104 := h.g4.c819
theorem i824 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 107 ∨ v 30 := h.g4.c824
theorem i920 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 78 := h.g4.c920
theorem i928 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 83 := h.g4.c928
theorem i942 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 127 ∨ v 25 := h.g4.c942
theorem i951 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 134 ∨ v 25 := h.g4.c951
theorem i956 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 106 := h.g4.c956
theorem i964 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 := h.g4.c964
theorem i965 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 76 := h.g4.c965
theorem i966 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 79 := h.g4.c966
theorem i974 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 83 := h.g4.c974
theorem i983 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 90 := h.g4.c983
theorem i987 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 126 ∨ v 31 := h.g4.c987
theorem i988 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 127 ∨ v 32 := h.g4.c988
theorem i989 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 128 ∨ v 33 := h.g4.c989
theorem i992 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 97 := h.g4.c992
theorem i994 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 96 ∨ v 29 := h.g5.c994
theorem i997 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 134 ∨ v 32 := h.g5.c997
theorem i998 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 135 ∨ v 33 := h.g5.c998
theorem i1000 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 137 ∨ v 35 := h.g5.c1000
theorem i1001 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 104 := h.g5.c1001
theorem i1002 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 107 := h.g5.c1002
theorem i1010 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 := h.g5.c1010
theorem i1012 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 80 := h.g5.c1012
theorem i1020 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 83 := h.g5.c1020
theorem i1029 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 90 := h.g5.c1029
theorem i1038 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 97 := h.g5.c1038
theorem i1048 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 108 := h.g5.c1048
theorem i1056 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 199 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 := h.g5.c1056
theorem i1058 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 81 := h.g5.c1058
theorem i1066 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 83 := h.g5.c1066
theorem i1075 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 90 := h.g5.c1075
theorem i1084 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 97 := h.g5.c1084
theorem i1093 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 104 := h.g5.c1093
theorem i1102 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 204 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 := h.g5.c1102
theorem i1103 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 := h.g5.c1103
theorem i1104 (v : Nat → Prop) (h : Inputs v) : v 209 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213 := h.g5.c1104
theorem i1105 (v : Nat → Prop) (h : Inputs v) : v 214 ∨ v 215 ∨ v 216 ∨ v 217 := h.g5.c1105
theorem i1106 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 77 := h.g5.c1106
theorem i1108 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 84 := h.g5.c1108
theorem i1110 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 91 := h.g5.c1110
theorem i1111 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 73 := h.g5.c1111
theorem i1112 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 98 := h.g5.c1112
theorem i1113 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 74 := h.g5.c1113
theorem i1114 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 77 := h.g5.c1114
theorem i1116 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 63 ∨ v 5 := h.g5.c1116
theorem i1117 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 76 ∨ v 6 := h.g5.c1117
theorem i1118 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 78 ∨ v 24 := h.g5.c1118
theorem i1119 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 79 ∨ v 31 := h.g5.c1119
theorem i1120 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 80 ∨ v 38 := h.g5.c1120
theorem i1121 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 81 ∨ v 45 := h.g5.c1121
theorem i1122 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 84 := h.g5.c1122
theorem i1130 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 91 := h.g5.c1130
theorem i1131 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 126 := h.g5.c1131
theorem i1132 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 64 ∨ v 5 := h.g5.c1132
theorem i1133 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 90 ∨ v 6 := h.g5.c1133
theorem i1134 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 92 ∨ v 24 := h.g5.c1134
theorem i1135 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 93 ∨ v 31 := h.g5.c1135
theorem i1136 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 94 ∨ v 38 := h.g5.c1136
theorem i1137 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 95 ∨ v 45 := h.g5.c1137
theorem i1138 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 98 := h.g5.c1138
theorem i1139 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 133 := h.g5.c1139
theorem i1140 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 65 ∨ v 5 := h.g5.c1140
theorem i1141 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 97 ∨ v 6 := h.g5.c1141
theorem i1142 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 99 ∨ v 24 := h.g5.c1142
theorem i1143 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 100 ∨ v 31 := h.g5.c1143
theorem i1144 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 101 ∨ v 38 := h.g5.c1144
theorem i1145 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 102 ∨ v 45 := h.g5.c1145
theorem i1146 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 105 := h.g5.c1146
theorem i1150 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 106 ∨ v 24 := h.g5.c1150
theorem i1151 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 107 ∨ v 31 := h.g5.c1151
theorem i1152 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 108 ∨ v 38 := h.g5.c1152
theorem i1201 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 76 := h.g5.c1201
theorem i1209 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 84 := h.g5.c1209
theorem i1218 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 91 := h.g5.c1218
theorem i1219 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 90 := h.g5.c1219
theorem i1224 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 128 ∨ v 10 := h.g5.c1224
theorem i1227 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 98 := h.g5.c1227
theorem i1230 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 132 ∨ v 4 := h.g5.c1230
theorem i1236 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 105 := h.g5.c1236
theorem i1245 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 223 ∨ v 224 ∨ v 225 ∨ v 226 ∨ v 227 := h.g5.c1245
theorem i1247 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 78 := h.g5.c1247
theorem i1255 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 84 := h.g5.c1255
theorem i1264 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 91 := h.g5.c1264
theorem i1268 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 126 ∨ v 24 := h.g5.c1268
theorem i1269 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 127 ∨ v 25 := h.g5.c1269
theorem i1273 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 98 := h.g5.c1273
theorem i1275 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 96 ∨ v 22 := h.g5.c1275
theorem i1278 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 134 ∨ v 25 := h.g5.c1278
theorem i1283 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 106 := h.g5.c1283
theorem i1291 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 228 ∨ v 229 ∨ v 230 ∨ v 231 ∨ v 232 := h.g5.c1291
theorem i1292 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 77 := h.g5.c1292
theorem i1293 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 79 := h.g5.c1293
theorem i1301 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 84 := h.g5.c1301
theorem i1310 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 91 := h.g5.c1310
theorem i1311 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 93 := h.g5.c1311
theorem i1314 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 126 ∨ v 31 := h.g6.c1314
theorem i1316 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 128 ∨ v 33 := h.g6.c1316
theorem i1318 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 130 ∨ v 35 := h.g6.c1318
theorem i1319 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 98 := h.g6.c1319
theorem i1320 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 100 := h.g6.c1320
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 96 ∨ v 29 := h.g6.c1321
theorem i1322 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 132 ∨ v 30 := h.g6.c1322
theorem i1325 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 135 ∨ v 33 := h.g6.c1325
theorem i1327 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 137 ∨ v 35 := h.g6.c1327
theorem i1329 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 107 := h.g6.c1329
theorem i1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 144 ∨ v 35 := h.g6.c1336
theorem i1337 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 233 ∨ v 234 ∨ v 235 ∨ v 236 ∨ v 237 := h.g6.c1337
theorem i1339 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ ¬ v 80 := h.g6.c1339
theorem i1347 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 84 := h.g6.c1347
theorem i1356 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 91 := h.g6.c1356
theorem i1360 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 126 ∨ v 38 := h.g6.c1360
theorem i1361 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 127 ∨ v 39 := h.g6.c1361
theorem i1362 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 128 ∨ v 40 := h.g6.c1362
theorem i1363 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 129 ∨ v 41 := h.g6.c1363
theorem i1364 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 130 ∨ v 42 := h.g6.c1364
theorem i1365 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 98 := h.g6.c1365
theorem i1372 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 136 ∨ v 41 := h.g6.c1372
theorem i1375 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 108 := h.g6.c1375
theorem i1383 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 238 ∨ v 239 ∨ v 240 ∨ v 241 ∨ v 242 := h.g6.c1383
theorem i1385 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 81 := h.g6.c1385
theorem i1393 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 84 := h.g6.c1393
theorem i1402 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 91 := h.g6.c1402
theorem i1403 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 95 := h.g6.c1403
theorem i1407 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 127 ∨ v 46 := h.g6.c1407
theorem i1409 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 129 ∨ v 48 := h.g6.c1409
theorem i1411 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 98 := h.g6.c1411
theorem i1415 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ ¬ v 133 ∨ v 45 := h.g6.c1415
theorem i1419 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ ¬ v 137 ∨ v 49 := h.g6.c1419
theorem i1420 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 105 := h.g6.c1420
theorem i1421 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 109 := h.g6.c1421
theorem i1428 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 144 ∨ v 49 := h.g6.c1428
theorem i1429 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 243 ∨ v 244 ∨ v 245 ∨ v 246 ∨ v 247 := h.g6.c1429
theorem i1430 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 := h.g6.c1430
theorem i1431 (v : Nat → Prop) (h : Inputs v) : v 248 ∨ v 249 ∨ v 250 ∨ v 251 ∨ v 252 := h.g6.c1431
theorem i1432 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ v 254 ∨ v 255 ∨ v 256 := h.g6.c1432
theorem i1433 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 78 := h.g6.c1433
theorem i1435 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 85 := h.g6.c1435
theorem i1437 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 92 := h.g6.c1437
theorem i1438 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 73 := h.g6.c1438
theorem i1439 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 99 := h.g6.c1439
theorem i1440 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 74 := h.g6.c1440
theorem i1441 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 78 := h.g6.c1441
theorem i1449 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 85 := h.g6.c1449
theorem i1457 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 92 := h.g6.c1457
theorem i1458 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 127 := h.g6.c1458
theorem i1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 64 ∨ v 7 := h.g6.c1459
theorem i1460 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 90 ∨ v 8 := h.g6.c1460
theorem i1461 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 91 ∨ v 18 := h.g6.c1461
theorem i1462 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 93 ∨ v 32 := h.g6.c1462
theorem i1463 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 94 ∨ v 39 := h.g6.c1463
theorem i1464 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 95 ∨ v 46 := h.g6.c1464
theorem i1465 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 99 := h.g6.c1465
theorem i1466 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 134 := h.g6.c1466
theorem i1467 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 65 ∨ v 7 := h.g6.c1467
theorem i1468 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 97 ∨ v 8 := h.g6.c1468
theorem i1469 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 98 ∨ v 18 := h.g6.c1469
theorem i1470 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 100 ∨ v 32 := h.g6.c1470
theorem i1471 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 101 ∨ v 39 := h.g6.c1471
theorem i1472 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 102 ∨ v 46 := h.g6.c1472
theorem i1473 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 106 := h.g6.c1473
theorem i1475 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 66 ∨ v 7 := h.g6.c1475
theorem i1476 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 104 ∨ v 8 := h.g6.c1476
theorem i1477 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 105 ∨ v 18 := h.g6.c1477
theorem i1478 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 107 ∨ v 32 := h.g6.c1478
theorem i1479 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 108 ∨ v 39 := h.g6.c1479
theorem i1480 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 109 ∨ v 46 := h.g6.c1480
theorem i1482 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 63 := h.g6.c1482
theorem i1490 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 85 := h.g6.c1490
theorem i1501 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 89 ∨ v 1 := h.g6.c1501
theorem i1509 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 65 := h.g6.c1509
theorem i1525 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 144 ∨ v 13 := h.g6.c1525
theorem i1526 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 257 ∨ v 258 ∨ v 259 ∨ v 260 ∨ v 261 := h.g6.c1526
theorem i1528 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 76 := h.g6.c1528
theorem i1536 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 85 := h.g6.c1536
theorem i1545 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 92 := h.g6.c1545
theorem i1550 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 127 ∨ v 8 := h.g7.c1550
theorem i1555 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 97 := h.g7.c1555
theorem i1571 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 144 ∨ v 14 := h.g7.c1571
theorem i1572 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 262 ∨ v 263 ∨ v 264 ∨ v 265 ∨ v 266 := h.g7.c1572
theorem i1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 77 := h.g7.c1574
theorem i1582 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 85 := h.g7.c1582
theorem i1591 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 92 := h.g7.c1591
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 127 ∨ v 18 := h.g7.c1596
theorem i1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 98 := h.g7.c1601
theorem i1604 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 133 ∨ v 17 := h.g7.c1604
theorem i1609 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 106 := h.g7.c1609
theorem i1617 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 144 ∨ v 21 := h.g7.c1617
theorem i1618 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 267 ∨ v 268 ∨ v 269 ∨ v 270 ∨ v 271 := h.g7.c1618
theorem i1619 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 78 := h.g7.c1619
theorem i1620 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 79 := h.g7.c1620
theorem i1628 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 85 := h.g7.c1628
theorem i1637 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 92 := h.g7.c1637
theorem i1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 93 := h.g7.c1638
theorem i1642 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 127 ∨ v 32 := h.g7.c1642
theorem i1643 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 128 ∨ v 33 := h.g7.c1643
theorem i1647 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 100 := h.g7.c1647
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 96 ∨ v 29 := h.g7.c1648
theorem i1649 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 132 ∨ v 30 := h.g7.c1649
theorem i1650 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 133 ∨ v 31 := h.g7.c1650
theorem i1655 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 106 := h.g7.c1655
theorem i1656 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 107 := h.g7.c1656
theorem i1664 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 272 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276 := h.g7.c1664
theorem i1665 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 78 := h.g7.c1665
theorem i1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 80 := h.g7.c1666
theorem i1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 85 := h.g7.c1674
theorem i1683 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 92 := h.g7.c1683
theorem i1684 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ ¬ v 94 := h.g7.c1684
theorem i1691 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ ¬ v 130 ∨ v 42 := h.g7.c1691
theorem i1692 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 99 := h.g7.c1692
theorem i1697 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 134 ∨ v 39 := h.g7.c1697
theorem i1699 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 136 ∨ v 41 := h.g7.c1699
theorem i1700 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 137 ∨ v 42 := h.g7.c1700
theorem i1702 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 108 := h.g7.c1702
theorem i1710 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280 ∨ v 281 := h.g7.c1710
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 78 := h.g7.c1711
theorem i1712 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ ¬ v 81 := h.g7.c1712
theorem i1720 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 85 := h.g7.c1720
theorem i1729 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 92 := h.g7.c1729
theorem i1730 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 95 := h.g7.c1730
theorem i1734 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 127 ∨ v 46 := h.g7.c1734
theorem i1738 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 99 := h.g7.c1738
theorem i1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 102 := h.g7.c1739
theorem i1746 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 137 ∨ v 49 := h.g7.c1746
theorem i1747 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 106 := h.g7.c1747
theorem i1755 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 144 ∨ v 49 := h.g7.c1755
theorem i1756 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 282 ∨ v 283 ∨ v 284 ∨ v 285 ∨ v 286 := h.g7.c1756
theorem i1757 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 := h.g7.c1757
theorem i1758 (v : Nat → Prop) (h : Inputs v) : v 287 ∨ v 288 ∨ v 289 ∨ v 290 ∨ v 291 := h.g7.c1758
theorem i1759 (v : Nat → Prop) (h : Inputs v) : v 292 ∨ v 293 ∨ v 294 ∨ v 295 := h.g7.c1759
theorem i1760 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 79 := h.g7.c1760
theorem i1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 86 := h.g7.c1762
theorem i1764 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 93 := h.g7.c1764
theorem i1765 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 73 := h.g7.c1765
theorem i1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 100 := h.g7.c1766
theorem i1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 74 := h.g7.c1767
theorem i1768 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 79 := h.g7.c1768
theorem i1776 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 86 := h.g7.c1776
theorem i1784 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 93 := h.g7.c1784
theorem i1785 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 128 := h.g7.c1785
theorem i1788 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 91 ∨ v 19 := h.g7.c1788
theorem i1789 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 92 ∨ v 26 := h.g7.c1789
theorem i1790 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 94 ∨ v 40 := h.g7.c1790
theorem i1791 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 95 ∨ v 47 := h.g7.c1791
theorem i1792 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 100 := h.g7.c1792
theorem i1793 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 135 := h.g7.c1793
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 97 ∨ v 10 := h.g7.c1795
theorem i1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 98 ∨ v 19 := h.g7.c1796
theorem i1797 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 99 ∨ v 26 := h.g7.c1797
theorem i1798 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 101 ∨ v 40 := h.g7.c1798
theorem i1799 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 102 ∨ v 47 := h.g7.c1799
theorem i1800 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 107 := h.g7.c1800
theorem i1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 66 ∨ v 9 := h.g7.c1802
theorem i1803 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 104 ∨ v 10 := h.g7.c1803
theorem i1804 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 105 ∨ v 19 := h.g7.c1804
theorem i1805 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 106 ∨ v 26 := h.g7.c1805
theorem i1806 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 108 ∨ v 40 := h.g8.c1806
theorem i1807 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 109 ∨ v 47 := h.g8.c1807
theorem i1809 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 63 := h.g8.c1809
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 86 := h.g8.c1817
theorem i1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 64 := h.g8.c1827
theorem i1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 100 := h.g8.c1835
theorem i1852 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 144 ∨ v 13 := h.g8.c1852
theorem i1853 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299 ∨ v 300 := h.g8.c1853
theorem i1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 76 := h.g8.c1855
theorem i1863 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 86 := h.g8.c1863
theorem i1872 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 93 := h.g8.c1872
theorem i1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 100 := h.g8.c1881
theorem i1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 144 ∨ v 14 := h.g8.c1898
theorem i1899 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 ∨ v 305 := h.g8.c1899
theorem i1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 79 := h.g8.c1900
theorem i1901 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 77 := h.g8.c1901
theorem i1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 86 := h.g8.c1909
theorem i1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 93 := h.g8.c1918
theorem i1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 91 := h.g8.c1919
theorem i1920 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 89 ∨ v 15 := h.g8.c1920
theorem i1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 127 ∨ v 18 := h.g8.c1923
theorem i1927 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 100 := h.g8.c1927
theorem i1928 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 98 := h.g8.c1928
theorem i1931 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 133 ∨ v 17 := h.g8.c1931
theorem i1936 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 107 := h.g8.c1936
theorem i1944 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 144 ∨ v 21 := h.g8.c1944
theorem i1945 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309 ∨ v 310 := h.g8.c1945
theorem i1947 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 78 := h.g8.c1947
theorem i1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 86 := h.g8.c1955
theorem i1964 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 93 := h.g8.c1964
theorem i1981 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 137 ∨ v 28 := h.g8.c1981
theorem i1990 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 144 ∨ v 28 := h.g8.c1990
theorem i1991 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 311 ∨ v 312 ∨ v 313 ∨ v 314 ∨ v 315 := h.g8.c1991
theorem i1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 80 := h.g8.c1993
theorem i2001 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 86 := h.g8.c2001
theorem i2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 93 := h.g8.c2010
theorem i2023 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 133 ∨ v 38 := h.g8.c2023
theorem i2024 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 134 ∨ v 39 := h.g8.c2024
theorem i2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 136 ∨ v 41 := h.g8.c2026
theorem i2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 108 := h.g8.c2029
theorem i2037 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 316 ∨ v 317 ∨ v 318 ∨ v 319 ∨ v 320 := h.g8.c2037
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 79 := h.g8.c2038
theorem i2039 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 81 := h.g8.c2039
theorem i2047 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 86 := h.g8.c2047
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 93 := h.g8.c2056
theorem i2057 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 95 := h.g8.c2057
theorem i2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 89 ∨ v 43 := h.g8.c2058
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 128 ∨ v 47 := h.g8.c2062
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 130 ∨ v 49 := h.g8.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 100 := h.g8.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 102 := h.g8.c2066
theorem i2073 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 137 ∨ v 49 := h.g8.c2073
theorem i2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 144 ∨ v 49 := h.g8.c2082
theorem i2083 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324 ∨ v 325 := h.g8.c2083
theorem i2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 := h.g8.c2084
theorem i2085 (v : Nat → Prop) (h : Inputs v) : v 326 ∨ v 327 ∨ v 328 ∨ v 329 ∨ v 330 := h.g8.c2085
theorem i2086 (v : Nat → Prop) (h : Inputs v) : v 331 ∨ v 332 ∨ v 333 ∨ v 334 := h.g8.c2086
theorem i2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 80 := h.g8.c2087
theorem i2089 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 87 := h.g8.c2089
theorem i2091 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 94 := h.g8.c2091
theorem i2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 73 := h.g8.c2092
theorem i2093 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 101 := h.g8.c2093
theorem i2094 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 74 := h.g8.c2094
theorem i2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 80 := h.g8.c2095
theorem i2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 78 ∨ v 27 := h.g8.c2100
theorem i2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 87 := h.g8.c2103
theorem i2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 94 := h.g8.c2111
theorem i2112 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 129 := h.g8.c2112
theorem i2115 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 91 ∨ v 20 := h.g8.c2115
theorem i2116 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 92 ∨ v 27 := h.g8.c2116
theorem i2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 93 ∨ v 34 := h.g8.c2117
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 101 := h.g8.c2119
theorem i2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 136 := h.g8.c2120
theorem i2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 98 ∨ v 20 := h.g8.c2123
theorem i2124 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 99 ∨ v 27 := h.g8.c2124
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 100 ∨ v 34 := h.g8.c2125
theorem i2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 108 := h.g8.c2127
theorem i2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 66 ∨ v 11 := h.g8.c2129
theorem i2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 104 ∨ v 12 := h.g8.c2130
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 105 ∨ v 20 := h.g8.c2131
theorem i2132 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 106 ∨ v 27 := h.g9.c2132
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 107 ∨ v 34 := h.g9.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 109 ∨ v 48 := h.g9.c2134
theorem i2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 63 := h.g9.c2136
theorem i2144 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 87 := h.g9.c2144
theorem i2153 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 94 := h.g9.c2153
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 65 := h.g9.c2163
theorem i2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 135 ∨ v 9 := h.g9.c2168
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 144 ∨ v 13 := h.g9.c2179
theorem i2180 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339 := h.g9.c2180
theorem i2182 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 76 := h.g9.c2182
theorem i2190 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 87 := h.g9.c2190
theorem i2199 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 94 := h.g9.c2199
theorem i2200 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 90 := h.g9.c2200
theorem i2208 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 101 := h.g9.c2208
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 144 ∨ v 14 := h.g9.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344 := h.g9.c2226
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 80 := h.g9.c2227
theorem i2228 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 77 := h.g9.c2228
theorem i2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 87 := h.g9.c2236
theorem i2245 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 94 := h.g9.c2245
theorem i2246 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 91 := h.g9.c2246
theorem i2247 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 89 ∨ v 15 := h.g9.c2247
theorem i2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 126 ∨ v 17 := h.g9.c2249
theorem i2254 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 101 := h.g9.c2254
theorem i2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 98 := h.g9.c2255
theorem i2261 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 136 ∨ v 20 := h.g9.c2261
theorem i2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 144 ∨ v 21 := h.g9.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 ∨ v 349 := h.g9.c2272
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 80 := h.g9.c2273
theorem i2274 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 78 := h.g9.c2274
theorem i2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 87 := h.g9.c2282
theorem i2291 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 94 := h.g9.c2291
theorem i2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 92 := h.g9.c2292
theorem i2296 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 127 ∨ v 25 := h.g9.c2296
theorem i2298 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 129 ∨ v 27 := h.g9.c2298
theorem i2299 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 130 ∨ v 28 := h.g9.c2299
theorem i2300 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 101 := h.g9.c2300
theorem i2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 99 := h.g9.c2301
theorem i2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 133 ∨ v 24 := h.g9.c2304
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 137 ∨ v 28 := h.g9.c2308
theorem i2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 106 := h.g9.c2310
theorem i2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 144 ∨ v 28 := h.g9.c2317
theorem i2318 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354 := h.g9.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 80 := h.g9.c2319
theorem i2328 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 87 := h.g9.c2328
theorem i2339 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 89 ∨ v 29 := h.g9.c2339
theorem i2347 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 100 := h.g9.c2347
theorem i2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 144 ∨ v 35 := h.g9.c2363
theorem i2364 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 := h.g9.c2364
theorem i2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 80 := h.g9.c2365
theorem i2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 81 := h.g9.c2366
theorem i2374 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 87 := h.g9.c2374
theorem i2383 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 94 := h.g9.c2383
theorem i2384 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 95 := h.g9.c2384
theorem i2390 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 129 ∨ v 48 := h.g9.c2390
theorem i2392 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 101 := h.g9.c2392
theorem i2393 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 102 := h.g9.c2393
theorem i2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 96 ∨ v 43 := h.g9.c2394
theorem i2396 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 133 ∨ v 45 := h.g9.c2396
theorem i2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 144 ∨ v 49 := h.g9.c2409
theorem i2410 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 := h.g9.c2410
theorem i2411 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 := h.g9.c2411
theorem i2413 (v : Nat → Prop) (h : Inputs v) : v 370 ∨ v 371 ∨ v 372 ∨ v 373 := h.g9.c2413
theorem i2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 81 := h.g9.c2414
theorem i2416 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 88 := h.g9.c2416
theorem i2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 95 := h.g9.c2418
theorem i2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 73 := h.g9.c2419
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 102 := h.g9.c2420
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 74 := h.g9.c2421
theorem i2427 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 379 ∨ v 1 := h.g9.c2427
theorem i2429 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 391 ∨ v 5 := h.g9.c2429
theorem i2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 397 ∨ v 7 := h.g9.c2430
theorem i2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 403 ∨ v 9 := h.g9.c2431
theorem i2432 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 409 ∨ v 11 := h.g9.c2432
theorem i2433 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 415 ∨ v 13 := h.g9.c2433
theorem i2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 63 := h.g9.c2435
theorem i2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 88 := h.g9.c2443
theorem i2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 95 := h.g9.c2452
theorem i2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 89 ∨ v 1 := h.g9.c2454
theorem i2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 125 ∨ v 2 := h.g10.c2455
theorem i2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 126 ∨ v 5 := h.g10.c2456
theorem i2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 102 := h.g10.c2461
theorem i2463 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 96 ∨ v 1 := h.g10.c2463
theorem i2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 109 := h.g10.c2470
theorem i2478 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 144 ∨ v 13 := h.g10.c2478
theorem i2479 (v : Nat → Prop) (h : Inputs v) : v 416 ∨ v 417 ∨ v 418 ∨ v 419 ∨ v 420 ∨ v 421 := h.g10.c2479
theorem i2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ ¬ v 397 ∨ v 8 := h.g10.c2483
theorem i2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ ¬ v 415 ∨ v 14 := h.g10.c2486
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ ¬ v 76 := h.g10.c2488
theorem i2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 88 := h.g10.c2496
theorem i2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 95 := h.g10.c2505
theorem i2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 90 := h.g10.c2506
theorem i2514 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 102 := h.g10.c2514
theorem i2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ v 109 := h.g10.c2523
theorem i2532 (v : Nat → Prop) (h : Inputs v) : v 422 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426 ∨ v 427 := h.g10.c2532
theorem i2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 379 ∨ v 15 := h.g10.c2533
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 385 ∨ v 16 := h.g10.c2534
theorem i2535 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 391 ∨ v 17 := h.g10.c2535
theorem i2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 403 ∨ v 19 := h.g10.c2537
theorem i2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 415 ∨ v 21 := h.g10.c2539
theorem i2540 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ v 81 := h.g10.c2540
theorem i2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ ¬ v 77 := h.g10.c2541
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ v 88 := h.g10.c2549
theorem i2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ v 95 := h.g10.c2558
theorem i2559 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 91 := h.g10.c2559
theorem i2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 125 ∨ v 16 := h.g10.c2561
theorem i2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 126 ∨ v 17 := h.g10.c2562
theorem i2565 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 129 ∨ v 20 := h.g10.c2565
theorem i2567 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ v 102 := h.g10.c2567
theorem i2568 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ ¬ v 98 := h.g10.c2568
theorem i2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ ¬ v 137 ∨ v 21 := h.g10.c2575
theorem i2576 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ v 109 := h.g10.c2576
theorem i2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 144 ∨ v 21 := h.g10.c2584
theorem i2585 (v : Nat → Prop) (h : Inputs v) : v 428 ∨ v 429 ∨ v 430 ∨ v 431 ∨ v 432 ∨ v 433 := h.g10.c2585
theorem i2586 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 379 ∨ v 22 := h.g10.c2586
theorem i2587 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 385 ∨ v 23 := h.g10.c2587
theorem i2588 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 391 ∨ v 24 := h.g10.c2588
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 397 ∨ v 25 := h.g10.c2589
theorem i2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 403 ∨ v 26 := h.g10.c2590
theorem i2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 409 ∨ v 27 := h.g10.c2591
theorem i2592 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 415 ∨ v 28 := h.g10.c2592
theorem i2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ v 81 := h.g10.c2593
theorem i2594 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ ¬ v 78 := h.g10.c2594
theorem i2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ v 88 := h.g10.c2602
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ v 95 := h.g10.c2611
theorem i2612 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 92 := h.g10.c2612
theorem i2614 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 125 ∨ v 23 := h.g10.c2614
theorem i2615 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 126 ∨ v 24 := h.g10.c2615
theorem i2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 127 ∨ v 25 := h.g10.c2616
theorem i2618 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 129 ∨ v 27 := h.g10.c2618
theorem i2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 130 ∨ v 28 := h.g10.c2619
theorem i2620 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ v 102 := h.g10.c2620
theorem i2621 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 99 := h.g10.c2621
theorem i2622 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 96 ∨ v 22 := h.g10.c2622
theorem i2628 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 137 ∨ v 28 := h.g10.c2628
theorem i2629 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ v 109 := h.g10.c2629
theorem i2630 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 106 := h.g10.c2630
theorem i2637 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 144 ∨ v 28 := h.g10.c2637
theorem i2638 (v : Nat → Prop) (h : Inputs v) : v 434 ∨ v 435 ∨ v 436 ∨ v 437 ∨ v 438 ∨ v 439 := h.g10.c2638
theorem i2639 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 379 ∨ v 29 := h.g10.c2639
theorem i2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 385 ∨ v 30 := h.g10.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 391 ∨ v 31 := h.g10.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 397 ∨ v 32 := h.g10.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 403 ∨ v 33 := h.g10.c2643
theorem i2645 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ ¬ v 415 ∨ v 35 := h.g10.c2645
theorem i2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ v 81 := h.g10.c2646
theorem i2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 79 := h.g10.c2647
theorem i2655 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ v 88 := h.g10.c2655
theorem i2664 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 95 := h.g10.c2664
theorem i2665 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 93 := h.g10.c2665
theorem i2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 89 ∨ v 29 := h.g10.c2666
theorem i2667 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 125 ∨ v 30 := h.g10.c2667
theorem i2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 126 ∨ v 31 := h.g10.c2668
theorem i2669 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 127 ∨ v 32 := h.g10.c2669
theorem i2670 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 128 ∨ v 33 := h.g10.c2670
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 130 ∨ v 35 := h.g10.c2672
theorem i2673 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 102 := h.g10.c2673
theorem i2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 100 := h.g10.c2674
theorem i2675 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 96 ∨ v 29 := h.g10.c2675
theorem i2676 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 132 ∨ v 30 := h.g11.c2676
theorem i2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 133 ∨ v 31 := h.g11.c2677
theorem i2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 135 ∨ v 33 := h.g11.c2679
theorem i2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 137 ∨ v 35 := h.g11.c2681
theorem i2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 109 := h.g11.c2682
theorem i2683 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 107 := h.g11.c2683
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ ¬ v 144 ∨ v 35 := h.g11.c2690
theorem i2691 (v : Nat → Prop) (h : Inputs v) : v 440 ∨ v 441 ∨ v 442 ∨ v 443 ∨ v 444 ∨ v 445 := h.g11.c2691
theorem i2692 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 379 ∨ v 36 := h.g11.c2692
theorem i2694 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 391 ∨ v 38 := h.g11.c2694
theorem i2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 397 ∨ v 39 := h.g11.c2695
theorem i2697 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 409 ∨ v 41 := h.g11.c2697
theorem i2698 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 415 ∨ v 42 := h.g11.c2698
theorem i2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ v 81 := h.g11.c2699
theorem i2700 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 80 := h.g11.c2700
theorem i2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ v 88 := h.g11.c2708
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ v 95 := h.g11.c2717
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 94 := h.g11.c2718
theorem i2719 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 89 ∨ v 36 := h.g11.c2719
theorem i2720 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 125 ∨ v 37 := h.g11.c2720
theorem i2721 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 126 ∨ v 38 := h.g11.c2721
theorem i2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 129 ∨ v 41 := h.g11.c2724
theorem i2726 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ v 102 := h.g11.c2726
theorem i2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 101 := h.g11.c2727
theorem i2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 96 ∨ v 36 := h.g11.c2728
theorem i2730 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 133 ∨ v 38 := h.g11.c2730
theorem i2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 136 ∨ v 41 := h.g11.c2733
theorem i2734 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ ¬ v 137 ∨ v 42 := h.g11.c2734
theorem i2735 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ v 109 := h.g11.c2735
theorem i2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 108 := h.g11.c2736
theorem i2743 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 144 ∨ v 42 := h.g11.c2743
theorem i2744 (v : Nat → Prop) (h : Inputs v) : v 446 ∨ v 447 ∨ v 448 ∨ v 449 ∨ v 450 ∨ v 451 := h.g11.c2744
theorem i2759 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 89 := h.g11.c2759
theorem i2760 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 125 := h.g11.c2760
theorem i2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 126 := h.g11.c2761
theorem i2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 127 := h.g11.c2762
theorem i2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 128 := h.g11.c2763
theorem i2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 129 := h.g11.c2764
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 73 ∨ ¬ v 130 := h.g11.c2765
theorem i2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 96 := h.g11.c2766
theorem i2767 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 132 := h.g11.c2767
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 133 := h.g11.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 134 := h.g11.c2769
theorem i2770 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 135 := h.g11.c2770
theorem i2771 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 136 := h.g11.c2771
theorem i2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 137 := h.g11.c2772
theorem i2779 (v : Nat → Prop) (h : Inputs v) : v 144 := h.g11.c2779
theorem i2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 := h.g11.c2780
theorem i2781 (v : Nat → Prop) (h : Inputs v) : v 452 ∨ v 453 ∨ v 454 ∨ v 455 ∨ v 456 := h.g11.c2781
theorem i2782 (v : Nat → Prop) (h : Inputs v) : v 457 ∨ v 458 ∨ v 459 ∨ v 460 := h.g11.c2782
theorem i2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 457 ∨ v 75 := h.g11.c2783
theorem i2785 (v : Nat → Prop) (h : Inputs v) : ¬ v 458 ∨ v 82 := h.g11.c2785
theorem i2787 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ v 89 := h.g11.c2787
theorem i2788 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ v 463 := h.g11.c2788
theorem i2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ v 96 := h.g11.c2789
theorem i2790 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ v 464 := h.g11.c2790
theorem i2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ v 75 := h.g11.c2791
theorem i2799 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ v 82 := h.g11.c2799
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 118 ∨ v 2 := h.g11.c2801
theorem i2802 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 119 ∨ v 5 := h.g11.c2802
theorem i2803 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 120 ∨ v 7 := h.g11.c2803
theorem i2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 122 ∨ v 11 := h.g11.c2805
theorem i2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 123 ∨ v 13 := h.g11.c2806
theorem i2807 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ v 89 := h.g11.c2807
theorem i2808 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 64 := h.g11.c2808
theorem i2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 126 ∨ v 5 := h.g11.c2810
theorem i2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 127 ∨ v 7 := h.g11.c2811
theorem i2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 128 ∨ v 9 := h.g11.c2812
theorem i2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 129 ∨ v 11 := h.g11.c2813
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 130 ∨ v 13 := h.g11.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ v 96 := h.g11.c2815
theorem i2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ ¬ v 65 := h.g11.c2816
theorem i2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ ¬ v 132 ∨ v 2 := h.g11.c2817
theorem i2819 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ ¬ v 134 ∨ v 7 := h.g11.c2819
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ ¬ v 135 ∨ v 9 := h.g11.c2820
theorem i2821 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ ¬ v 136 ∨ v 11 := h.g11.c2821
theorem i2822 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ ¬ v 137 ∨ v 13 := h.g11.c2822
theorem i2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 456 ∨ v 379 := h.g11.c2823
theorem i2826 (v : Nat → Prop) (h : Inputs v) : ¬ v 456 ∨ ¬ v 391 ∨ v 5 := h.g11.c2826
theorem i2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 456 ∨ ¬ v 397 ∨ v 7 := h.g11.c2827
theorem i2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ v 75 := h.g12.c2831
theorem i2841 (v : Nat → Prop) (h : Inputs v) : ¬ v 466 ∨ ¬ v 118 := h.g12.c2841
theorem i2849 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ v 89 := h.g12.c2849
theorem i2851 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ ¬ v 64 ∨ v 2 := h.g12.c2851
theorem i2852 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ ¬ v 90 ∨ v 4 := h.g12.c2852
theorem i2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ v 96 := h.g12.c2858
theorem i2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 97 ∨ v 4 := h.g12.c2861
theorem i2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 98 ∨ v 16 := h.g12.c2862
theorem i2863 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 99 ∨ v 23 := h.g12.c2863
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ v 379 := h.g12.c2867
theorem i2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 385 := h.g12.c2868
theorem i2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 56 ∨ v 44 := h.g12.c2875
theorem i2876 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 465 ∨ v 466 ∨ v 467 ∨ v 468 ∨ v 469 := h.g12.c2876
theorem i2877 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ v 75 := h.g12.c2877
theorem i2886 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ v 82 := h.g12.c2886
theorem i2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ ¬ v 119 := h.g12.c2887
theorem i2895 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ v 89 := h.g12.c2895
theorem i2896 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 126 := h.g12.c2896
theorem i2897 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 64 ∨ v 5 := h.g12.c2897
theorem i2898 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 90 ∨ v 6 := h.g12.c2898
theorem i2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 91 ∨ v 17 := h.g12.c2899
theorem i2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 93 ∨ v 31 := h.g12.c2901
theorem i2903 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 95 ∨ v 45 := h.g12.c2903
theorem i2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ v 96 := h.g12.c2904
theorem i2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 133 := h.g12.c2905
theorem i2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 98 ∨ v 17 := h.g12.c2908
theorem i2909 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 99 ∨ v 24 := h.g12.c2909
theorem i2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 100 ∨ v 31 := h.g12.c2910
theorem i2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ v 379 := h.g12.c2913
theorem i2914 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 391 := h.g12.c2914
theorem i2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 56 ∨ v 45 := h.g12.c2921
theorem i2922 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 470 ∨ v 471 ∨ v 472 ∨ v 473 ∨ v 474 := h.g12.c2922
theorem i2923 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 75 := h.g12.c2923
theorem i2932 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 82 := h.g12.c2932
theorem i2933 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 120 := h.g12.c2933
theorem i2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 89 := h.g12.c2941
theorem i2942 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 127 := h.g12.c2942
theorem i2943 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 64 ∨ v 7 := h.g12.c2943
theorem i2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 90 ∨ v 8 := h.g12.c2944
theorem i2945 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 91 ∨ v 18 := h.g12.c2945
theorem i2946 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 92 ∨ v 25 := h.g12.c2946
theorem i2947 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 93 ∨ v 32 := h.g12.c2947
theorem i2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 96 := h.g12.c2950
theorem i2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 134 := h.g12.c2951
theorem i2954 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 98 ∨ v 18 := h.g12.c2954
theorem i2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 99 ∨ v 25 := h.g12.c2955
theorem i2956 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 100 ∨ v 32 := h.g12.c2956
theorem i2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 102 ∨ v 46 := h.g12.c2958
theorem i2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ v 379 := h.g12.c2959
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 397 := h.g12.c2960
theorem i2967 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 56 ∨ v 46 := h.g12.c2967
theorem i2968 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 475 ∨ v 476 ∨ v 477 ∨ v 478 ∨ v 479 := h.g12.c2968
theorem i2969 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ v 75 := h.g12.c2969
theorem i2978 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ v 82 := h.g12.c2978
theorem i2979 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ ¬ v 121 := h.g12.c2979
theorem i2987 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ v 89 := h.g12.c2987
theorem i2988 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 128 := h.g12.c2988
theorem i2992 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 92 ∨ v 26 := h.g12.c2992
theorem i2993 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 93 ∨ v 33 := h.g12.c2993
theorem i2996 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ v 96 := h.g12.c2996
theorem i3000 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 98 ∨ v 19 := h.g12.c3000
theorem i3001 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 99 ∨ v 26 := h.g12.c3001
theorem i3002 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 100 ∨ v 33 := h.g12.c3002
theorem i3005 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ v 379 := h.g12.c3005
theorem i3006 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 403 := h.g12.c3006
theorem i3013 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 56 ∨ v 47 := h.g12.c3013
theorem i3014 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 480 ∨ v 481 ∨ v 482 ∨ v 483 ∨ v 484 := h.g12.c3014
theorem i3015 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ v 75 := h.g12.c3015
theorem i3024 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ v 82 := h.g12.c3024
theorem i3025 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 122 := h.g12.c3025
theorem i3033 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ v 89 := h.g12.c3033
theorem i3034 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 129 := h.g12.c3034
theorem i3035 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 64 ∨ v 11 := h.g12.c3035
theorem i3036 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 90 ∨ v 12 := h.g12.c3036
theorem i3037 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 91 ∨ v 20 := h.g12.c3037
theorem i3041 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 95 ∨ v 48 := h.g12.c3041
theorem i3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ v 96 := h.g12.c3042
theorem i3043 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 136 := h.g12.c3043
theorem i3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 97 ∨ v 12 := h.g12.c3045
theorem i3046 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 98 ∨ v 20 := h.g12.c3046
theorem i3047 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 99 ∨ v 27 := h.g13.c3047
theorem i3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 100 ∨ v 34 := h.g13.c3048
theorem i3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 102 ∨ v 48 := h.g13.c3050
theorem i3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ v 379 := h.g13.c3051
theorem i3052 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ ¬ v 409 := h.g13.c3052
theorem i3059 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ ¬ v 56 ∨ v 48 := h.g13.c3059
theorem i3060 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 485 ∨ v 486 ∨ v 487 ∨ v 488 ∨ v 489 := h.g13.c3060
theorem i3061 (v : Nat → Prop) (h : Inputs v) : ¬ v 490 ∨ v 75 := h.g13.c3061
theorem i3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ v 82 := h.g13.c3070
theorem i3071 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 123 := h.g13.c3071
theorem i3079 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ v 89 := h.g13.c3079
theorem i3080 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 130 := h.g13.c3080
theorem i3088 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ v 96 := h.g13.c3088
theorem i3089 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 137 := h.g13.c3089
theorem i3097 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ v 379 := h.g13.c3097
theorem i3098 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 415 := h.g13.c3098
theorem i3106 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 490 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494 := h.g13.c3106
theorem i3107 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 := h.g13.c3107
theorem i3108 (v : Nat → Prop) (h : Inputs v) : v 495 ∨ v 496 ∨ v 497 ∨ v 498 ∨ v 499 := h.g13.c3108
theorem i3109 (v : Nat → Prop) (h : Inputs v) : v 500 ∨ v 501 ∨ v 502 ∨ v 503 := h.g13.c3109
theorem i3110 (v : Nat → Prop) (h : Inputs v) : ¬ v 500 ∨ v 111 := h.g13.c3110
theorem i3112 (v : Nat → Prop) (h : Inputs v) : ¬ v 501 ∨ v 118 := h.g13.c3112
theorem i3114 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ v 125 := h.g13.c3114
theorem i3115 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ v 463 := h.g13.c3115
theorem i3116 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ v 132 := h.g13.c3116
theorem i3117 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ v 464 := h.g13.c3117
theorem i3118 (v : Nat → Prop) (h : Inputs v) : ¬ v 495 ∨ v 111 := h.g13.c3118
theorem i3126 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ v 118 := h.g13.c3126
theorem i3128 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ ¬ v 82 ∨ v 3 := h.g13.c3128
theorem i3129 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ ¬ v 119 ∨ v 6 := h.g13.c3129
theorem i3130 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ ¬ v 120 ∨ v 8 := h.g13.c3130
theorem i3131 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ ¬ v 121 ∨ v 10 := h.g13.c3131
theorem i3132 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ ¬ v 122 ∨ v 12 := h.g13.c3132
theorem i3133 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ ¬ v 123 ∨ v 14 := h.g13.c3133
theorem i3134 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ v 125 := h.g13.c3134
theorem i3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 90 := h.g13.c3135
theorem i3136 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 89 ∨ v 3 := h.g13.c3136
theorem i3138 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 127 ∨ v 8 := h.g13.c3138
theorem i3139 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 128 ∨ v 10 := h.g13.c3139
theorem i3140 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 129 ∨ v 12 := h.g13.c3140
theorem i3141 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ ¬ v 130 ∨ v 14 := h.g13.c3141
theorem i3142 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ v 132 := h.g13.c3142
theorem i3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 97 := h.g13.c3143
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 96 ∨ v 3 := h.g13.c3144
theorem i3146 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 134 ∨ v 8 := h.g13.c3146
theorem i3149 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ ¬ v 137 ∨ v 14 := h.g13.c3149
theorem i3150 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ v 385 := h.g13.c3150
theorem i3152 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 379 ∨ v 3 := h.g13.c3152
theorem i3153 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 391 ∨ v 6 := h.g13.c3153
theorem i3154 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 397 ∨ v 8 := h.g13.c3154
theorem i3155 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 403 ∨ v 10 := h.g13.c3155
theorem i3157 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ ¬ v 415 ∨ v 14 := h.g13.c3157
theorem i3158 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ v 111 := h.g13.c3158
theorem i3168 (v : Nat → Prop) (h : Inputs v) : ¬ v 505 ∨ ¬ v 82 := h.g13.c3168
theorem i3176 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ v 125 := h.g13.c3176
theorem i3177 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ ¬ v 89 := h.g13.c3177
theorem i3178 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ ¬ v 64 ∨ v 1 := h.g13.c3178
theorem i3179 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ ¬ v 90 ∨ v 3 := h.g13.c3179
theorem i3180 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ ¬ v 91 ∨ v 15 := h.g13.c3180
theorem i3185 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 132 := h.g13.c3185
theorem i3188 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 97 ∨ v 3 := h.g13.c3188
theorem i3190 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 99 ∨ v 22 := h.g13.c3190
theorem i3191 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 100 ∨ v 29 := h.g13.c3191
theorem i3194 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 385 := h.g13.c3194
theorem i3195 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 379 := h.g13.c3195
theorem i3202 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 56 ∨ v 43 := h.g13.c3202
theorem i3203 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 504 ∨ v 505 ∨ v 506 ∨ v 507 ∨ v 508 := h.g13.c3203
theorem i3204 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 111 := h.g13.c3204
theorem i3214 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ ¬ v 119 := h.g13.c3214
theorem i3222 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ v 125 := h.g13.c3222
theorem i3223 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ ¬ v 126 := h.g13.c3223
theorem i3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ ¬ v 64 ∨ v 5 := h.g13.c3224
theorem i3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ ¬ v 90 ∨ v 6 := h.g13.c3225
theorem i3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ ¬ v 91 ∨ v 17 := h.g13.c3226
theorem i3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ ¬ v 93 ∨ v 31 := h.g13.c3228
theorem i3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ v 132 := h.g13.c3231
theorem i3232 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 133 := h.g13.c3232
theorem i3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 98 ∨ v 17 := h.g13.c3235
theorem i3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 99 ∨ v 24 := h.g13.c3236
theorem i3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 100 ∨ v 31 := h.g13.c3237
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ v 385 := h.g14.c3240
theorem i3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 391 := h.g14.c3241
theorem i3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 56 ∨ v 45 := h.g14.c3248
theorem i3249 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 509 ∨ v 510 ∨ v 511 ∨ v 512 ∨ v 513 := h.g14.c3249
theorem i3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ v 111 := h.g14.c3250
theorem i3260 (v : Nat → Prop) (h : Inputs v) : ¬ v 515 ∨ ¬ v 120 := h.g14.c3260
theorem i3268 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ v 125 := h.g14.c3268
theorem i3269 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 127 := h.g14.c3269
theorem i3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 64 ∨ v 7 := h.g14.c3270
theorem i3271 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 90 ∨ v 8 := h.g14.c3271
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 91 ∨ v 18 := h.g14.c3272
theorem i3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 92 ∨ v 25 := h.g14.c3273
theorem i3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 93 ∨ v 32 := h.g14.c3274
theorem i3276 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 95 ∨ v 46 := h.g14.c3276
theorem i3277 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ v 132 := h.g14.c3277
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 98 ∨ v 18 := h.g14.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 99 ∨ v 25 := h.g14.c3282
theorem i3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 100 ∨ v 32 := h.g14.c3283
theorem i3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ v 385 := h.g14.c3286
theorem i3287 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 397 := h.g14.c3287
theorem i3294 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 56 ∨ v 46 := h.g14.c3294
theorem i3295 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 514 ∨ v 515 ∨ v 516 ∨ v 517 ∨ v 518 := h.g14.c3295
theorem i3296 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ v 111 := h.g14.c3296
theorem i3305 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ v 118 := h.g14.c3305
theorem i3306 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ ¬ v 121 := h.g14.c3306
theorem i3314 (v : Nat → Prop) (h : Inputs v) : ¬ v 521 ∨ v 125 := h.g14.c3314
theorem i3315 (v : Nat → Prop) (h : Inputs v) : ¬ v 521 ∨ ¬ v 128 := h.g14.c3315
theorem i3317 (v : Nat → Prop) (h : Inputs v) : ¬ v 521 ∨ ¬ v 90 ∨ v 10 := h.g14.c3317
theorem i3323 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ v 132 := h.g14.c3323
theorem i3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ ¬ v 135 := h.g14.c3324
theorem i3329 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ ¬ v 100 ∨ v 33 := h.g14.c3329
theorem i3333 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ ¬ v 403 := h.g14.c3333
theorem i3340 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ ¬ v 56 ∨ v 47 := h.g14.c3340
theorem i3341 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 519 ∨ v 520 ∨ v 521 ∨ v 522 ∨ v 523 := h.g14.c3341
theorem i3342 (v : Nat → Prop) (h : Inputs v) : ¬ v 524 ∨ v 111 := h.g14.c3342
theorem i3352 (v : Nat → Prop) (h : Inputs v) : ¬ v 525 ∨ ¬ v 122 := h.g14.c3352
theorem i3360 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ v 125 := h.g14.c3360
theorem i3361 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 129 := h.g14.c3361
theorem i3362 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 64 ∨ v 11 := h.g14.c3362
theorem i3363 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 90 ∨ v 12 := h.g14.c3363
theorem i3364 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 91 ∨ v 20 := h.g14.c3364
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ v 132 := h.g14.c3369
theorem i3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 98 ∨ v 20 := h.g14.c3373
theorem i3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 100 ∨ v 34 := h.g14.c3375
theorem i3377 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 102 ∨ v 48 := h.g14.c3377
theorem i3378 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ v 385 := h.g14.c3378
theorem i3379 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 409 := h.g14.c3379
theorem i3386 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 56 ∨ v 48 := h.g14.c3386
theorem i3387 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 524 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 528 := h.g14.c3387
theorem i3388 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ v 111 := h.g14.c3388
theorem i3398 (v : Nat → Prop) (h : Inputs v) : ¬ v 530 ∨ ¬ v 123 := h.g14.c3398
theorem i3406 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ v 125 := h.g14.c3406
theorem i3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ v 132 := h.g14.c3415
theorem i3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 137 := h.g14.c3416
theorem i3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ v 385 := h.g14.c3424
theorem i3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 415 := h.g14.c3425
theorem i3433 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 529 ∨ v 530 ∨ v 531 ∨ v 532 ∨ v 533 := h.g14.c3433
theorem i3434 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 := h.g14.c3434
theorem i3435 (v : Nat → Prop) (h : Inputs v) : v 534 ∨ v 535 ∨ v 536 ∨ v 537 ∨ v 538 := h.g14.c3435
theorem i3436 (v : Nat → Prop) (h : Inputs v) : v 539 ∨ v 540 ∨ v 541 ∨ v 542 := h.g14.c3436
theorem i3437 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 112 := h.g14.c3437
theorem i3439 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 119 := h.g14.c3439
theorem i3441 (v : Nat → Prop) (h : Inputs v) : ¬ v 541 ∨ v 126 := h.g14.c3441
theorem i3442 (v : Nat → Prop) (h : Inputs v) : ¬ v 541 ∨ v 463 := h.g14.c3442
theorem i3443 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ v 133 := h.g14.c3443
theorem i3444 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ v 464 := h.g14.c3444
theorem i3445 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ v 112 := h.g14.c3445
theorem i3453 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ v 119 := h.g14.c3453
theorem i3455 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ ¬ v 82 ∨ v 15 := h.g14.c3455
theorem i3456 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ ¬ v 118 ∨ v 16 := h.g14.c3456
theorem i3457 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ ¬ v 120 ∨ v 18 := h.g14.c3457
theorem i3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ ¬ v 121 ∨ v 19 := h.g14.c3458
theorem i3459 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ ¬ v 122 ∨ v 20 := h.g14.c3459
theorem i3460 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ ¬ v 123 ∨ v 21 := h.g14.c3460
theorem i3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ v 126 := h.g14.c3461
theorem i3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 91 := h.g14.c3462
theorem i3463 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 89 ∨ v 15 := h.g14.c3463
theorem i3464 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 125 ∨ v 16 := h.g14.c3464
theorem i3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 127 ∨ v 18 := h.g14.c3465
theorem i3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 128 ∨ v 19 := h.g14.c3466
theorem i3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 129 ∨ v 20 := h.g15.c3467
theorem i3468 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ ¬ v 130 ∨ v 21 := h.g15.c3468
theorem i3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ v 133 := h.g15.c3469
theorem i3470 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 98 := h.g15.c3470
theorem i3471 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 96 ∨ v 15 := h.g15.c3471
theorem i3472 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 132 ∨ v 16 := h.g15.c3472
theorem i3473 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 134 ∨ v 18 := h.g15.c3473
theorem i3474 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 135 ∨ v 19 := h.g15.c3474
theorem i3475 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 136 ∨ v 20 := h.g15.c3475
theorem i3476 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ ¬ v 137 ∨ v 21 := h.g15.c3476
theorem i3477 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ v 391 := h.g15.c3477
theorem i3479 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 379 ∨ v 15 := h.g15.c3479
theorem i3480 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 385 ∨ v 16 := h.g15.c3480
theorem i3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 397 ∨ v 18 := h.g15.c3481
theorem i3482 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 403 ∨ v 19 := h.g15.c3482
theorem i3483 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 409 ∨ v 20 := h.g15.c3483
theorem i3484 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ ¬ v 415 ∨ v 21 := h.g15.c3484
theorem i3485 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ v 112 := h.g15.c3485
theorem i3494 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 119 := h.g15.c3494
theorem i3495 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 82 := h.g15.c3495
theorem i3503 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ v 126 := h.g15.c3503
theorem i3504 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ ¬ v 89 := h.g15.c3504
theorem i3505 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ ¬ v 64 ∨ v 1 := h.g15.c3505
theorem i3506 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ ¬ v 90 ∨ v 3 := h.g15.c3506
theorem i3507 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ ¬ v 91 ∨ v 15 := h.g15.c3507
theorem i3509 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ ¬ v 93 ∨ v 29 := h.g15.c3509
theorem i3512 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 133 := h.g15.c3512
theorem i3513 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 96 := h.g15.c3513
theorem i3516 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 98 ∨ v 15 := h.g15.c3516
theorem i3517 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 99 ∨ v 22 := h.g15.c3517
theorem i3518 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 100 ∨ v 29 := h.g15.c3518
theorem i3519 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 101 ∨ v 36 := h.g15.c3519
theorem i3520 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 102 ∨ v 43 := h.g15.c3520
theorem i3521 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 391 := h.g15.c3521
theorem i3522 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 379 := h.g15.c3522
theorem i3529 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 56 ∨ v 43 := h.g15.c3529
theorem i3530 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 543 ∨ v 544 ∨ v 545 ∨ v 546 ∨ v 547 := h.g15.c3530
theorem i3531 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 112 := h.g15.c3531
theorem i3541 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 118 := h.g15.c3541
theorem i3549 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ v 126 := h.g15.c3549
theorem i3550 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 125 := h.g15.c3550
theorem i3552 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 90 ∨ v 4 := h.g15.c3552
theorem i3553 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 91 ∨ v 16 := h.g15.c3553
theorem i3554 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 92 ∨ v 23 := h.g15.c3554
theorem i3555 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 93 ∨ v 30 := h.g15.c3555
theorem i3557 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ ¬ v 95 ∨ v 44 := h.g15.c3557
theorem i3558 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ v 133 := h.g15.c3558
theorem i3559 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ ¬ v 132 := h.g15.c3559
theorem i3562 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ ¬ v 98 ∨ v 16 := h.g15.c3562
theorem i3564 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ ¬ v 100 ∨ v 30 := h.g15.c3564
theorem i3567 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ v 391 := h.g15.c3567
theorem i3568 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 385 := h.g15.c3568
theorem i3575 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 56 ∨ v 44 := h.g15.c3575
theorem i3576 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 548 ∨ v 549 ∨ v 550 ∨ v 551 ∨ v 552 := h.g15.c3576
theorem i3577 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ v 112 := h.g15.c3577
theorem i3586 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ v 119 := h.g15.c3586
theorem i3587 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 120 := h.g15.c3587
theorem i3595 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ v 126 := h.g15.c3595
theorem i3596 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ ¬ v 127 := h.g15.c3596
theorem i3597 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ ¬ v 64 ∨ v 7 := h.g15.c3597
theorem i3598 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ ¬ v 90 ∨ v 8 := h.g15.c3598
theorem i3599 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ ¬ v 91 ∨ v 18 := h.g15.c3599
theorem i3600 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ ¬ v 92 ∨ v 25 := h.g15.c3600
theorem i3603 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ ¬ v 95 ∨ v 46 := h.g15.c3603
theorem i3604 (v : Nat → Prop) (h : Inputs v) : ¬ v 556 ∨ v 133 := h.g15.c3604
theorem i3608 (v : Nat → Prop) (h : Inputs v) : ¬ v 556 ∨ ¬ v 98 ∨ v 18 := h.g15.c3608
theorem i3609 (v : Nat → Prop) (h : Inputs v) : ¬ v 556 ∨ ¬ v 99 ∨ v 25 := h.g15.c3609
theorem i3612 (v : Nat → Prop) (h : Inputs v) : ¬ v 556 ∨ ¬ v 102 ∨ v 46 := h.g15.c3612
theorem i3613 (v : Nat → Prop) (h : Inputs v) : ¬ v 557 ∨ v 391 := h.g15.c3613
theorem i3614 (v : Nat → Prop) (h : Inputs v) : ¬ v 557 ∨ ¬ v 397 := h.g15.c3614
theorem i3621 (v : Nat → Prop) (h : Inputs v) : ¬ v 557 ∨ ¬ v 56 ∨ v 46 := h.g15.c3621
theorem i3622 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 553 ∨ v 554 ∨ v 555 ∨ v 556 ∨ v 557 := h.g15.c3622
theorem i3623 (v : Nat → Prop) (h : Inputs v) : ¬ v 558 ∨ v 112 := h.g15.c3623
theorem i3632 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ v 119 := h.g15.c3632
theorem i3633 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ ¬ v 121 := h.g15.c3633
theorem i3641 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ v 126 := h.g15.c3641
theorem i3642 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ ¬ v 128 := h.g15.c3642
theorem i3643 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ ¬ v 64 ∨ v 9 := h.g15.c3643
theorem i3645 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ ¬ v 91 ∨ v 19 := h.g15.c3645
theorem i3647 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ ¬ v 93 ∨ v 33 := h.g15.c3647
theorem i3650 (v : Nat → Prop) (h : Inputs v) : ¬ v 561 ∨ v 133 := h.g16.c3650
theorem i3656 (v : Nat → Prop) (h : Inputs v) : ¬ v 561 ∨ ¬ v 100 ∨ v 33 := h.g16.c3656
theorem i3659 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ v 391 := h.g16.c3659
theorem i3660 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ ¬ v 403 := h.g16.c3660
theorem i3667 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ ¬ v 56 ∨ v 47 := h.g16.c3667
theorem i3668 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 558 ∨ v 559 ∨ v 560 ∨ v 561 ∨ v 562 := h.g16.c3668
theorem i3669 (v : Nat → Prop) (h : Inputs v) : ¬ v 563 ∨ v 112 := h.g16.c3669
theorem i3678 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ v 119 := h.g16.c3678
theorem i3679 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ ¬ v 122 := h.g16.c3679
theorem i3687 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ v 126 := h.g16.c3687
theorem i3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ ¬ v 129 := h.g16.c3688
theorem i3689 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ ¬ v 64 ∨ v 11 := h.g16.c3689
theorem i3690 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ ¬ v 90 ∨ v 12 := h.g16.c3690
theorem i3691 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ ¬ v 91 ∨ v 20 := h.g16.c3691
theorem i3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ ¬ v 94 ∨ v 41 := h.g16.c3694
theorem i3695 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ ¬ v 95 ∨ v 48 := h.g16.c3695
theorem i3696 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ v 133 := h.g16.c3696
theorem i3697 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ ¬ v 136 := h.g16.c3697
theorem i3700 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ ¬ v 98 ∨ v 20 := h.g16.c3700
theorem i3701 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ ¬ v 99 ∨ v 27 := h.g16.c3701
theorem i3702 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ ¬ v 100 ∨ v 34 := h.g16.c3702
theorem i3703 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ ¬ v 101 ∨ v 41 := h.g16.c3703
theorem i3705 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ v 391 := h.g16.c3705
theorem i3706 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 409 := h.g16.c3706
theorem i3713 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 56 ∨ v 48 := h.g16.c3713
theorem i3714 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 563 ∨ v 564 ∨ v 565 ∨ v 566 ∨ v 567 := h.g16.c3714
theorem i3715 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ v 112 := h.g16.c3715
theorem i3724 (v : Nat → Prop) (h : Inputs v) : ¬ v 569 ∨ v 119 := h.g16.c3724
theorem i3725 (v : Nat → Prop) (h : Inputs v) : ¬ v 569 ∨ ¬ v 123 := h.g16.c3725
theorem i3733 (v : Nat → Prop) (h : Inputs v) : ¬ v 570 ∨ v 126 := h.g16.c3733
theorem i3734 (v : Nat → Prop) (h : Inputs v) : ¬ v 570 ∨ ¬ v 130 := h.g16.c3734
theorem i3741 (v : Nat → Prop) (h : Inputs v) : ¬ v 570 ∨ ¬ v 95 ∨ v 49 := h.g16.c3741
theorem i3742 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ v 133 := h.g16.c3742
theorem i3743 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 137 := h.g16.c3743
theorem i3747 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 99 ∨ v 28 := h.g16.c3747
theorem i3748 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 100 ∨ v 35 := h.g16.c3748
theorem i3751 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ v 391 := h.g16.c3751
theorem i3752 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 415 := h.g16.c3752
theorem i3759 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 56 ∨ v 49 := h.g16.c3759
theorem i3760 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 568 ∨ v 569 ∨ v 570 ∨ v 571 ∨ v 572 := h.g16.c3760
theorem i3761 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 := h.g16.c3761
theorem i3762 (v : Nat → Prop) (h : Inputs v) : v 573 ∨ v 574 ∨ v 575 ∨ v 576 ∨ v 577 := h.g16.c3762
theorem i3763 (v : Nat → Prop) (h : Inputs v) : v 578 ∨ v 579 ∨ v 580 ∨ v 581 := h.g16.c3763
theorem i3764 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 113 := h.g16.c3764
theorem i3766 (v : Nat → Prop) (h : Inputs v) : ¬ v 579 ∨ v 120 := h.g16.c3766
theorem i3768 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 127 := h.g16.c3768
theorem i3769 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 463 := h.g16.c3769
theorem i3770 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 134 := h.g16.c3770
theorem i3771 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 464 := h.g16.c3771
theorem i3772 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ v 113 := h.g16.c3772
theorem i3780 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ v 120 := h.g16.c3780
theorem i3782 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 82 ∨ v 22 := h.g16.c3782
theorem i3784 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 119 ∨ v 24 := h.g16.c3784
theorem i3786 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 122 ∨ v 27 := h.g16.c3786
theorem i3787 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 123 ∨ v 28 := h.g16.c3787
theorem i3788 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ v 127 := h.g16.c3788
theorem i3789 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 92 := h.g16.c3789
theorem i3790 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 89 ∨ v 22 := h.g16.c3790
theorem i3792 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 126 ∨ v 24 := h.g16.c3792
theorem i3794 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 129 ∨ v 27 := h.g16.c3794
theorem i3795 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ ¬ v 130 ∨ v 28 := h.g16.c3795
theorem i3796 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 134 := h.g16.c3796
theorem i3797 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 99 := h.g16.c3797
theorem i3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 96 ∨ v 22 := h.g16.c3798
theorem i3801 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 135 ∨ v 26 := h.g16.c3801
theorem i3802 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 136 ∨ v 27 := h.g16.c3802
theorem i3803 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ ¬ v 137 ∨ v 28 := h.g16.c3803
theorem i3804 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ v 397 := h.g16.c3804
theorem i3806 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ ¬ v 379 ∨ v 22 := h.g16.c3806
theorem i3807 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ ¬ v 385 ∨ v 23 := h.g16.c3807
theorem i3809 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ ¬ v 403 ∨ v 26 := h.g16.c3809
theorem i3810 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ ¬ v 409 ∨ v 27 := h.g16.c3810
theorem i3811 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ ¬ v 415 ∨ v 28 := h.g16.c3811
theorem i3812 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ v 113 := h.g16.c3812
theorem i3821 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ v 120 := h.g16.c3821
theorem i3822 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ ¬ v 82 := h.g16.c3822
theorem i3830 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ v 127 := h.g16.c3830
theorem i3831 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 89 := h.g16.c3831
theorem i3832 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 64 ∨ v 1 := h.g16.c3832
theorem i3833 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 90 ∨ v 3 := h.g16.c3833
theorem i3834 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 91 ∨ v 15 := h.g17.c3834
theorem i3835 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 92 ∨ v 22 := h.g17.c3835
theorem i3836 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 93 ∨ v 29 := h.g17.c3836
theorem i3838 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 95 ∨ v 43 := h.g17.c3838
theorem i3839 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ v 134 := h.g17.c3839
theorem i3840 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 96 := h.g17.c3840
theorem i3841 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 65 ∨ v 1 := h.g17.c3841
theorem i3842 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 97 ∨ v 3 := h.g17.c3842
theorem i3844 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 99 ∨ v 22 := h.g17.c3844
theorem i3845 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 100 ∨ v 29 := h.g17.c3845
theorem i3846 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 101 ∨ v 36 := h.g17.c3846
theorem i3847 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ ¬ v 102 ∨ v 43 := h.g17.c3847
theorem i3848 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ v 397 := h.g17.c3848
theorem i3849 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ ¬ v 379 := h.g17.c3849
theorem i3856 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ ¬ v 56 ∨ v 43 := h.g17.c3856
theorem i3857 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 582 ∨ v 583 ∨ v 584 ∨ v 585 ∨ v 586 := h.g17.c3857
theorem i3858 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ v 113 := h.g17.c3858
theorem i3868 (v : Nat → Prop) (h : Inputs v) : ¬ v 588 ∨ ¬ v 118 := h.g17.c3868
theorem i3876 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ v 127 := h.g17.c3876
theorem i3879 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 90 ∨ v 4 := h.g17.c3879
theorem i3880 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 91 ∨ v 16 := h.g17.c3880
theorem i3882 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 93 ∨ v 30 := h.g17.c3882
theorem i3884 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 95 ∨ v 44 := h.g17.c3884
theorem i3885 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ v 134 := h.g17.c3885
theorem i3889 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ ¬ v 98 ∨ v 16 := h.g17.c3889
theorem i3891 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ ¬ v 100 ∨ v 30 := h.g17.c3891
theorem i3893 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ ¬ v 102 ∨ v 44 := h.g17.c3893
theorem i3894 (v : Nat → Prop) (h : Inputs v) : ¬ v 591 ∨ v 397 := h.g17.c3894
theorem i3895 (v : Nat → Prop) (h : Inputs v) : ¬ v 591 ∨ ¬ v 385 := h.g17.c3895
theorem i3902 (v : Nat → Prop) (h : Inputs v) : ¬ v 591 ∨ ¬ v 56 ∨ v 44 := h.g17.c3902
theorem i3903 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 587 ∨ v 588 ∨ v 589 ∨ v 590 ∨ v 591 := h.g17.c3903
theorem i3904 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ v 113 := h.g17.c3904
theorem i3913 (v : Nat → Prop) (h : Inputs v) : ¬ v 593 ∨ v 120 := h.g17.c3913
theorem i3914 (v : Nat → Prop) (h : Inputs v) : ¬ v 593 ∨ ¬ v 119 := h.g17.c3914
theorem i3922 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ v 127 := h.g17.c3922
theorem i3923 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 126 := h.g17.c3923
theorem i3924 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 64 ∨ v 5 := h.g17.c3924
theorem i3926 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 91 ∨ v 17 := h.g17.c3926
theorem i3927 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 92 ∨ v 24 := h.g17.c3927
theorem i3928 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 93 ∨ v 31 := h.g17.c3928
theorem i3929 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 94 ∨ v 38 := h.g17.c3929
theorem i3930 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 95 ∨ v 45 := h.g17.c3930
theorem i3931 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ v 134 := h.g17.c3931
theorem i3932 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ ¬ v 133 := h.g17.c3932
theorem i3935 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ ¬ v 98 ∨ v 17 := h.g17.c3935
theorem i3936 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ ¬ v 99 ∨ v 24 := h.g17.c3936
theorem i3937 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ ¬ v 100 ∨ v 31 := h.g17.c3937
theorem i3938 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ ¬ v 101 ∨ v 38 := h.g17.c3938
theorem i3939 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ ¬ v 102 ∨ v 45 := h.g17.c3939
theorem i3940 (v : Nat → Prop) (h : Inputs v) : ¬ v 596 ∨ v 397 := h.g17.c3940
theorem i3941 (v : Nat → Prop) (h : Inputs v) : ¬ v 596 ∨ ¬ v 391 := h.g17.c3941
theorem i3948 (v : Nat → Prop) (h : Inputs v) : ¬ v 596 ∨ ¬ v 56 ∨ v 45 := h.g17.c3948
theorem i3949 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 592 ∨ v 593 ∨ v 594 ∨ v 595 ∨ v 596 := h.g17.c3949
theorem i3950 (v : Nat → Prop) (h : Inputs v) : ¬ v 597 ∨ v 113 := h.g17.c3950
theorem i3959 (v : Nat → Prop) (h : Inputs v) : ¬ v 598 ∨ v 120 := h.g17.c3959
theorem i3960 (v : Nat → Prop) (h : Inputs v) : ¬ v 598 ∨ ¬ v 121 := h.g17.c3960
theorem i3968 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ v 127 := h.g17.c3968
theorem i3969 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ ¬ v 128 := h.g17.c3969
theorem i3972 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ ¬ v 91 ∨ v 19 := h.g17.c3972
theorem i3974 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ ¬ v 93 ∨ v 33 := h.g17.c3974
theorem i3977 (v : Nat → Prop) (h : Inputs v) : ¬ v 600 ∨ v 134 := h.g17.c3977
theorem i3978 (v : Nat → Prop) (h : Inputs v) : ¬ v 600 ∨ ¬ v 135 := h.g17.c3978
theorem i3982 (v : Nat → Prop) (h : Inputs v) : ¬ v 600 ∨ ¬ v 99 ∨ v 26 := h.g17.c3982
theorem i3983 (v : Nat → Prop) (h : Inputs v) : ¬ v 600 ∨ ¬ v 100 ∨ v 33 := h.g17.c3983
theorem i3986 (v : Nat → Prop) (h : Inputs v) : ¬ v 601 ∨ v 397 := h.g17.c3986
theorem i3987 (v : Nat → Prop) (h : Inputs v) : ¬ v 601 ∨ ¬ v 403 := h.g17.c3987
theorem i3994 (v : Nat → Prop) (h : Inputs v) : ¬ v 601 ∨ ¬ v 56 ∨ v 47 := h.g17.c3994
theorem i3995 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 597 ∨ v 598 ∨ v 599 ∨ v 600 ∨ v 601 := h.g17.c3995
theorem i3996 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ v 113 := h.g17.c3996
theorem i4005 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ v 120 := h.g17.c4005
theorem i4006 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ ¬ v 122 := h.g17.c4006
theorem i4014 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ v 127 := h.g17.c4014
theorem i4015 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 129 := h.g17.c4015
theorem i4016 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 64 ∨ v 11 := h.g17.c4016
theorem i4017 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 90 ∨ v 12 := h.g17.c4017
theorem i4018 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 91 ∨ v 20 := h.g17.c4018
theorem i4019 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 92 ∨ v 27 := h.g17.c4019
theorem i4021 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 94 ∨ v 41 := h.g17.c4021
theorem i4022 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 95 ∨ v 48 := h.g17.c4022
theorem i4023 (v : Nat → Prop) (h : Inputs v) : ¬ v 605 ∨ v 134 := h.g17.c4023
theorem i4024 (v : Nat → Prop) (h : Inputs v) : ¬ v 605 ∨ ¬ v 136 := h.g18.c4024
theorem i4027 (v : Nat → Prop) (h : Inputs v) : ¬ v 605 ∨ ¬ v 98 ∨ v 20 := h.g18.c4027
theorem i4028 (v : Nat → Prop) (h : Inputs v) : ¬ v 605 ∨ ¬ v 99 ∨ v 27 := h.g18.c4028
theorem i4030 (v : Nat → Prop) (h : Inputs v) : ¬ v 605 ∨ ¬ v 101 ∨ v 41 := h.g18.c4030
theorem i4032 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ v 397 := h.g18.c4032
theorem i4033 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ ¬ v 409 := h.g18.c4033
theorem i4040 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ ¬ v 56 ∨ v 48 := h.g18.c4040
theorem i4041 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 602 ∨ v 603 ∨ v 604 ∨ v 605 ∨ v 606 := h.g18.c4041
theorem i4042 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ v 113 := h.g18.c4042
theorem i4051 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ v 120 := h.g18.c4051
theorem i4052 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ ¬ v 123 := h.g18.c4052
theorem i4060 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ v 127 := h.g18.c4060
theorem i4061 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ ¬ v 130 := h.g18.c4061
theorem i4064 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ ¬ v 91 ∨ v 21 := h.g18.c4064
theorem i4068 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ ¬ v 95 ∨ v 49 := h.g18.c4068
theorem i4069 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ v 134 := h.g18.c4069
theorem i4070 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ ¬ v 137 := h.g18.c4070
theorem i4078 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ v 397 := h.g18.c4078
theorem i4079 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 415 := h.g18.c4079
theorem i4086 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 56 ∨ v 49 := h.g18.c4086
theorem i4087 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 607 ∨ v 608 ∨ v 609 ∨ v 610 ∨ v 611 := h.g18.c4087
theorem i4088 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 := h.g18.c4088
theorem i4089 (v : Nat → Prop) (h : Inputs v) : v 612 ∨ v 613 ∨ v 614 ∨ v 615 ∨ v 616 := h.g18.c4089
theorem i4090 (v : Nat → Prop) (h : Inputs v) : v 617 ∨ v 618 ∨ v 619 ∨ v 620 := h.g18.c4090
theorem i4091 (v : Nat → Prop) (h : Inputs v) : ¬ v 617 ∨ v 114 := h.g18.c4091
theorem i4093 (v : Nat → Prop) (h : Inputs v) : ¬ v 618 ∨ v 121 := h.g18.c4093
theorem i4095 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ v 128 := h.g18.c4095
theorem i4096 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ v 463 := h.g18.c4096
theorem i4097 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 ∨ v 135 := h.g18.c4097
theorem i4098 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 ∨ v 464 := h.g18.c4098
theorem i4099 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 114 := h.g18.c4099
theorem i4107 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ v 121 := h.g18.c4107
theorem i4109 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 82 ∨ v 29 := h.g18.c4109
theorem i4110 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 118 ∨ v 30 := h.g18.c4110
theorem i4111 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 119 ∨ v 31 := h.g18.c4111
theorem i4112 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 120 ∨ v 32 := h.g18.c4112
theorem i4114 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 123 ∨ v 35 := h.g18.c4114
theorem i4115 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 128 := h.g18.c4115
theorem i4116 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 93 := h.g18.c4116
theorem i4117 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 89 ∨ v 29 := h.g18.c4117
theorem i4118 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 125 ∨ v 30 := h.g18.c4118
theorem i4119 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 126 ∨ v 31 := h.g18.c4119
theorem i4120 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 127 ∨ v 32 := h.g18.c4120
theorem i4121 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 129 ∨ v 34 := h.g18.c4121
theorem i4122 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 130 ∨ v 35 := h.g18.c4122
theorem i4123 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ v 135 := h.g18.c4123
theorem i4124 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ ¬ v 100 := h.g18.c4124
theorem i4125 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ ¬ v 96 ∨ v 29 := h.g18.c4125
theorem i4126 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ ¬ v 132 ∨ v 30 := h.g18.c4126
theorem i4127 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ ¬ v 133 ∨ v 31 := h.g18.c4127
theorem i4128 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ ¬ v 134 ∨ v 32 := h.g18.c4128
theorem i4130 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ ¬ v 137 ∨ v 35 := h.g18.c4130
theorem i4131 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ v 403 := h.g18.c4131
theorem i4133 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 379 ∨ v 29 := h.g18.c4133
theorem i4134 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 385 ∨ v 30 := h.g18.c4134
theorem i4135 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 391 ∨ v 31 := h.g18.c4135
theorem i4136 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 397 ∨ v 32 := h.g18.c4136
theorem i4137 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 409 ∨ v 34 := h.g18.c4137
theorem i4138 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ ¬ v 415 ∨ v 35 := h.g18.c4138
theorem i4139 (v : Nat → Prop) (h : Inputs v) : ¬ v 621 ∨ v 114 := h.g18.c4139
theorem i4148 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ v 121 := h.g18.c4148
theorem i4149 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 82 := h.g18.c4149
theorem i4157 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ v 128 := h.g18.c4157
theorem i4158 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 89 := h.g18.c4158
theorem i4159 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 64 ∨ v 1 := h.g18.c4159
theorem i4160 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 90 ∨ v 3 := h.g18.c4160
theorem i4161 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 91 ∨ v 15 := h.g18.c4161
theorem i4162 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 92 ∨ v 22 := h.g18.c4162
theorem i4163 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 93 ∨ v 29 := h.g18.c4163
theorem i4165 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 95 ∨ v 43 := h.g18.c4165
theorem i4166 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ v 135 := h.g18.c4166
theorem i4167 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 96 := h.g18.c4167
theorem i4168 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 65 ∨ v 1 := h.g18.c4168
theorem i4169 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 97 ∨ v 3 := h.g18.c4169
theorem i4170 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 98 ∨ v 15 := h.g18.c4170
theorem i4171 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 99 ∨ v 22 := h.g18.c4171
theorem i4172 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 100 ∨ v 29 := h.g18.c4172
theorem i4174 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 102 ∨ v 43 := h.g18.c4174
theorem i4175 (v : Nat → Prop) (h : Inputs v) : ¬ v 625 ∨ v 403 := h.g18.c4175
theorem i4176 (v : Nat → Prop) (h : Inputs v) : ¬ v 625 ∨ ¬ v 379 := h.g18.c4176
theorem i4183 (v : Nat → Prop) (h : Inputs v) : ¬ v 625 ∨ ¬ v 56 ∨ v 43 := h.g19.c4183
theorem i4184 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 621 ∨ v 622 ∨ v 623 ∨ v 624 ∨ v 625 := h.g19.c4184
theorem i4185 (v : Nat → Prop) (h : Inputs v) : ¬ v 626 ∨ v 114 := h.g19.c4185
theorem i4194 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ v 121 := h.g19.c4194
theorem i4195 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 118 := h.g19.c4195
theorem i4203 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ v 128 := h.g19.c4203
theorem i4204 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 125 := h.g19.c4204
theorem i4206 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 90 ∨ v 4 := h.g19.c4206
theorem i4207 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 91 ∨ v 16 := h.g19.c4207
theorem i4209 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 93 ∨ v 30 := h.g19.c4209
theorem i4212 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ v 135 := h.g19.c4212
theorem i4213 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 132 := h.g19.c4213
theorem i4215 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 97 ∨ v 4 := h.g19.c4215
theorem i4217 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 99 ∨ v 23 := h.g19.c4217
theorem i4218 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 100 ∨ v 30 := h.g19.c4218
theorem i4221 (v : Nat → Prop) (h : Inputs v) : ¬ v 630 ∨ v 403 := h.g19.c4221
theorem i4222 (v : Nat → Prop) (h : Inputs v) : ¬ v 630 ∨ ¬ v 385 := h.g19.c4222
theorem i4229 (v : Nat → Prop) (h : Inputs v) : ¬ v 630 ∨ ¬ v 56 ∨ v 44 := h.g19.c4229
theorem i4230 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 626 ∨ v 627 ∨ v 628 ∨ v 629 ∨ v 630 := h.g19.c4230
theorem i4231 (v : Nat → Prop) (h : Inputs v) : ¬ v 631 ∨ v 114 := h.g19.c4231
theorem i4241 (v : Nat → Prop) (h : Inputs v) : ¬ v 632 ∨ ¬ v 119 := h.g19.c4241
theorem i4249 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ v 128 := h.g19.c4249
theorem i4250 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 126 := h.g19.c4250
theorem i4251 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 64 ∨ v 5 := h.g19.c4251
theorem i4252 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 90 ∨ v 6 := h.g19.c4252
theorem i4253 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 91 ∨ v 17 := h.g19.c4253
theorem i4255 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 93 ∨ v 31 := h.g19.c4255
theorem i4257 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 95 ∨ v 45 := h.g19.c4257
theorem i4258 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ v 135 := h.g19.c4258
theorem i4259 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 133 := h.g19.c4259
theorem i4262 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 98 ∨ v 17 := h.g19.c4262
theorem i4264 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 100 ∨ v 31 := h.g19.c4264
theorem i4267 (v : Nat → Prop) (h : Inputs v) : ¬ v 635 ∨ v 403 := h.g19.c4267
theorem i4268 (v : Nat → Prop) (h : Inputs v) : ¬ v 635 ∨ ¬ v 391 := h.g19.c4268
theorem i4275 (v : Nat → Prop) (h : Inputs v) : ¬ v 635 ∨ ¬ v 56 ∨ v 45 := h.g19.c4275
theorem i4276 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 631 ∨ v 632 ∨ v 633 ∨ v 634 ∨ v 635 := h.g19.c4276
theorem i4277 (v : Nat → Prop) (h : Inputs v) : ¬ v 636 ∨ v 114 := h.g19.c4277
theorem i4286 (v : Nat → Prop) (h : Inputs v) : ¬ v 637 ∨ v 121 := h.g19.c4286
theorem i4287 (v : Nat → Prop) (h : Inputs v) : ¬ v 637 ∨ ¬ v 120 := h.g19.c4287
theorem i4295 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ v 128 := h.g19.c4295
theorem i4296 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 127 := h.g19.c4296
theorem i4297 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 64 ∨ v 7 := h.g19.c4297
theorem i4298 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 90 ∨ v 8 := h.g19.c4298
theorem i4300 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 92 ∨ v 25 := h.g19.c4300
theorem i4301 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 93 ∨ v 32 := h.g19.c4301
theorem i4303 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 95 ∨ v 46 := h.g19.c4303
theorem i4304 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ v 135 := h.g19.c4304
theorem i4305 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ ¬ v 134 := h.g19.c4305
theorem i4309 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ ¬ v 99 ∨ v 25 := h.g19.c4309
theorem i4310 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ ¬ v 100 ∨ v 32 := h.g19.c4310
theorem i4313 (v : Nat → Prop) (h : Inputs v) : ¬ v 640 ∨ v 403 := h.g19.c4313
theorem i4314 (v : Nat → Prop) (h : Inputs v) : ¬ v 640 ∨ ¬ v 397 := h.g19.c4314
theorem i4321 (v : Nat → Prop) (h : Inputs v) : ¬ v 640 ∨ ¬ v 56 ∨ v 46 := h.g19.c4321
theorem i4322 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 636 ∨ v 637 ∨ v 638 ∨ v 639 ∨ v 640 := h.g19.c4322
theorem i4323 (v : Nat → Prop) (h : Inputs v) : ¬ v 641 ∨ v 114 := h.g19.c4323
theorem i4333 (v : Nat → Prop) (h : Inputs v) : ¬ v 642 ∨ ¬ v 122 := h.g19.c4333
theorem i4341 (v : Nat → Prop) (h : Inputs v) : ¬ v 643 ∨ v 128 := h.g19.c4341
theorem i4345 (v : Nat → Prop) (h : Inputs v) : ¬ v 643 ∨ ¬ v 91 ∨ v 20 := h.g19.c4345
theorem i4350 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ v 135 := h.g19.c4350
theorem i4351 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ ¬ v 136 := h.g19.c4351
theorem i4359 (v : Nat → Prop) (h : Inputs v) : ¬ v 645 ∨ v 403 := h.g19.c4359
theorem i4360 (v : Nat → Prop) (h : Inputs v) : ¬ v 645 ∨ ¬ v 409 := h.g19.c4360
theorem i4367 (v : Nat → Prop) (h : Inputs v) : ¬ v 645 ∨ ¬ v 56 ∨ v 48 := h.g19.c4367
theorem i4368 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 641 ∨ v 642 ∨ v 643 ∨ v 644 ∨ v 645 := h.g19.c4368
theorem i4369 (v : Nat → Prop) (h : Inputs v) : ¬ v 646 ∨ v 114 := h.g19.c4369
theorem i4378 (v : Nat → Prop) (h : Inputs v) : ¬ v 647 ∨ v 121 := h.g19.c4378
theorem i4379 (v : Nat → Prop) (h : Inputs v) : ¬ v 647 ∨ ¬ v 123 := h.g19.c4379
theorem i4387 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ v 128 := h.g19.c4387
theorem i4388 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ ¬ v 130 := h.g19.c4388
theorem i4389 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ ¬ v 64 ∨ v 13 := h.g19.c4389
theorem i4392 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ ¬ v 92 ∨ v 28 := h.g19.c4392
theorem i4395 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ ¬ v 95 ∨ v 49 := h.g19.c4395
theorem i4396 (v : Nat → Prop) (h : Inputs v) : ¬ v 649 ∨ v 135 := h.g19.c4396
theorem i4397 (v : Nat → Prop) (h : Inputs v) : ¬ v 649 ∨ ¬ v 137 := h.g19.c4397
theorem i4405 (v : Nat → Prop) (h : Inputs v) : ¬ v 650 ∨ v 403 := h.g19.c4405
theorem i4406 (v : Nat → Prop) (h : Inputs v) : ¬ v 650 ∨ ¬ v 415 := h.g19.c4406
theorem i4413 (v : Nat → Prop) (h : Inputs v) : ¬ v 650 ∨ ¬ v 56 ∨ v 49 := h.g19.c4413
theorem i4414 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 646 ∨ v 647 ∨ v 648 ∨ v 649 ∨ v 650 := h.g19.c4414
theorem i4415 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 := h.g19.c4415
theorem i4416 (v : Nat → Prop) (h : Inputs v) : v 651 ∨ v 652 ∨ v 653 ∨ v 654 ∨ v 655 := h.g19.c4416
theorem i4417 (v : Nat → Prop) (h : Inputs v) : v 656 ∨ v 657 ∨ v 658 ∨ v 659 := h.g20.c4417
theorem i4418 (v : Nat → Prop) (h : Inputs v) : ¬ v 656 ∨ v 115 := h.g20.c4418
theorem i4420 (v : Nat → Prop) (h : Inputs v) : ¬ v 657 ∨ v 122 := h.g20.c4420
theorem i4422 (v : Nat → Prop) (h : Inputs v) : ¬ v 658 ∨ v 129 := h.g20.c4422
theorem i4423 (v : Nat → Prop) (h : Inputs v) : ¬ v 658 ∨ v 463 := h.g20.c4423
theorem i4424 (v : Nat → Prop) (h : Inputs v) : ¬ v 659 ∨ v 136 := h.g20.c4424
theorem i4425 (v : Nat → Prop) (h : Inputs v) : ¬ v 659 ∨ v 464 := h.g20.c4425
theorem i4426 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ v 115 := h.g20.c4426
theorem i4434 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ v 122 := h.g20.c4434
theorem i4436 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 82 ∨ v 36 := h.g20.c4436
theorem i4437 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 118 ∨ v 37 := h.g20.c4437
theorem i4438 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 119 ∨ v 38 := h.g20.c4438
theorem i4439 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 120 ∨ v 39 := h.g20.c4439
theorem i4441 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 123 ∨ v 42 := h.g20.c4441
theorem i4442 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ v 129 := h.g20.c4442
theorem i4444 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 89 ∨ v 36 := h.g20.c4444
theorem i4446 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 126 ∨ v 38 := h.g20.c4446
theorem i4449 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 130 ∨ v 42 := h.g20.c4449
theorem i4450 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ v 136 := h.g20.c4450
theorem i4451 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 101 := h.g20.c4451
theorem i4452 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 96 ∨ v 36 := h.g20.c4452
theorem i4455 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 134 ∨ v 39 := h.g20.c4455
theorem i4457 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 137 ∨ v 42 := h.g20.c4457
theorem i4458 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ v 409 := h.g20.c4458
theorem i4460 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ ¬ v 379 ∨ v 36 := h.g20.c4460
theorem i4461 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ ¬ v 385 ∨ v 37 := h.g20.c4461
theorem i4462 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ ¬ v 391 ∨ v 38 := h.g20.c4462
theorem i4463 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ ¬ v 397 ∨ v 39 := h.g20.c4463
theorem i4465 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ ¬ v 415 ∨ v 42 := h.g20.c4465
theorem i4466 (v : Nat → Prop) (h : Inputs v) : ¬ v 660 ∨ v 115 := h.g20.c4466
theorem i4475 (v : Nat → Prop) (h : Inputs v) : ¬ v 661 ∨ v 122 := h.g20.c4475
theorem i4476 (v : Nat → Prop) (h : Inputs v) : ¬ v 661 ∨ ¬ v 82 := h.g20.c4476
theorem i4484 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ v 129 := h.g20.c4484
theorem i4485 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 89 := h.g20.c4485
theorem i4486 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 64 ∨ v 1 := h.g20.c4486
theorem i4488 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 91 ∨ v 15 := h.g20.c4488
theorem i4490 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 93 ∨ v 29 := h.g20.c4490
theorem i4492 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 95 ∨ v 43 := h.g20.c4492
theorem i4493 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ v 136 := h.g20.c4493
theorem i4494 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 96 := h.g20.c4494
theorem i4495 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 65 ∨ v 1 := h.g20.c4495
theorem i4498 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 99 ∨ v 22 := h.g20.c4498
theorem i4499 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 100 ∨ v 29 := h.g20.c4499
theorem i4501 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 102 ∨ v 43 := h.g20.c4501
theorem i4502 (v : Nat → Prop) (h : Inputs v) : ¬ v 664 ∨ v 409 := h.g20.c4502
theorem i4503 (v : Nat → Prop) (h : Inputs v) : ¬ v 664 ∨ ¬ v 379 := h.g20.c4503
theorem i4510 (v : Nat → Prop) (h : Inputs v) : ¬ v 664 ∨ ¬ v 56 ∨ v 43 := h.g20.c4510
theorem i4511 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 660 ∨ v 661 ∨ v 662 ∨ v 663 ∨ v 664 := h.g20.c4511
theorem i4512 (v : Nat → Prop) (h : Inputs v) : ¬ v 665 ∨ v 115 := h.g20.c4512
theorem i4522 (v : Nat → Prop) (h : Inputs v) : ¬ v 666 ∨ ¬ v 118 := h.g20.c4522
theorem i4530 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ v 129 := h.g20.c4530
theorem i4535 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ ¬ v 92 ∨ v 23 := h.g20.c4535
theorem i4539 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ v 136 := h.g20.c4539
theorem i4548 (v : Nat → Prop) (h : Inputs v) : ¬ v 669 ∨ v 409 := h.g20.c4548
theorem i4549 (v : Nat → Prop) (h : Inputs v) : ¬ v 669 ∨ ¬ v 385 := h.g20.c4549
theorem i4557 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 665 ∨ v 666 ∨ v 667 ∨ v 668 ∨ v 669 := h.g20.c4557
theorem i4558 (v : Nat → Prop) (h : Inputs v) : ¬ v 670 ∨ v 115 := h.g20.c4558
theorem i4567 (v : Nat → Prop) (h : Inputs v) : ¬ v 671 ∨ v 122 := h.g20.c4567
theorem i4568 (v : Nat → Prop) (h : Inputs v) : ¬ v 671 ∨ ¬ v 119 := h.g20.c4568
theorem i4576 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ v 129 := h.g20.c4576
theorem i4577 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 126 := h.g20.c4577
theorem i4579 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 90 ∨ v 6 := h.g20.c4579
theorem i4580 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 91 ∨ v 17 := h.g20.c4580
theorem i4582 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 93 ∨ v 31 := h.g20.c4582
theorem i4584 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 95 ∨ v 45 := h.g20.c4584
theorem i4585 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ v 136 := h.g20.c4585
theorem i4586 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 133 := h.g20.c4586
theorem i4589 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 98 ∨ v 17 := h.g20.c4589
theorem i4591 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 100 ∨ v 31 := h.g20.c4591
theorem i4594 (v : Nat → Prop) (h : Inputs v) : ¬ v 674 ∨ v 409 := h.g20.c4594
theorem i4595 (v : Nat → Prop) (h : Inputs v) : ¬ v 674 ∨ ¬ v 391 := h.g20.c4595
theorem i4602 (v : Nat → Prop) (h : Inputs v) : ¬ v 674 ∨ ¬ v 56 ∨ v 45 := h.g20.c4602
theorem i4603 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 670 ∨ v 671 ∨ v 672 ∨ v 673 ∨ v 674 := h.g20.c4603
theorem i4604 (v : Nat → Prop) (h : Inputs v) : ¬ v 675 ∨ v 115 := h.g20.c4604
theorem i4613 (v : Nat → Prop) (h : Inputs v) : ¬ v 676 ∨ v 122 := h.g20.c4613
theorem i4614 (v : Nat → Prop) (h : Inputs v) : ¬ v 676 ∨ ¬ v 120 := h.g20.c4614
theorem i4622 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ v 129 := h.g20.c4622
theorem i4623 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 127 := h.g20.c4623
theorem i4625 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 90 ∨ v 8 := h.g20.c4625
theorem i4626 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 91 ∨ v 18 := h.g20.c4626
theorem i4627 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 92 ∨ v 25 := h.g21.c4627
theorem i4630 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 95 ∨ v 46 := h.g21.c4630
theorem i4631 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ v 136 := h.g21.c4631
theorem i4632 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 134 := h.g21.c4632
theorem i4636 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 99 ∨ v 25 := h.g21.c4636
theorem i4638 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 101 ∨ v 39 := h.g21.c4638
theorem i4639 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 102 ∨ v 46 := h.g21.c4639
theorem i4640 (v : Nat → Prop) (h : Inputs v) : ¬ v 679 ∨ v 409 := h.g21.c4640
theorem i4641 (v : Nat → Prop) (h : Inputs v) : ¬ v 679 ∨ ¬ v 397 := h.g21.c4641
theorem i4648 (v : Nat → Prop) (h : Inputs v) : ¬ v 679 ∨ ¬ v 56 ∨ v 46 := h.g21.c4648
theorem i4649 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 675 ∨ v 676 ∨ v 677 ∨ v 678 ∨ v 679 := h.g21.c4649
theorem i4650 (v : Nat → Prop) (h : Inputs v) : ¬ v 680 ∨ v 115 := h.g21.c4650
theorem i4660 (v : Nat → Prop) (h : Inputs v) : ¬ v 681 ∨ ¬ v 121 := h.g21.c4660
theorem i4668 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ v 129 := h.g21.c4668
theorem i4669 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 128 := h.g21.c4669
theorem i4672 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 91 ∨ v 19 := h.g21.c4672
theorem i4674 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 93 ∨ v 33 := h.g21.c4674
theorem i4676 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 95 ∨ v 47 := h.g21.c4676
theorem i4677 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ v 136 := h.g21.c4677
theorem i4683 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ ¬ v 100 ∨ v 33 := h.g21.c4683
theorem i4686 (v : Nat → Prop) (h : Inputs v) : ¬ v 684 ∨ v 409 := h.g21.c4686
theorem i4687 (v : Nat → Prop) (h : Inputs v) : ¬ v 684 ∨ ¬ v 403 := h.g21.c4687
theorem i4694 (v : Nat → Prop) (h : Inputs v) : ¬ v 684 ∨ ¬ v 56 ∨ v 47 := h.g21.c4694
theorem i4695 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 680 ∨ v 681 ∨ v 682 ∨ v 683 ∨ v 684 := h.g21.c4695
theorem i4696 (v : Nat → Prop) (h : Inputs v) : ¬ v 685 ∨ v 115 := h.g21.c4696
theorem i4705 (v : Nat → Prop) (h : Inputs v) : ¬ v 686 ∨ v 122 := h.g21.c4705
theorem i4706 (v : Nat → Prop) (h : Inputs v) : ¬ v 686 ∨ ¬ v 123 := h.g21.c4706
theorem i4714 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ v 129 := h.g21.c4714
theorem i4715 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 130 := h.g21.c4715
theorem i4722 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 95 ∨ v 49 := h.g21.c4722
theorem i4723 (v : Nat → Prop) (h : Inputs v) : ¬ v 688 ∨ v 136 := h.g21.c4723
theorem i4724 (v : Nat → Prop) (h : Inputs v) : ¬ v 688 ∨ ¬ v 137 := h.g21.c4724
theorem i4732 (v : Nat → Prop) (h : Inputs v) : ¬ v 689 ∨ v 409 := h.g21.c4732
theorem i4733 (v : Nat → Prop) (h : Inputs v) : ¬ v 689 ∨ ¬ v 415 := h.g21.c4733
theorem i4741 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 685 ∨ v 686 ∨ v 687 ∨ v 688 ∨ v 689 := h.g21.c4741
theorem i4742 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 := h.g21.c4742
theorem i4744 (v : Nat → Prop) (h : Inputs v) : v 695 ∨ v 696 ∨ v 697 ∨ v 698 := h.g21.c4744
theorem i4745 (v : Nat → Prop) (h : Inputs v) : ¬ v 695 ∨ v 116 := h.g21.c4745
theorem i4747 (v : Nat → Prop) (h : Inputs v) : ¬ v 696 ∨ v 123 := h.g21.c4747
theorem i4749 (v : Nat → Prop) (h : Inputs v) : ¬ v 697 ∨ v 130 := h.g21.c4749
theorem i4750 (v : Nat → Prop) (h : Inputs v) : ¬ v 697 ∨ v 463 := h.g21.c4750
theorem i4751 (v : Nat → Prop) (h : Inputs v) : ¬ v 698 ∨ v 137 := h.g21.c4751
theorem i4752 (v : Nat → Prop) (h : Inputs v) : ¬ v 698 ∨ v 464 := h.g21.c4752
theorem i4761 (v : Nat → Prop) (h : Inputs v) : ¬ v 734 ∨ ¬ v 106 ∨ v 22 := h.g21.c4761
theorem i4762 (v : Nat → Prop) (h : Inputs v) : ¬ v 734 ∨ ¬ v 107 ∨ v 29 := h.g21.c4762
theorem i4763 (v : Nat → Prop) (h : Inputs v) : ¬ v 734 ∨ ¬ v 108 ∨ v 36 := h.g21.c4763
theorem i4765 (v : Nat → Prop) (h : Inputs v) : ¬ v 735 ∨ v 116 := h.g21.c4765
theorem i4774 (v : Nat → Prop) (h : Inputs v) : ¬ v 736 ∨ v 123 := h.g21.c4774
theorem i4775 (v : Nat → Prop) (h : Inputs v) : ¬ v 736 ∨ ¬ v 82 := h.g21.c4775
theorem i4783 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ v 130 := h.g21.c4783
theorem i4784 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ ¬ v 89 := h.g21.c4784
theorem i4785 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ ¬ v 64 ∨ v 1 := h.g21.c4785
theorem i4786 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ ¬ v 90 ∨ v 3 := h.g21.c4786
theorem i4788 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ ¬ v 92 ∨ v 22 := h.g21.c4788
theorem i4789 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ ¬ v 93 ∨ v 29 := h.g21.c4789
theorem i4791 (v : Nat → Prop) (h : Inputs v) : ¬ v 737 ∨ ¬ v 95 ∨ v 43 := h.g21.c4791
theorem i4792 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ v 137 := h.g21.c4792
theorem i4793 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 96 := h.g21.c4793
theorem i4794 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 65 ∨ v 1 := h.g21.c4794
theorem i4795 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 97 ∨ v 3 := h.g21.c4795
theorem i4796 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 98 ∨ v 15 := h.g21.c4796
theorem i4797 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 99 ∨ v 22 := h.g21.c4797
theorem i4798 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 100 ∨ v 29 := h.g21.c4798
theorem i4800 (v : Nat → Prop) (h : Inputs v) : ¬ v 738 ∨ ¬ v 102 ∨ v 43 := h.g21.c4800
theorem i4801 (v : Nat → Prop) (h : Inputs v) : ¬ v 739 ∨ v 415 := h.g21.c4801
theorem i4802 (v : Nat → Prop) (h : Inputs v) : ¬ v 739 ∨ ¬ v 379 := h.g21.c4802
theorem i4809 (v : Nat → Prop) (h : Inputs v) : ¬ v 739 ∨ ¬ v 56 ∨ v 43 := h.g21.c4809
theorem i4810 (v : Nat → Prop) (h : Inputs v) : v 734 ∨ v 735 ∨ v 736 ∨ v 737 ∨ v 738 ∨ v 739 := h.g21.c4810
theorem i4815 (v : Nat → Prop) (h : Inputs v) : ¬ v 740 ∨ ¬ v 107 ∨ v 30 := h.g21.c4815
theorem i4816 (v : Nat → Prop) (h : Inputs v) : ¬ v 740 ∨ ¬ v 108 ∨ v 37 := h.g21.c4816
theorem i4818 (v : Nat → Prop) (h : Inputs v) : ¬ v 741 ∨ v 116 := h.g21.c4818
theorem i4827 (v : Nat → Prop) (h : Inputs v) : ¬ v 742 ∨ v 123 := h.g21.c4827
theorem i4828 (v : Nat → Prop) (h : Inputs v) : ¬ v 742 ∨ ¬ v 118 := h.g21.c4828
theorem i4836 (v : Nat → Prop) (h : Inputs v) : ¬ v 743 ∨ v 130 := h.g21.c4836
theorem i4839 (v : Nat → Prop) (h : Inputs v) : ¬ v 743 ∨ ¬ v 90 ∨ v 4 := h.g21.c4839
theorem i4844 (v : Nat → Prop) (h : Inputs v) : ¬ v 743 ∨ ¬ v 95 ∨ v 44 := h.g21.c4844
theorem i4845 (v : Nat → Prop) (h : Inputs v) : ¬ v 744 ∨ v 137 := h.g21.c4845
theorem i4846 (v : Nat → Prop) (h : Inputs v) : ¬ v 744 ∨ ¬ v 132 := h.g21.c4846
theorem i4848 (v : Nat → Prop) (h : Inputs v) : ¬ v 744 ∨ ¬ v 97 ∨ v 4 := h.g21.c4848
theorem i4851 (v : Nat → Prop) (h : Inputs v) : ¬ v 744 ∨ ¬ v 100 ∨ v 30 := h.g21.c4851
theorem i4854 (v : Nat → Prop) (h : Inputs v) : ¬ v 745 ∨ v 415 := h.g22.c4854
theorem i4855 (v : Nat → Prop) (h : Inputs v) : ¬ v 745 ∨ ¬ v 385 := h.g22.c4855
theorem i4862 (v : Nat → Prop) (h : Inputs v) : ¬ v 745 ∨ ¬ v 56 ∨ v 44 := h.g22.c4862
theorem i4863 (v : Nat → Prop) (h : Inputs v) : v 740 ∨ v 741 ∨ v 742 ∨ v 743 ∨ v 744 ∨ v 745 := h.g22.c4863
theorem i4867 (v : Nat → Prop) (h : Inputs v) : ¬ v 746 ∨ ¬ v 106 ∨ v 24 := h.g22.c4867
theorem i4868 (v : Nat → Prop) (h : Inputs v) : ¬ v 746 ∨ ¬ v 107 ∨ v 31 := h.g22.c4868
theorem i4869 (v : Nat → Prop) (h : Inputs v) : ¬ v 746 ∨ ¬ v 108 ∨ v 38 := h.g22.c4869
theorem i4870 (v : Nat → Prop) (h : Inputs v) : ¬ v 746 ∨ ¬ v 109 ∨ v 45 := h.g22.c4870
theorem i4871 (v : Nat → Prop) (h : Inputs v) : ¬ v 747 ∨ v 116 := h.g22.c4871
theorem i4880 (v : Nat → Prop) (h : Inputs v) : ¬ v 748 ∨ v 123 := h.g22.c4880
theorem i4881 (v : Nat → Prop) (h : Inputs v) : ¬ v 748 ∨ ¬ v 119 := h.g22.c4881
theorem i4889 (v : Nat → Prop) (h : Inputs v) : ¬ v 749 ∨ v 130 := h.g22.c4889
theorem i4890 (v : Nat → Prop) (h : Inputs v) : ¬ v 749 ∨ ¬ v 126 := h.g22.c4890
theorem i4893 (v : Nat → Prop) (h : Inputs v) : ¬ v 749 ∨ ¬ v 91 ∨ v 17 := h.g22.c4893
theorem i4894 (v : Nat → Prop) (h : Inputs v) : ¬ v 749 ∨ ¬ v 92 ∨ v 24 := h.g22.c4894
theorem i4895 (v : Nat → Prop) (h : Inputs v) : ¬ v 749 ∨ ¬ v 93 ∨ v 31 := h.g22.c4895
theorem i4898 (v : Nat → Prop) (h : Inputs v) : ¬ v 750 ∨ v 137 := h.g22.c4898
theorem i4899 (v : Nat → Prop) (h : Inputs v) : ¬ v 750 ∨ ¬ v 133 := h.g22.c4899
theorem i4902 (v : Nat → Prop) (h : Inputs v) : ¬ v 750 ∨ ¬ v 98 ∨ v 17 := h.g22.c4902
theorem i4903 (v : Nat → Prop) (h : Inputs v) : ¬ v 750 ∨ ¬ v 99 ∨ v 24 := h.g22.c4903
theorem i4904 (v : Nat → Prop) (h : Inputs v) : ¬ v 750 ∨ ¬ v 100 ∨ v 31 := h.g22.c4904
theorem i4907 (v : Nat → Prop) (h : Inputs v) : ¬ v 751 ∨ v 415 := h.g22.c4907
theorem i4908 (v : Nat → Prop) (h : Inputs v) : ¬ v 751 ∨ ¬ v 391 := h.g22.c4908
theorem i4915 (v : Nat → Prop) (h : Inputs v) : ¬ v 751 ∨ ¬ v 56 ∨ v 45 := h.g22.c4915
theorem i4916 (v : Nat → Prop) (h : Inputs v) : v 746 ∨ v 747 ∨ v 748 ∨ v 749 ∨ v 750 ∨ v 751 := h.g22.c4916
theorem i4920 (v : Nat → Prop) (h : Inputs v) : ¬ v 752 ∨ ¬ v 106 ∨ v 25 := h.g22.c4920
theorem i4921 (v : Nat → Prop) (h : Inputs v) : ¬ v 752 ∨ ¬ v 107 ∨ v 32 := h.g22.c4921
theorem i4922 (v : Nat → Prop) (h : Inputs v) : ¬ v 752 ∨ ¬ v 108 ∨ v 39 := h.g22.c4922
theorem i4923 (v : Nat → Prop) (h : Inputs v) : ¬ v 752 ∨ ¬ v 109 ∨ v 46 := h.g22.c4923
theorem i4924 (v : Nat → Prop) (h : Inputs v) : ¬ v 753 ∨ v 116 := h.g22.c4924
theorem i4933 (v : Nat → Prop) (h : Inputs v) : ¬ v 754 ∨ v 123 := h.g22.c4933
theorem i4934 (v : Nat → Prop) (h : Inputs v) : ¬ v 754 ∨ ¬ v 120 := h.g22.c4934
theorem i4942 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ v 130 := h.g22.c4942
theorem i4943 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ ¬ v 127 := h.g22.c4943
theorem i4944 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ ¬ v 64 ∨ v 7 := h.g22.c4944
theorem i4945 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ ¬ v 90 ∨ v 8 := h.g22.c4945
theorem i4946 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ ¬ v 91 ∨ v 18 := h.g22.c4946
theorem i4947 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ ¬ v 92 ∨ v 25 := h.g22.c4947
theorem i4950 (v : Nat → Prop) (h : Inputs v) : ¬ v 755 ∨ ¬ v 95 ∨ v 46 := h.g22.c4950
theorem i4951 (v : Nat → Prop) (h : Inputs v) : ¬ v 756 ∨ v 137 := h.g22.c4951
theorem i4952 (v : Nat → Prop) (h : Inputs v) : ¬ v 756 ∨ ¬ v 134 := h.g22.c4952
theorem i4955 (v : Nat → Prop) (h : Inputs v) : ¬ v 756 ∨ ¬ v 98 ∨ v 18 := h.g22.c4955
theorem i4956 (v : Nat → Prop) (h : Inputs v) : ¬ v 756 ∨ ¬ v 99 ∨ v 25 := h.g22.c4956
theorem i4957 (v : Nat → Prop) (h : Inputs v) : ¬ v 756 ∨ ¬ v 100 ∨ v 32 := h.g22.c4957
theorem i4960 (v : Nat → Prop) (h : Inputs v) : ¬ v 757 ∨ v 415 := h.g22.c4960
theorem i4961 (v : Nat → Prop) (h : Inputs v) : ¬ v 757 ∨ ¬ v 397 := h.g22.c4961
theorem i4968 (v : Nat → Prop) (h : Inputs v) : ¬ v 757 ∨ ¬ v 56 ∨ v 46 := h.g22.c4968
theorem i4969 (v : Nat → Prop) (h : Inputs v) : v 752 ∨ v 753 ∨ v 754 ∨ v 755 ∨ v 756 ∨ v 757 := h.g22.c4969
theorem i4974 (v : Nat → Prop) (h : Inputs v) : ¬ v 758 ∨ ¬ v 107 ∨ v 33 := h.g22.c4974
theorem i4975 (v : Nat → Prop) (h : Inputs v) : ¬ v 758 ∨ ¬ v 108 ∨ v 40 := h.g22.c4975
theorem i4976 (v : Nat → Prop) (h : Inputs v) : ¬ v 758 ∨ ¬ v 109 ∨ v 47 := h.g22.c4976
theorem i4977 (v : Nat → Prop) (h : Inputs v) : ¬ v 759 ∨ v 116 := h.g22.c4977
theorem i4986 (v : Nat → Prop) (h : Inputs v) : ¬ v 760 ∨ v 123 := h.g22.c4986
theorem i4987 (v : Nat → Prop) (h : Inputs v) : ¬ v 760 ∨ ¬ v 121 := h.g22.c4987
theorem i4995 (v : Nat → Prop) (h : Inputs v) : ¬ v 761 ∨ v 130 := h.g22.c4995
theorem i4996 (v : Nat → Prop) (h : Inputs v) : ¬ v 761 ∨ ¬ v 128 := h.g22.c4996
theorem i4997 (v : Nat → Prop) (h : Inputs v) : ¬ v 761 ∨ ¬ v 64 ∨ v 9 := h.g22.c4997
theorem i4998 (v : Nat → Prop) (h : Inputs v) : ¬ v 761 ∨ ¬ v 90 ∨ v 10 := h.g22.c4998
theorem i5001 (v : Nat → Prop) (h : Inputs v) : ¬ v 761 ∨ ¬ v 93 ∨ v 33 := h.g22.c5001
theorem i5004 (v : Nat → Prop) (h : Inputs v) : ¬ v 762 ∨ v 137 := h.g22.c5004
theorem i5005 (v : Nat → Prop) (h : Inputs v) : ¬ v 762 ∨ ¬ v 135 := h.g22.c5005
theorem i5008 (v : Nat → Prop) (h : Inputs v) : ¬ v 762 ∨ ¬ v 98 ∨ v 19 := h.g22.c5008
theorem i5010 (v : Nat → Prop) (h : Inputs v) : ¬ v 762 ∨ ¬ v 100 ∨ v 33 := h.g22.c5010
theorem i5012 (v : Nat → Prop) (h : Inputs v) : ¬ v 762 ∨ ¬ v 102 ∨ v 47 := h.g22.c5012
theorem i5013 (v : Nat → Prop) (h : Inputs v) : ¬ v 763 ∨ v 415 := h.g22.c5013
theorem i5014 (v : Nat → Prop) (h : Inputs v) : ¬ v 763 ∨ ¬ v 403 := h.g22.c5014
theorem i5021 (v : Nat → Prop) (h : Inputs v) : ¬ v 763 ∨ ¬ v 56 ∨ v 47 := h.g22.c5021
theorem i5022 (v : Nat → Prop) (h : Inputs v) : v 758 ∨ v 759 ∨ v 760 ∨ v 761 ∨ v 762 ∨ v 763 := h.g22.c5022
theorem i5028 (v : Nat → Prop) (h : Inputs v) : ¬ v 764 ∨ ¬ v 108 ∨ v 41 := h.g22.c5028
theorem i5030 (v : Nat → Prop) (h : Inputs v) : ¬ v 765 ∨ v 116 := h.g22.c5030
theorem i5039 (v : Nat → Prop) (h : Inputs v) : ¬ v 766 ∨ v 123 := h.g22.c5039
theorem i5040 (v : Nat → Prop) (h : Inputs v) : ¬ v 766 ∨ ¬ v 122 := h.g22.c5040
theorem i5048 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ v 130 := h.g22.c5048
theorem i5049 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ ¬ v 129 := h.g22.c5049
theorem i5050 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ ¬ v 64 ∨ v 11 := h.g22.c5050
theorem i5051 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ ¬ v 90 ∨ v 12 := h.g22.c5051
theorem i5052 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ ¬ v 91 ∨ v 20 := h.g22.c5052
theorem i5055 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ ¬ v 94 ∨ v 41 := h.g22.c5055
theorem i5056 (v : Nat → Prop) (h : Inputs v) : ¬ v 767 ∨ ¬ v 95 ∨ v 48 := h.g22.c5056
theorem i5057 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ v 137 := h.g22.c5057
theorem i5058 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 136 := h.g23.c5058
theorem i5059 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 65 ∨ v 11 := h.g23.c5059
theorem i5061 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 98 ∨ v 20 := h.g23.c5061
theorem i5062 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 99 ∨ v 27 := h.g23.c5062
theorem i5063 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 100 ∨ v 34 := h.g23.c5063
theorem i5064 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 101 ∨ v 41 := h.g23.c5064
theorem i5065 (v : Nat → Prop) (h : Inputs v) : ¬ v 768 ∨ ¬ v 102 ∨ v 48 := h.g23.c5065
theorem i5066 (v : Nat → Prop) (h : Inputs v) : ¬ v 769 ∨ v 415 := h.g23.c5066
theorem i5067 (v : Nat → Prop) (h : Inputs v) : ¬ v 769 ∨ ¬ v 409 := h.g23.c5067
theorem i5074 (v : Nat → Prop) (h : Inputs v) : ¬ v 769 ∨ ¬ v 56 ∨ v 48 := h.g23.c5074
theorem i5075 (v : Nat → Prop) (h : Inputs v) : v 764 ∨ v 765 ∨ v 766 ∨ v 767 ∨ v 768 ∨ v 769 := h.g23.c5075
theorem i5090 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 64 := h.g23.c5090
theorem i5091 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 90 := h.g23.c5091
theorem i5092 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 91 := h.g23.c5092
theorem i5093 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 92 := h.g23.c5093
theorem i5094 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 93 := h.g23.c5094
theorem i5095 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 94 := h.g23.c5095
theorem i5096 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 95 := h.g23.c5096
theorem i5097 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 65 := h.g23.c5097
theorem i5098 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 97 := h.g23.c5098
theorem i5099 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 98 := h.g23.c5099
theorem i5100 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 99 := h.g23.c5100
theorem i5101 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 100 := h.g23.c5101
theorem i5102 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 101 := h.g23.c5102
theorem i5103 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 102 := h.g23.c5103
theorem i5106 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 454 ∨ ¬ v 496 := h.g23.c5106
theorem i5108 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 455 ∨ ¬ v 496 := h.g23.c5108
theorem i5111 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 456 ∨ ¬ v 496 := h.g23.c5111
theorem i5113 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 170 ∨ ¬ v 456 ∨ ¬ v 498 := h.g23.c5113
theorem i5125 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 170 := h.g23.c5125
theorem i5131 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 172 ∨ ¬ v 455 ∨ ¬ v 496 := h.g23.c5131
theorem i5136 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 172 ∨ ¬ v 456 ∨ ¬ v 498 := h.g23.c5136
theorem i5137 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 170 := h.g23.c5137
theorem i5139 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 172 := h.g23.c5139
theorem i5142 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 173 ∨ ¬ v 454 ∨ ¬ v 496 := h.g23.c5142
theorem i5150 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 170 := h.g23.c5150
theorem i5152 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 172 := h.g23.c5152
theorem i5153 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 173 := h.g23.c5153
theorem i5166 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 497 ∨ ¬ v 535 := h.g23.c5166
theorem i5168 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 498 ∨ ¬ v 535 := h.g23.c5168
theorem i5171 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 209 ∨ ¬ v 499 ∨ ¬ v 535 := h.g23.c5171
theorem i5185 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 209 := h.g23.c5185
theorem i5191 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 211 ∨ ¬ v 498 ∨ ¬ v 535 := h.g23.c5191
theorem i5194 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 211 ∨ ¬ v 499 ∨ ¬ v 535 := h.g23.c5194
theorem i5196 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 211 ∨ ¬ v 499 ∨ ¬ v 537 := h.g23.c5196
theorem i5197 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 209 := h.g23.c5197
theorem i5199 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 211 := h.g23.c5199
theorem i5202 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 212 ∨ ¬ v 497 ∨ ¬ v 535 := h.g23.c5202
theorem i5207 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 212 ∨ ¬ v 499 ∨ ¬ v 535 := h.g23.c5207
theorem i5210 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 209 := h.g23.c5210
theorem i5212 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 211 := h.g23.c5212
theorem i5213 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 212 := h.g23.c5213
theorem i5245 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 248 := h.g23.c5245
theorem i5251 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 250 ∨ ¬ v 537 ∨ ¬ v 574 := h.g23.c5251
theorem i5254 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 250 ∨ ¬ v 538 ∨ ¬ v 574 := h.g23.c5254
theorem i5256 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 250 ∨ ¬ v 538 ∨ ¬ v 576 := h.g23.c5256
theorem i5257 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 248 := h.g23.c5257
theorem i5259 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 250 := h.g23.c5259
theorem i5262 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 251 ∨ ¬ v 536 ∨ ¬ v 574 := h.g23.c5262
theorem i5267 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 251 ∨ ¬ v 538 ∨ ¬ v 574 := h.g23.c5267
theorem i5268 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 251 ∨ ¬ v 538 ∨ ¬ v 575 := h.g23.c5268
theorem i5270 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 248 := h.g23.c5270
theorem i5272 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 250 := h.g23.c5272
theorem i5273 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 251 := h.g23.c5273
theorem i5305 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 287 := h.g23.c5305
theorem i5314 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 289 ∨ ¬ v 577 ∨ ¬ v 613 := h.g23.c5314
theorem i5317 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 287 := h.g23.c5317
theorem i5319 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 289 := h.g23.c5319
theorem i5328 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 290 ∨ ¬ v 577 ∨ ¬ v 614 := h.g23.c5328
theorem i5330 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 287 := h.g23.c5330
theorem i5332 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 289 := h.g23.c5332
theorem i5333 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 290 := h.g23.c5333
theorem i5336 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 575 ∨ ¬ v 613 := h.g23.c5336
theorem i5338 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 576 ∨ ¬ v 613 := h.g23.c5338
theorem i5341 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 577 ∨ ¬ v 613 := h.g23.c5341
theorem i5342 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 291 ∨ ¬ v 577 ∨ ¬ v 614 := h.g23.c5342
theorem i5365 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 326 := h.g23.c5365
theorem i5377 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 326 := h.g23.c5377
theorem i5379 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 328 := h.g23.c5379
theorem i5382 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 329 ∨ ¬ v 614 ∨ ¬ v 652 := h.g23.c5382
theorem i5390 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 326 := h.g24.c5390
theorem i5392 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 328 := h.g24.c5392
theorem i5393 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 329 := h.g24.c5393
theorem i5396 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 614 ∨ ¬ v 652 := h.g24.c5396
theorem i5398 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 615 ∨ ¬ v 652 := h.g24.c5398
theorem i5399 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 615 ∨ ¬ v 653 := h.g24.c5399
theorem i5401 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 616 ∨ ¬ v 652 := h.g24.c5401
theorem i5402 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 616 ∨ ¬ v 653 := h.g24.c5402
theorem i5403 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 330 ∨ ¬ v 616 ∨ ¬ v 654 := h.g24.c5403
end Cached8101.CP611Trace
