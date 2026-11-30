import PEqualNP.Defs

namespace Cached8101.M6Trace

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

theorem u11x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (n10 rest)))))))))))))))))))))

theorem u12x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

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

theorem u13x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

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

theorem u14x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (n16 rest)))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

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

theorem u19x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n19 : ¬ p19) : p18 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (n19 rest)))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (n20 rest)))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (n24 rest)))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (n25 rest)))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p24 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
  c76 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 14
  c77 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 15
  c78 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 16
  c79 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 17
  c80 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 18

structure Input1 (v : Nat → Prop) : Prop where
  c81 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 15
  c82 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 16
  c83 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 17
  c84 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 18
  c85 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 16
  c86 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 17
  c87 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 18
  c88 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 17
  c89 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 18
  c90 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 18
  c91 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20
  c92 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21
  c93 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 22
  c94 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23
  c95 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 24
  c96 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21
  c98 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23
  c99 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 24
  c100 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 22
  c101 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23
  c102 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 24
  c103 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 23
  c104 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 24
  c105 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 24
  c106 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26
  c107 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27
  c108 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28
  c109 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29
  c110 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 25 ∨ ¬ v 30
  c111 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27
  c112 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28
  c113 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29
  c114 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 30
  c115 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28
  c116 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 29
  c117 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30
  c118 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29
  c119 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30
  c120 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30
  c121 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 31 ∨ ¬ v 32
  c122 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 33
  c123 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 34
  c124 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 35
  c125 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 36
  c126 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 33
  c127 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 32 ∨ ¬ v 34
  c128 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 35
  c129 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 36
  c130 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 34
  c131 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 35
  c132 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36
  c133 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 35
  c134 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 34 ∨ ¬ v 36
  c135 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 36
  c136 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 20
  c137 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 21
  c138 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 22
  c139 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 23
  c140 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 24
  c141 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 21
  c142 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 22
  c143 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 23
  c144 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 24
  c145 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 22
  c146 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 23
  c147 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 24
  c148 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 23
  c149 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 24
  c150 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 24
  c151 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 26
  c152 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 27
  c153 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 28
  c154 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 29
  c155 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 30
  c156 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 27
  c157 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 28
  c158 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 29
  c159 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 30
  c160 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 28
  c162 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 27 ∨ ¬ v 30

structure Input2 (v : Nat → Prop) : Prop where
  c163 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 28 ∨ ¬ v 29
  c164 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 30
  c165 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 30
  c166 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 32
  c167 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 33
  c168 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 34
  c169 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 35
  c170 : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36
  c171 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 33
  c172 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 34
  c173 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 35
  c174 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 36
  c175 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 34
  c176 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 35
  c177 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 36
  c178 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 35
  c179 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36
  c180 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 36
  c181 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 26
  c182 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 27
  c183 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 28
  c184 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 29
  c185 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 30
  c186 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 27
  c187 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 28
  c188 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 29
  c189 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 30
  c190 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 28
  c191 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 29
  c192 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 30
  c194 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 30
  c195 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 30
  c196 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 32
  c197 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 33
  c198 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 31 ∨ ¬ v 34
  c199 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 35
  c200 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 36
  c201 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 33
  c202 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 32 ∨ ¬ v 34
  c203 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 32 ∨ ¬ v 35
  c204 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 36
  c205 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 34
  c206 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 35
  c207 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 36
  c208 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 34 ∨ ¬ v 35
  c210 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 36
  c211 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 32
  c212 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 33
  c213 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 34
  c214 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 35
  c215 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 36
  c216 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 33
  c217 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 34
  c218 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 35
  c219 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 36
  c220 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 34
  c221 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 35
  c222 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 36
  c223 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 35
  c224 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 36
  c225 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 36
  c226 : ¬ v 37 ∨ v 38
  c233 : ¬ v 45
  c234 : ¬ v 46 ∨ v 45
  c241 : ¬ v 53 ∨ v 54
  c242 : ¬ v 53 ∨ ¬ v 55
  c243 : ¬ v 53 ∨ ¬ v 56
  c244 : ¬ v 53 ∨ ¬ v 57
  c245 : ¬ v 53 ∨ ¬ v 58
  c246 : ¬ v 53 ∨ ¬ v 59
  c247 : ¬ v 53 ∨ ¬ v 60
  c248 : ¬ v 61 ∨ v 62
  c249 : ¬ v 61 ∨ ¬ v 63
  c250 : ¬ v 61 ∨ ¬ v 64
  c251 : ¬ v 61 ∨ ¬ v 65
  c252 : ¬ v 61 ∨ ¬ v 66
  c253 : ¬ v 61 ∨ ¬ v 67
  c254 : ¬ v 61 ∨ ¬ v 68
  c255 : v 37 ∨ v 46 ∨ v 53 ∨ v 61
  c256 : v 69 ∨ v 70 ∨ v 71 ∨ v 72

structure Input3 (v : Nat → Prop) : Prop where
  c257 : ¬ v 69 ∨ v 38
  c259 : ¬ v 69 ∨ ¬ v 73 ∨ v 3
  c260 : ¬ v 69 ∨ ¬ v 74 ∨ v 13
  c261 : ¬ v 69 ∨ ¬ v 75 ∨ v 19
  c262 : ¬ v 69 ∨ ¬ v 76 ∨ v 25
  c263 : ¬ v 69 ∨ ¬ v 77 ∨ v 31
  c264 : ¬ v 70 ∨ v 45
  c271 : ¬ v 71 ∨ v 54
  c272 : ¬ v 71 ∨ ¬ v 55
  c273 : ¬ v 71 ∨ ¬ v 83 ∨ v 3
  c274 : ¬ v 71 ∨ ¬ v 84 ∨ v 13
  c275 : ¬ v 71 ∨ ¬ v 85 ∨ v 19
  c276 : ¬ v 71 ∨ ¬ v 86 ∨ v 25
  c277 : ¬ v 71 ∨ ¬ v 87 ∨ v 31
  c278 : ¬ v 72 ∨ v 62
  c279 : ¬ v 72 ∨ ¬ v 63
  c280 : ¬ v 72 ∨ ¬ v 88 ∨ v 3
  c281 : ¬ v 72 ∨ ¬ v 89 ∨ v 13
  c282 : ¬ v 72 ∨ ¬ v 90 ∨ v 19
  c283 : ¬ v 72 ∨ ¬ v 91 ∨ v 25
  c284 : ¬ v 72 ∨ ¬ v 92 ∨ v 31
  c285 : ¬ v 93 ∨ v 38
  c286 : ¬ v 93 ∨ ¬ v 73
  c293 : ¬ v 94 ∨ v 45
  c301 : ¬ v 95 ∨ v 54
  c302 : ¬ v 95 ∨ ¬ v 83
  c303 : ¬ v 95 ∨ ¬ v 55 ∨ v 3
  c304 : ¬ v 95 ∨ ¬ v 56 ∨ v 4
  c305 : ¬ v 95 ∨ ¬ v 57 ∨ v 6
  c307 : ¬ v 95 ∨ ¬ v 59 ∨ v 10
  c308 : ¬ v 95 ∨ ¬ v 60 ∨ v 12
  c309 : ¬ v 96 ∨ v 62
  c310 : ¬ v 96 ∨ ¬ v 88
  c311 : ¬ v 96 ∨ ¬ v 63 ∨ v 3
  c312 : ¬ v 96 ∨ ¬ v 64 ∨ v 4
  c314 : ¬ v 96 ∨ ¬ v 66 ∨ v 8
  c316 : ¬ v 96 ∨ ¬ v 68 ∨ v 12
  c317 : v 3 ∨ v 93 ∨ v 94 ∨ v 95 ∨ v 96
  c318 : ¬ v 97 ∨ v 38
  c319 : ¬ v 97 ∨ ¬ v 74
  c326 : ¬ v 98 ∨ v 45
  c334 : ¬ v 99 ∨ v 54
  c335 : ¬ v 99 ∨ ¬ v 84
  c336 : ¬ v 99 ∨ ¬ v 55 ∨ v 13
  c337 : ¬ v 99 ∨ ¬ v 56 ∨ v 14
  c338 : ¬ v 99 ∨ ¬ v 57 ∨ v 15
  c340 : ¬ v 99 ∨ ¬ v 59 ∨ v 17
  c342 : ¬ v 100 ∨ v 62
  c343 : ¬ v 100 ∨ ¬ v 89
  c344 : ¬ v 100 ∨ ¬ v 63 ∨ v 13
  c345 : ¬ v 100 ∨ ¬ v 64 ∨ v 14
  c346 : ¬ v 100 ∨ ¬ v 65 ∨ v 15
  c347 : ¬ v 100 ∨ ¬ v 66 ∨ v 16
  c348 : ¬ v 100 ∨ ¬ v 67 ∨ v 17
  c349 : ¬ v 100 ∨ ¬ v 68 ∨ v 18
  c350 : v 13 ∨ v 97 ∨ v 98 ∨ v 99 ∨ v 100
  c351 : ¬ v 101 ∨ v 38
  c352 : ¬ v 101 ∨ ¬ v 75
  c359 : ¬ v 102 ∨ v 45
  c367 : ¬ v 103 ∨ v 54
  c368 : ¬ v 103 ∨ ¬ v 85
  c375 : ¬ v 104 ∨ v 62
  c380 : ¬ v 104 ∨ ¬ v 66 ∨ v 22
  c382 : ¬ v 104 ∨ ¬ v 68 ∨ v 24
  c383 : v 19 ∨ v 101 ∨ v 102 ∨ v 103 ∨ v 104
  c384 : ¬ v 105 ∨ v 38
  c385 : ¬ v 105 ∨ ¬ v 76
  c392 : ¬ v 106 ∨ v 45
  c400 : ¬ v 107 ∨ v 54
  c401 : ¬ v 107 ∨ ¬ v 86
  c402 : ¬ v 107 ∨ ¬ v 55 ∨ v 25
  c405 : ¬ v 107 ∨ ¬ v 58 ∨ v 28
  c406 : ¬ v 107 ∨ ¬ v 59 ∨ v 29
  c408 : ¬ v 108 ∨ v 62
  c409 : ¬ v 108 ∨ ¬ v 91
  c410 : ¬ v 108 ∨ ¬ v 63 ∨ v 25
  c411 : ¬ v 108 ∨ ¬ v 64 ∨ v 26
  c412 : ¬ v 108 ∨ ¬ v 65 ∨ v 27
  c413 : ¬ v 108 ∨ ¬ v 66 ∨ v 28
  c414 : ¬ v 108 ∨ ¬ v 67 ∨ v 29

structure Input4 (v : Nat → Prop) : Prop where
  c416 : v 25 ∨ v 105 ∨ v 106 ∨ v 107 ∨ v 108
  c417 : ¬ v 109 ∨ v 38
  c418 : ¬ v 109 ∨ ¬ v 77
  c425 : ¬ v 110 ∨ v 45
  c433 : ¬ v 111 ∨ v 54
  c434 : ¬ v 111 ∨ ¬ v 87
  c435 : ¬ v 111 ∨ ¬ v 55 ∨ v 31
  c437 : ¬ v 111 ∨ ¬ v 57 ∨ v 33
  c440 : ¬ v 111 ∨ ¬ v 60 ∨ v 36
  c441 : ¬ v 112 ∨ v 62
  c442 : ¬ v 112 ∨ ¬ v 92
  c443 : ¬ v 112 ∨ ¬ v 63 ∨ v 31
  c445 : ¬ v 112 ∨ ¬ v 65 ∨ v 33
  c448 : ¬ v 112 ∨ ¬ v 68 ∨ v 36
  c449 : v 31 ∨ v 109 ∨ v 110 ∨ v 111 ∨ v 112
  c450 : ¬ v 113 ∨ v 73
  c457 : ¬ v 78
  c458 : ¬ v 114 ∨ v 78
  c465 : ¬ v 115 ∨ v 83
  c466 : ¬ v 115 ∨ ¬ v 55
  c467 : ¬ v 115 ∨ ¬ v 56
  c468 : ¬ v 115 ∨ ¬ v 57
  c469 : ¬ v 115 ∨ ¬ v 58
  c470 : ¬ v 115 ∨ ¬ v 59
  c471 : ¬ v 115 ∨ ¬ v 60
  c472 : ¬ v 116 ∨ v 88
  c473 : ¬ v 116 ∨ ¬ v 63
  c474 : ¬ v 116 ∨ ¬ v 64
  c475 : ¬ v 116 ∨ ¬ v 65
  c476 : ¬ v 116 ∨ ¬ v 66
  c477 : ¬ v 116 ∨ ¬ v 67
  c478 : ¬ v 116 ∨ ¬ v 68
  c479 : v 113 ∨ v 114 ∨ v 115 ∨ v 116
  c480 : v 117 ∨ v 118 ∨ v 119 ∨ v 120
  c481 : ¬ v 117 ∨ v 73
  c483 : ¬ v 117 ∨ ¬ v 38 ∨ v 2
  c484 : ¬ v 117 ∨ ¬ v 74 ∨ v 14
  c485 : ¬ v 117 ∨ ¬ v 75 ∨ v 20
  c486 : ¬ v 117 ∨ ¬ v 76 ∨ v 26
  c487 : ¬ v 117 ∨ ¬ v 77 ∨ v 32
  c488 : ¬ v 118 ∨ v 78
  c495 : ¬ v 119 ∨ v 83
  c496 : ¬ v 119 ∨ ¬ v 56
  c497 : ¬ v 119 ∨ ¬ v 54 ∨ v 2
  c498 : ¬ v 119 ∨ ¬ v 84 ∨ v 14
  c499 : ¬ v 119 ∨ ¬ v 85 ∨ v 20
  c500 : ¬ v 119 ∨ ¬ v 86 ∨ v 26
  c501 : ¬ v 119 ∨ ¬ v 87 ∨ v 32
  c502 : ¬ v 120 ∨ v 88
  c503 : ¬ v 120 ∨ ¬ v 64
  c504 : ¬ v 120 ∨ ¬ v 62 ∨ v 2
  c505 : ¬ v 120 ∨ ¬ v 89 ∨ v 14
  c506 : ¬ v 120 ∨ ¬ v 90 ∨ v 20
  c507 : ¬ v 120 ∨ ¬ v 91 ∨ v 26
  c508 : ¬ v 120 ∨ ¬ v 92 ∨ v 32
  c509 : ¬ v 121 ∨ v 73
  c510 : ¬ v 121 ∨ ¬ v 38
  c517 : ¬ v 122 ∨ v 78
  c525 : ¬ v 123 ∨ v 83
  c526 : ¬ v 123 ∨ ¬ v 54
  c527 : ¬ v 123 ∨ ¬ v 55 ∨ v 1
  c528 : ¬ v 123 ∨ ¬ v 56 ∨ v 2
  c529 : ¬ v 123 ∨ ¬ v 57 ∨ v 5
  c531 : ¬ v 123 ∨ ¬ v 59 ∨ v 9
  c532 : ¬ v 123 ∨ ¬ v 60 ∨ v 11
  c533 : ¬ v 124 ∨ v 88
  c534 : ¬ v 124 ∨ ¬ v 62
  c535 : ¬ v 124 ∨ ¬ v 63 ∨ v 1
  c536 : ¬ v 124 ∨ ¬ v 64 ∨ v 2
  c537 : ¬ v 124 ∨ ¬ v 65 ∨ v 5
  c539 : ¬ v 124 ∨ ¬ v 67 ∨ v 9
  c540 : ¬ v 124 ∨ ¬ v 68 ∨ v 11
  c541 : v 2 ∨ v 121 ∨ v 122 ∨ v 123 ∨ v 124
  c542 : ¬ v 125 ∨ v 73
  c543 : ¬ v 125 ∨ ¬ v 74
  c550 : ¬ v 126 ∨ v 78
  c558 : ¬ v 127 ∨ v 83
  c559 : ¬ v 127 ∨ ¬ v 84
  c560 : ¬ v 127 ∨ ¬ v 55 ∨ v 13
  c562 : ¬ v 127 ∨ ¬ v 57 ∨ v 15

structure Input5 (v : Nat → Prop) : Prop where
  c564 : ¬ v 127 ∨ ¬ v 59 ∨ v 17
  c565 : ¬ v 127 ∨ ¬ v 60 ∨ v 18
  c566 : ¬ v 128 ∨ v 88
  c567 : ¬ v 128 ∨ ¬ v 89
  c568 : ¬ v 128 ∨ ¬ v 63 ∨ v 13
  c569 : ¬ v 128 ∨ ¬ v 64 ∨ v 14
  c570 : ¬ v 128 ∨ ¬ v 65 ∨ v 15
  c572 : ¬ v 128 ∨ ¬ v 67 ∨ v 17
  c573 : ¬ v 128 ∨ ¬ v 68 ∨ v 18
  c574 : v 14 ∨ v 125 ∨ v 126 ∨ v 127 ∨ v 128
  c575 : ¬ v 129 ∨ v 73
  c576 : ¬ v 129 ∨ ¬ v 75
  c583 : ¬ v 130 ∨ v 78
  c591 : ¬ v 131 ∨ v 83
  c592 : ¬ v 131 ∨ ¬ v 85
  c595 : ¬ v 131 ∨ ¬ v 57 ∨ v 21
  c599 : ¬ v 132 ∨ v 88
  c600 : ¬ v 132 ∨ ¬ v 90
  c601 : ¬ v 132 ∨ ¬ v 63 ∨ v 19
  c605 : ¬ v 132 ∨ ¬ v 67 ∨ v 23
  c606 : ¬ v 132 ∨ ¬ v 68 ∨ v 24
  c607 : v 20 ∨ v 129 ∨ v 130 ∨ v 131 ∨ v 132
  c608 : ¬ v 133 ∨ v 73
  c609 : ¬ v 133 ∨ ¬ v 76
  c616 : ¬ v 134 ∨ v 78
  c624 : ¬ v 135 ∨ v 83
  c625 : ¬ v 135 ∨ ¬ v 86
  c626 : ¬ v 135 ∨ ¬ v 55 ∨ v 25
  c630 : ¬ v 135 ∨ ¬ v 59 ∨ v 29
  c631 : ¬ v 135 ∨ ¬ v 60 ∨ v 30
  c632 : ¬ v 136 ∨ v 88
  c633 : ¬ v 136 ∨ ¬ v 91
  c634 : ¬ v 136 ∨ ¬ v 63 ∨ v 25
  c636 : ¬ v 136 ∨ ¬ v 65 ∨ v 27
  c640 : v 26 ∨ v 133 ∨ v 134 ∨ v 135 ∨ v 136
  c641 : ¬ v 137 ∨ v 73
  c642 : ¬ v 137 ∨ ¬ v 77
  c649 : ¬ v 138 ∨ v 78
  c657 : ¬ v 139 ∨ v 83
  c658 : ¬ v 139 ∨ ¬ v 87
  c659 : ¬ v 139 ∨ ¬ v 55 ∨ v 31
  c660 : ¬ v 139 ∨ ¬ v 56 ∨ v 32
  c661 : ¬ v 139 ∨ ¬ v 57 ∨ v 33
  c662 : ¬ v 139 ∨ ¬ v 58 ∨ v 34
  c663 : ¬ v 139 ∨ ¬ v 59 ∨ v 35
  c664 : ¬ v 139 ∨ ¬ v 60 ∨ v 36
  c665 : ¬ v 140 ∨ v 88
  c666 : ¬ v 140 ∨ ¬ v 92
  c667 : ¬ v 140 ∨ ¬ v 63 ∨ v 31
  c668 : ¬ v 140 ∨ ¬ v 64 ∨ v 32
  c671 : ¬ v 140 ∨ ¬ v 67 ∨ v 35
  c672 : ¬ v 140 ∨ ¬ v 68 ∨ v 36
  c673 : v 32 ∨ v 137 ∨ v 138 ∨ v 139 ∨ v 140
  c674 : ¬ v 141 ∨ v 74
  c681 : ¬ v 79
  c682 : ¬ v 142 ∨ v 79
  c689 : ¬ v 143 ∨ v 84
  c690 : ¬ v 143 ∨ ¬ v 55
  c691 : ¬ v 143 ∨ ¬ v 56
  c692 : ¬ v 143 ∨ ¬ v 57
  c693 : ¬ v 143 ∨ ¬ v 58
  c694 : ¬ v 143 ∨ ¬ v 59
  c695 : ¬ v 143 ∨ ¬ v 60
  c696 : ¬ v 144 ∨ v 89
  c697 : ¬ v 144 ∨ ¬ v 63
  c698 : ¬ v 144 ∨ ¬ v 64
  c699 : ¬ v 144 ∨ ¬ v 65
  c700 : ¬ v 144 ∨ ¬ v 66
  c701 : ¬ v 144 ∨ ¬ v 67
  c702 : ¬ v 144 ∨ ¬ v 68
  c703 : v 141 ∨ v 142 ∨ v 143 ∨ v 144
  c704 : v 145 ∨ v 146 ∨ v 147 ∨ v 148
  c705 : ¬ v 145 ∨ v 74
  c707 : ¬ v 145 ∨ ¬ v 38 ∨ v 5
  c708 : ¬ v 145 ∨ ¬ v 73 ∨ v 6
  c709 : ¬ v 145 ∨ ¬ v 75 ∨ v 21
  c710 : ¬ v 145 ∨ ¬ v 76 ∨ v 27
  c711 : ¬ v 145 ∨ ¬ v 77 ∨ v 33
  c712 : ¬ v 146 ∨ v 79
  c719 : ¬ v 147 ∨ v 84

structure Input6 (v : Nat → Prop) : Prop where
  c720 : ¬ v 147 ∨ ¬ v 57
  c721 : ¬ v 147 ∨ ¬ v 54 ∨ v 5
  c722 : ¬ v 147 ∨ ¬ v 83 ∨ v 6
  c723 : ¬ v 147 ∨ ¬ v 85 ∨ v 21
  c724 : ¬ v 147 ∨ ¬ v 86 ∨ v 27
  c725 : ¬ v 147 ∨ ¬ v 87 ∨ v 33
  c726 : ¬ v 148 ∨ v 89
  c727 : ¬ v 148 ∨ ¬ v 65
  c728 : ¬ v 148 ∨ ¬ v 62 ∨ v 5
  c729 : ¬ v 148 ∨ ¬ v 88 ∨ v 6
  c730 : ¬ v 148 ∨ ¬ v 90 ∨ v 21
  c731 : ¬ v 148 ∨ ¬ v 91 ∨ v 27
  c732 : ¬ v 148 ∨ ¬ v 92 ∨ v 33
  c733 : ¬ v 149 ∨ v 74
  c734 : ¬ v 149 ∨ ¬ v 38
  c741 : ¬ v 150 ∨ v 79
  c749 : ¬ v 151 ∨ v 84
  c750 : ¬ v 151 ∨ ¬ v 54
  c751 : ¬ v 151 ∨ ¬ v 55 ∨ v 1
  c752 : ¬ v 151 ∨ ¬ v 56 ∨ v 2
  c753 : ¬ v 151 ∨ ¬ v 57 ∨ v 5
  c754 : ¬ v 151 ∨ ¬ v 58 ∨ v 7
  c756 : ¬ v 151 ∨ ¬ v 60 ∨ v 11
  c757 : ¬ v 152 ∨ v 89
  c758 : ¬ v 152 ∨ ¬ v 62
  c759 : ¬ v 152 ∨ ¬ v 63 ∨ v 1
  c760 : ¬ v 152 ∨ ¬ v 64 ∨ v 2
  c761 : ¬ v 152 ∨ ¬ v 65 ∨ v 5
  c762 : ¬ v 152 ∨ ¬ v 66 ∨ v 7
  c763 : ¬ v 152 ∨ ¬ v 67 ∨ v 9
  c764 : ¬ v 152 ∨ ¬ v 68 ∨ v 11
  c765 : v 5 ∨ v 149 ∨ v 150 ∨ v 151 ∨ v 152
  c766 : ¬ v 153 ∨ v 74
  c767 : ¬ v 153 ∨ ¬ v 73
  c774 : ¬ v 154 ∨ v 79
  c782 : ¬ v 155 ∨ v 84
  c783 : ¬ v 155 ∨ ¬ v 83
  c784 : ¬ v 155 ∨ ¬ v 55 ∨ v 3
  c785 : ¬ v 155 ∨ ¬ v 56 ∨ v 4
  c786 : ¬ v 155 ∨ ¬ v 57 ∨ v 6
  c787 : ¬ v 155 ∨ ¬ v 58 ∨ v 8
  c788 : ¬ v 155 ∨ ¬ v 59 ∨ v 10
  c789 : ¬ v 155 ∨ ¬ v 60 ∨ v 12
  c790 : ¬ v 156 ∨ v 89
  c791 : ¬ v 156 ∨ ¬ v 88
  c792 : ¬ v 156 ∨ ¬ v 63 ∨ v 3
  c793 : ¬ v 156 ∨ ¬ v 64 ∨ v 4
  c794 : ¬ v 156 ∨ ¬ v 65 ∨ v 6
  c795 : ¬ v 156 ∨ ¬ v 66 ∨ v 8
  c797 : ¬ v 156 ∨ ¬ v 68 ∨ v 12
  c798 : v 6 ∨ v 153 ∨ v 154 ∨ v 155 ∨ v 156
  c799 : ¬ v 157 ∨ v 74
  c800 : ¬ v 157 ∨ ¬ v 75
  c807 : ¬ v 158 ∨ v 79
  c815 : ¬ v 159 ∨ v 84
  c816 : ¬ v 159 ∨ ¬ v 85
  c823 : ¬ v 160 ∨ v 89
  c824 : ¬ v 160 ∨ ¬ v 90
  c830 : ¬ v 160 ∨ ¬ v 68 ∨ v 24
  c831 : v 21 ∨ v 157 ∨ v 158 ∨ v 159 ∨ v 160
  c832 : ¬ v 161 ∨ v 74
  c833 : ¬ v 161 ∨ ¬ v 76
  c840 : ¬ v 162 ∨ v 79
  c848 : ¬ v 163 ∨ v 84
  c849 : ¬ v 163 ∨ ¬ v 86
  c852 : ¬ v 163 ∨ ¬ v 57 ∨ v 27
  c854 : ¬ v 163 ∨ ¬ v 59 ∨ v 29
  c855 : ¬ v 163 ∨ ¬ v 60 ∨ v 30
  c856 : ¬ v 164 ∨ v 89
  c857 : ¬ v 164 ∨ ¬ v 91
  c864 : v 27 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164
  c865 : ¬ v 165 ∨ v 74
  c866 : ¬ v 165 ∨ ¬ v 77
  c873 : ¬ v 166 ∨ v 79
  c881 : ¬ v 167 ∨ v 84
  c882 : ¬ v 167 ∨ ¬ v 87
  c884 : ¬ v 167 ∨ ¬ v 56 ∨ v 32
  c885 : ¬ v 167 ∨ ¬ v 57 ∨ v 33
  c887 : ¬ v 167 ∨ ¬ v 59 ∨ v 35
  c888 : ¬ v 167 ∨ ¬ v 60 ∨ v 36

structure Input7 (v : Nat → Prop) : Prop where
  c889 : ¬ v 168 ∨ v 89
  c890 : ¬ v 168 ∨ ¬ v 92
  c891 : ¬ v 168 ∨ ¬ v 63 ∨ v 31
  c892 : ¬ v 168 ∨ ¬ v 64 ∨ v 32
  c893 : ¬ v 168 ∨ ¬ v 65 ∨ v 33
  c896 : ¬ v 168 ∨ ¬ v 68 ∨ v 36
  c897 : v 33 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168
  c898 : ¬ v 169 ∨ v 75
  c905 : ¬ v 80
  c906 : ¬ v 170 ∨ v 80
  c913 : ¬ v 171 ∨ v 85
  c914 : ¬ v 171 ∨ ¬ v 55
  c915 : ¬ v 171 ∨ ¬ v 56
  c916 : ¬ v 171 ∨ ¬ v 57
  c917 : ¬ v 171 ∨ ¬ v 58
  c918 : ¬ v 171 ∨ ¬ v 59
  c919 : ¬ v 171 ∨ ¬ v 60
  c920 : ¬ v 172 ∨ v 90
  c921 : ¬ v 172 ∨ ¬ v 63
  c922 : ¬ v 172 ∨ ¬ v 64
  c923 : ¬ v 172 ∨ ¬ v 65
  c924 : ¬ v 172 ∨ ¬ v 66
  c925 : ¬ v 172 ∨ ¬ v 67
  c926 : ¬ v 172 ∨ ¬ v 68
  c927 : v 169 ∨ v 170 ∨ v 171 ∨ v 172
  c928 : v 173 ∨ v 174 ∨ v 175 ∨ v 176
  c929 : ¬ v 173 ∨ v 75
  c931 : ¬ v 173 ∨ ¬ v 38 ∨ v 7
  c932 : ¬ v 173 ∨ ¬ v 73 ∨ v 8
  c933 : ¬ v 173 ∨ ¬ v 74 ∨ v 16
  c934 : ¬ v 173 ∨ ¬ v 76 ∨ v 28
  c935 : ¬ v 173 ∨ ¬ v 77 ∨ v 34
  c936 : ¬ v 174 ∨ v 80
  c943 : ¬ v 175 ∨ v 85
  c944 : ¬ v 175 ∨ ¬ v 58
  c945 : ¬ v 175 ∨ ¬ v 54 ∨ v 7
  c946 : ¬ v 175 ∨ ¬ v 83 ∨ v 8
  c947 : ¬ v 175 ∨ ¬ v 84 ∨ v 16
  c948 : ¬ v 175 ∨ ¬ v 86 ∨ v 28
  c949 : ¬ v 175 ∨ ¬ v 87 ∨ v 34
  c950 : ¬ v 176 ∨ v 90
  c951 : ¬ v 176 ∨ ¬ v 66
  c952 : ¬ v 176 ∨ ¬ v 62 ∨ v 7
  c953 : ¬ v 176 ∨ ¬ v 88 ∨ v 8
  c954 : ¬ v 176 ∨ ¬ v 89 ∨ v 16
  c955 : ¬ v 176 ∨ ¬ v 91 ∨ v 28
  c956 : ¬ v 176 ∨ ¬ v 92 ∨ v 34
  c957 : ¬ v 177 ∨ v 75
  c958 : ¬ v 177 ∨ ¬ v 38
  c965 : ¬ v 178 ∨ v 80
  c973 : ¬ v 179 ∨ v 85
  c974 : ¬ v 179 ∨ ¬ v 54
  c975 : ¬ v 179 ∨ ¬ v 55 ∨ v 1
  c977 : ¬ v 179 ∨ ¬ v 57 ∨ v 5
  c978 : ¬ v 179 ∨ ¬ v 58 ∨ v 7
  c980 : ¬ v 179 ∨ ¬ v 60 ∨ v 11
  c981 : ¬ v 180 ∨ v 90
  c982 : ¬ v 180 ∨ ¬ v 62
  c983 : ¬ v 180 ∨ ¬ v 63 ∨ v 1
  c985 : ¬ v 180 ∨ ¬ v 65 ∨ v 5
  c986 : ¬ v 180 ∨ ¬ v 66 ∨ v 7
  c988 : ¬ v 180 ∨ ¬ v 68 ∨ v 11
  c989 : v 7 ∨ v 177 ∨ v 178 ∨ v 179 ∨ v 180
  c990 : ¬ v 181 ∨ v 75
  c991 : ¬ v 181 ∨ ¬ v 73
  c998 : ¬ v 182 ∨ v 80
  c1006 : ¬ v 183 ∨ v 85
  c1007 : ¬ v 183 ∨ ¬ v 83
  c1008 : ¬ v 183 ∨ ¬ v 55 ∨ v 3
  c1009 : ¬ v 183 ∨ ¬ v 56 ∨ v 4
  c1010 : ¬ v 183 ∨ ¬ v 57 ∨ v 6
  c1011 : ¬ v 183 ∨ ¬ v 58 ∨ v 8
  c1012 : ¬ v 183 ∨ ¬ v 59 ∨ v 10
  c1013 : ¬ v 183 ∨ ¬ v 60 ∨ v 12
  c1014 : ¬ v 184 ∨ v 90
  c1015 : ¬ v 184 ∨ ¬ v 88
  c1017 : ¬ v 184 ∨ ¬ v 64 ∨ v 4
  c1018 : ¬ v 184 ∨ ¬ v 65 ∨ v 6
  c1019 : ¬ v 184 ∨ ¬ v 66 ∨ v 8
  c1021 : ¬ v 184 ∨ ¬ v 68 ∨ v 12

structure Input8 (v : Nat → Prop) : Prop where
  c1022 : v 8 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184
  c1023 : ¬ v 185 ∨ v 75
  c1024 : ¬ v 185 ∨ ¬ v 74
  c1031 : ¬ v 186 ∨ v 80
  c1039 : ¬ v 187 ∨ v 85
  c1040 : ¬ v 187 ∨ ¬ v 84
  c1042 : ¬ v 187 ∨ ¬ v 56 ∨ v 14
  c1043 : ¬ v 187 ∨ ¬ v 57 ∨ v 15
  c1044 : ¬ v 187 ∨ ¬ v 58 ∨ v 16
  c1047 : ¬ v 188 ∨ v 90
  c1048 : ¬ v 188 ∨ ¬ v 89
  c1049 : ¬ v 188 ∨ ¬ v 63 ∨ v 13
  c1050 : ¬ v 188 ∨ ¬ v 64 ∨ v 14
  c1054 : ¬ v 188 ∨ ¬ v 68 ∨ v 18
  c1055 : v 16 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188
  c1056 : ¬ v 189 ∨ v 75
  c1057 : ¬ v 189 ∨ ¬ v 76
  c1064 : ¬ v 190 ∨ v 80
  c1072 : ¬ v 191 ∨ v 85
  c1073 : ¬ v 191 ∨ ¬ v 86
  c1079 : ¬ v 191 ∨ ¬ v 60 ∨ v 30
  c1080 : ¬ v 192 ∨ v 90
  c1081 : ¬ v 192 ∨ ¬ v 91
  c1084 : ¬ v 192 ∨ ¬ v 65 ∨ v 27
  c1087 : ¬ v 192 ∨ ¬ v 68 ∨ v 30
  c1088 : v 28 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192
  c1089 : ¬ v 193 ∨ v 75
  c1090 : ¬ v 193 ∨ ¬ v 77
  c1097 : ¬ v 194 ∨ v 80
  c1105 : ¬ v 195 ∨ v 85
  c1106 : ¬ v 195 ∨ ¬ v 87
  c1111 : ¬ v 195 ∨ ¬ v 59 ∨ v 35
  c1112 : ¬ v 195 ∨ ¬ v 60 ∨ v 36
  c1113 : ¬ v 196 ∨ v 90
  c1114 : ¬ v 196 ∨ ¬ v 92
  c1115 : ¬ v 196 ∨ ¬ v 63 ∨ v 31
  c1120 : ¬ v 196 ∨ ¬ v 68 ∨ v 36
  c1121 : v 34 ∨ v 193 ∨ v 194 ∨ v 195 ∨ v 196
  c1122 : ¬ v 197 ∨ v 76
  c1129 : ¬ v 81
  c1130 : ¬ v 198 ∨ v 81
  c1137 : ¬ v 199 ∨ v 86
  c1138 : ¬ v 199 ∨ ¬ v 55
  c1139 : ¬ v 199 ∨ ¬ v 56
  c1140 : ¬ v 199 ∨ ¬ v 57
  c1141 : ¬ v 199 ∨ ¬ v 58
  c1142 : ¬ v 199 ∨ ¬ v 59
  c1143 : ¬ v 199 ∨ ¬ v 60
  c1144 : ¬ v 200 ∨ v 91
  c1145 : ¬ v 200 ∨ ¬ v 63
  c1146 : ¬ v 200 ∨ ¬ v 64
  c1147 : ¬ v 200 ∨ ¬ v 65
  c1148 : ¬ v 200 ∨ ¬ v 66
  c1149 : ¬ v 200 ∨ ¬ v 67
  c1150 : ¬ v 200 ∨ ¬ v 68
  c1151 : v 197 ∨ v 198 ∨ v 199 ∨ v 200
  c1152 : v 201 ∨ v 202 ∨ v 203 ∨ v 204
  c1153 : ¬ v 201 ∨ v 76
  c1155 : ¬ v 201 ∨ ¬ v 38 ∨ v 9
  c1156 : ¬ v 201 ∨ ¬ v 73 ∨ v 10
  c1157 : ¬ v 201 ∨ ¬ v 74 ∨ v 17
  c1158 : ¬ v 201 ∨ ¬ v 75 ∨ v 23
  c1159 : ¬ v 201 ∨ ¬ v 77 ∨ v 35
  c1160 : ¬ v 202 ∨ v 81
  c1167 : ¬ v 203 ∨ v 86
  c1168 : ¬ v 203 ∨ ¬ v 59
  c1169 : ¬ v 203 ∨ ¬ v 54 ∨ v 9
  c1170 : ¬ v 203 ∨ ¬ v 83 ∨ v 10
  c1171 : ¬ v 203 ∨ ¬ v 84 ∨ v 17
  c1172 : ¬ v 203 ∨ ¬ v 85 ∨ v 23
  c1173 : ¬ v 203 ∨ ¬ v 87 ∨ v 35
  c1174 : ¬ v 204 ∨ v 91
  c1175 : ¬ v 204 ∨ ¬ v 67
  c1176 : ¬ v 204 ∨ ¬ v 62 ∨ v 9
  c1177 : ¬ v 204 ∨ ¬ v 88 ∨ v 10
  c1178 : ¬ v 204 ∨ ¬ v 89 ∨ v 17
  c1179 : ¬ v 204 ∨ ¬ v 90 ∨ v 23
  c1180 : ¬ v 204 ∨ ¬ v 92 ∨ v 35
  c1181 : ¬ v 205 ∨ v 76
  c1182 : ¬ v 205 ∨ ¬ v 38

structure Input9 (v : Nat → Prop) : Prop where
  c1189 : ¬ v 206 ∨ v 81
  c1197 : ¬ v 207 ∨ v 86
  c1198 : ¬ v 207 ∨ ¬ v 54
  c1199 : ¬ v 207 ∨ ¬ v 55 ∨ v 1
  c1203 : ¬ v 207 ∨ ¬ v 59 ∨ v 9
  c1204 : ¬ v 207 ∨ ¬ v 60 ∨ v 11
  c1205 : ¬ v 208 ∨ v 91
  c1206 : ¬ v 208 ∨ ¬ v 62
  c1207 : ¬ v 208 ∨ ¬ v 63 ∨ v 1
  c1208 : ¬ v 208 ∨ ¬ v 64 ∨ v 2
  c1211 : ¬ v 208 ∨ ¬ v 67 ∨ v 9
  c1212 : ¬ v 208 ∨ ¬ v 68 ∨ v 11
  c1213 : v 9 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208
  c1214 : ¬ v 209 ∨ v 76
  c1215 : ¬ v 209 ∨ ¬ v 73
  c1222 : ¬ v 210 ∨ v 81
  c1230 : ¬ v 211 ∨ v 86
  c1231 : ¬ v 211 ∨ ¬ v 83
  c1232 : ¬ v 211 ∨ ¬ v 55 ∨ v 3
  c1233 : ¬ v 211 ∨ ¬ v 56 ∨ v 4
  c1235 : ¬ v 211 ∨ ¬ v 58 ∨ v 8
  c1236 : ¬ v 211 ∨ ¬ v 59 ∨ v 10
  c1237 : ¬ v 211 ∨ ¬ v 60 ∨ v 12
  c1238 : ¬ v 212 ∨ v 91
  c1239 : ¬ v 212 ∨ ¬ v 88
  c1240 : ¬ v 212 ∨ ¬ v 63 ∨ v 3
  c1241 : ¬ v 212 ∨ ¬ v 64 ∨ v 4
  c1242 : ¬ v 212 ∨ ¬ v 65 ∨ v 6
  c1243 : ¬ v 212 ∨ ¬ v 66 ∨ v 8
  c1244 : ¬ v 212 ∨ ¬ v 67 ∨ v 10
  c1245 : ¬ v 212 ∨ ¬ v 68 ∨ v 12
  c1246 : v 10 ∨ v 209 ∨ v 210 ∨ v 211 ∨ v 212
  c1247 : ¬ v 213 ∨ v 76
  c1248 : ¬ v 213 ∨ ¬ v 74
  c1255 : ¬ v 214 ∨ v 81
  c1263 : ¬ v 215 ∨ v 86
  c1264 : ¬ v 215 ∨ ¬ v 84
  c1265 : ¬ v 215 ∨ ¬ v 55 ∨ v 13
  c1266 : ¬ v 215 ∨ ¬ v 56 ∨ v 14
  c1267 : ¬ v 215 ∨ ¬ v 57 ∨ v 15
  c1268 : ¬ v 215 ∨ ¬ v 58 ∨ v 16
  c1269 : ¬ v 215 ∨ ¬ v 59 ∨ v 17
  c1270 : ¬ v 215 ∨ ¬ v 60 ∨ v 18
  c1271 : ¬ v 216 ∨ v 91
  c1272 : ¬ v 216 ∨ ¬ v 89
  c1273 : ¬ v 216 ∨ ¬ v 63 ∨ v 13
  c1275 : ¬ v 216 ∨ ¬ v 65 ∨ v 15
  c1277 : ¬ v 216 ∨ ¬ v 67 ∨ v 17
  c1278 : ¬ v 216 ∨ ¬ v 68 ∨ v 18
  c1279 : v 17 ∨ v 213 ∨ v 214 ∨ v 215 ∨ v 216
  c1280 : ¬ v 217 ∨ v 76
  c1281 : ¬ v 217 ∨ ¬ v 75
  c1288 : ¬ v 218 ∨ v 81
  c1296 : ¬ v 219 ∨ v 86
  c1297 : ¬ v 219 ∨ ¬ v 85
  c1302 : ¬ v 219 ∨ ¬ v 59 ∨ v 23
  c1304 : ¬ v 220 ∨ v 91
  c1309 : ¬ v 220 ∨ ¬ v 66 ∨ v 22
  c1311 : ¬ v 220 ∨ ¬ v 68 ∨ v 24
  c1312 : v 23 ∨ v 217 ∨ v 218 ∨ v 219 ∨ v 220
  c1313 : ¬ v 221 ∨ v 76
  c1314 : ¬ v 221 ∨ ¬ v 77
  c1321 : ¬ v 222 ∨ v 81
  c1329 : ¬ v 223 ∨ v 86
  c1330 : ¬ v 223 ∨ ¬ v 87
  c1332 : ¬ v 223 ∨ ¬ v 56 ∨ v 32
  c1335 : ¬ v 223 ∨ ¬ v 59 ∨ v 35
  c1336 : ¬ v 223 ∨ ¬ v 60 ∨ v 36
  c1337 : ¬ v 224 ∨ v 91
  c1338 : ¬ v 224 ∨ ¬ v 92
  c1343 : ¬ v 224 ∨ ¬ v 67 ∨ v 35
  c1344 : ¬ v 224 ∨ ¬ v 68 ∨ v 36
  c1345 : v 35 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224
  c1346 : ¬ v 225 ∨ v 77
  c1353 : ¬ v 82
  c1354 : ¬ v 226 ∨ v 82
  c1361 : ¬ v 227 ∨ v 87
  c1362 : ¬ v 227 ∨ ¬ v 55
  c1363 : ¬ v 227 ∨ ¬ v 56
  c1364 : ¬ v 227 ∨ ¬ v 57

structure Input10 (v : Nat → Prop) : Prop where
  c1365 : ¬ v 227 ∨ ¬ v 58
  c1366 : ¬ v 227 ∨ ¬ v 59
  c1367 : ¬ v 227 ∨ ¬ v 60
  c1368 : ¬ v 228 ∨ v 92
  c1369 : ¬ v 228 ∨ ¬ v 63
  c1370 : ¬ v 228 ∨ ¬ v 64
  c1371 : ¬ v 228 ∨ ¬ v 65
  c1372 : ¬ v 228 ∨ ¬ v 66
  c1373 : ¬ v 228 ∨ ¬ v 67
  c1374 : ¬ v 228 ∨ ¬ v 68
  c1375 : v 225 ∨ v 226 ∨ v 227 ∨ v 228
  c1376 : v 229 ∨ v 230 ∨ v 231 ∨ v 232
  c1377 : ¬ v 229 ∨ v 77
  c1379 : ¬ v 229 ∨ ¬ v 38 ∨ v 11
  c1380 : ¬ v 229 ∨ ¬ v 73 ∨ v 12
  c1381 : ¬ v 229 ∨ ¬ v 74 ∨ v 18
  c1382 : ¬ v 229 ∨ ¬ v 75 ∨ v 24
  c1383 : ¬ v 229 ∨ ¬ v 76 ∨ v 30
  c1384 : ¬ v 230 ∨ v 82
  c1391 : ¬ v 231 ∨ v 87
  c1392 : ¬ v 231 ∨ ¬ v 60
  c1393 : ¬ v 231 ∨ ¬ v 54 ∨ v 11
  c1394 : ¬ v 231 ∨ ¬ v 83 ∨ v 12
  c1395 : ¬ v 231 ∨ ¬ v 84 ∨ v 18
  c1396 : ¬ v 231 ∨ ¬ v 85 ∨ v 24
  c1397 : ¬ v 231 ∨ ¬ v 86 ∨ v 30
  c1398 : ¬ v 232 ∨ v 92
  c1399 : ¬ v 232 ∨ ¬ v 68
  c1400 : ¬ v 232 ∨ ¬ v 62 ∨ v 11
  c1401 : ¬ v 232 ∨ ¬ v 88 ∨ v 12
  c1402 : ¬ v 232 ∨ ¬ v 89 ∨ v 18
  c1403 : ¬ v 232 ∨ ¬ v 90 ∨ v 24
  c1404 : ¬ v 232 ∨ ¬ v 91 ∨ v 30
  c1405 : ¬ v 233 ∨ v 77
  c1406 : ¬ v 233 ∨ ¬ v 38
  c1413 : ¬ v 234 ∨ v 82
  c1421 : ¬ v 235 ∨ v 87
  c1422 : ¬ v 235 ∨ ¬ v 54
  c1423 : ¬ v 235 ∨ ¬ v 55 ∨ v 1
  c1424 : ¬ v 235 ∨ ¬ v 56 ∨ v 2
  c1425 : ¬ v 235 ∨ ¬ v 57 ∨ v 5
  c1426 : ¬ v 235 ∨ ¬ v 58 ∨ v 7
  c1427 : ¬ v 235 ∨ ¬ v 59 ∨ v 9
  c1428 : ¬ v 235 ∨ ¬ v 60 ∨ v 11
  c1429 : ¬ v 236 ∨ v 92
  c1430 : ¬ v 236 ∨ ¬ v 62
  c1431 : ¬ v 236 ∨ ¬ v 63 ∨ v 1
  c1434 : ¬ v 236 ∨ ¬ v 66 ∨ v 7
  c1435 : ¬ v 236 ∨ ¬ v 67 ∨ v 9
  c1436 : ¬ v 236 ∨ ¬ v 68 ∨ v 11
  c1437 : v 11 ∨ v 233 ∨ v 234 ∨ v 235 ∨ v 236
  c1438 : ¬ v 237 ∨ v 77
  c1439 : ¬ v 237 ∨ ¬ v 73
  c1446 : ¬ v 238 ∨ v 82
  c1454 : ¬ v 239 ∨ v 87
  c1455 : ¬ v 239 ∨ ¬ v 83
  c1456 : ¬ v 239 ∨ ¬ v 55 ∨ v 3
  c1457 : ¬ v 239 ∨ ¬ v 56 ∨ v 4
  c1458 : ¬ v 239 ∨ ¬ v 57 ∨ v 6
  c1459 : ¬ v 239 ∨ ¬ v 58 ∨ v 8
  c1460 : ¬ v 239 ∨ ¬ v 59 ∨ v 10
  c1461 : ¬ v 239 ∨ ¬ v 60 ∨ v 12
  c1462 : ¬ v 240 ∨ v 92
  c1463 : ¬ v 240 ∨ ¬ v 88
  c1464 : ¬ v 240 ∨ ¬ v 63 ∨ v 3
  c1465 : ¬ v 240 ∨ ¬ v 64 ∨ v 4
  c1466 : ¬ v 240 ∨ ¬ v 65 ∨ v 6
  c1467 : ¬ v 240 ∨ ¬ v 66 ∨ v 8
  c1468 : ¬ v 240 ∨ ¬ v 67 ∨ v 10
  c1469 : ¬ v 240 ∨ ¬ v 68 ∨ v 12
  c1470 : v 12 ∨ v 237 ∨ v 238 ∨ v 239 ∨ v 240
  c1471 : ¬ v 241 ∨ v 77
  c1472 : ¬ v 241 ∨ ¬ v 74
  c1479 : ¬ v 242 ∨ v 82
  c1487 : ¬ v 243 ∨ v 87
  c1488 : ¬ v 243 ∨ ¬ v 84
  c1489 : ¬ v 243 ∨ ¬ v 55 ∨ v 13
  c1490 : ¬ v 243 ∨ ¬ v 56 ∨ v 14
  c1491 : ¬ v 243 ∨ ¬ v 57 ∨ v 15
  c1493 : ¬ v 243 ∨ ¬ v 59 ∨ v 17

structure Input11 (v : Nat → Prop) : Prop where
  c1494 : ¬ v 243 ∨ ¬ v 60 ∨ v 18
  c1495 : ¬ v 244 ∨ v 92
  c1496 : ¬ v 244 ∨ ¬ v 89
  c1497 : ¬ v 244 ∨ ¬ v 63 ∨ v 13
  c1499 : ¬ v 244 ∨ ¬ v 65 ∨ v 15
  c1502 : ¬ v 244 ∨ ¬ v 68 ∨ v 18
  c1503 : v 18 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244
  c1504 : ¬ v 245 ∨ v 77
  c1505 : ¬ v 245 ∨ ¬ v 75
  c1512 : ¬ v 246 ∨ v 82
  c1520 : ¬ v 247 ∨ v 87
  c1523 : ¬ v 247 ∨ ¬ v 56 ∨ v 20
  c1525 : ¬ v 247 ∨ ¬ v 58 ∨ v 22
  c1528 : ¬ v 248 ∨ v 92
  c1529 : ¬ v 248 ∨ ¬ v 90
  c1530 : ¬ v 248 ∨ ¬ v 63 ∨ v 19
  c1531 : ¬ v 248 ∨ ¬ v 64 ∨ v 20
  c1535 : ¬ v 248 ∨ ¬ v 68 ∨ v 24
  c1536 : v 24 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248
  c1537 : ¬ v 249 ∨ v 77
  c1538 : ¬ v 249 ∨ ¬ v 76
  c1545 : ¬ v 250 ∨ v 82
  c1553 : ¬ v 251 ∨ v 87
  c1554 : ¬ v 251 ∨ ¬ v 86
  c1556 : ¬ v 251 ∨ ¬ v 56 ∨ v 26
  c1558 : ¬ v 251 ∨ ¬ v 58 ∨ v 28
  c1559 : ¬ v 251 ∨ ¬ v 59 ∨ v 29
  c1561 : ¬ v 252 ∨ v 92
  c1562 : ¬ v 252 ∨ ¬ v 91
  c1563 : ¬ v 252 ∨ ¬ v 63 ∨ v 25
  c1566 : ¬ v 252 ∨ ¬ v 66 ∨ v 28
  c1568 : ¬ v 252 ∨ ¬ v 68 ∨ v 30
  c1569 : v 30 ∨ v 249 ∨ v 250 ∨ v 251 ∨ v 252
  c1570 : ¬ v 39
  c1571 : ¬ v 253 ∨ v 39
  c1578 : ¬ v 254 ∨ v 47
  c1585 : ¬ v 255 ∨ v 55
  c1586 : ¬ v 255 ∨ ¬ v 54
  c1587 : ¬ v 255 ∨ ¬ v 83
  c1588 : ¬ v 255 ∨ ¬ v 84
  c1589 : ¬ v 255 ∨ ¬ v 85
  c1590 : ¬ v 255 ∨ ¬ v 86
  c1591 : ¬ v 255 ∨ ¬ v 87
  c1592 : ¬ v 256 ∨ v 63
  c1593 : ¬ v 256 ∨ ¬ v 62
  c1594 : ¬ v 256 ∨ ¬ v 88
  c1595 : ¬ v 256 ∨ ¬ v 89
  c1596 : ¬ v 256 ∨ ¬ v 90
  c1597 : ¬ v 256 ∨ ¬ v 91
  c1598 : ¬ v 256 ∨ ¬ v 92
  c1599 : v 253 ∨ v 254 ∨ v 255 ∨ v 256
  c1600 : v 257 ∨ v 258 ∨ v 259 ∨ v 260
  c1601 : ¬ v 257 ∨ v 39
  c1608 : ¬ v 258 ∨ v 47
  c1610 : ¬ v 258 ∨ ¬ v 48 ∨ v 2
  c1611 : ¬ v 258 ∨ ¬ v 49 ∨ v 5
  c1612 : ¬ v 258 ∨ ¬ v 50 ∨ v 7
  c1613 : ¬ v 258 ∨ ¬ v 51 ∨ v 9
  c1614 : ¬ v 258 ∨ ¬ v 52 ∨ v 11
  c1615 : ¬ v 259 ∨ v 55
  c1616 : ¬ v 259 ∨ ¬ v 54
  c1617 : ¬ v 259 ∨ ¬ v 56 ∨ v 2
  c1618 : ¬ v 259 ∨ ¬ v 57 ∨ v 5
  c1619 : ¬ v 259 ∨ ¬ v 58 ∨ v 7
  c1620 : ¬ v 259 ∨ ¬ v 59 ∨ v 9
  c1621 : ¬ v 259 ∨ ¬ v 60 ∨ v 11
  c1622 : ¬ v 260 ∨ v 63
  c1623 : ¬ v 260 ∨ ¬ v 62
  c1624 : ¬ v 260 ∨ ¬ v 64 ∨ v 2
  c1625 : ¬ v 260 ∨ ¬ v 65 ∨ v 5
  c1626 : ¬ v 260 ∨ ¬ v 66 ∨ v 7
  c1627 : ¬ v 260 ∨ ¬ v 67 ∨ v 9
  c1628 : ¬ v 260 ∨ ¬ v 68 ∨ v 11
  c1629 : ¬ v 261 ∨ v 39
  c1637 : ¬ v 262 ∨ v 47
  c1638 : ¬ v 262 ∨ ¬ v 48
  c1645 : ¬ v 263 ∨ v 55
  c1646 : ¬ v 263 ∨ ¬ v 56
  c1648 : ¬ v 263 ∨ ¬ v 83 ∨ v 4
  c1652 : ¬ v 263 ∨ ¬ v 87 ∨ v 32

structure Input12 (v : Nat → Prop) : Prop where
  c1653 : ¬ v 264 ∨ v 63
  c1654 : ¬ v 264 ∨ ¬ v 64
  c1655 : ¬ v 264 ∨ ¬ v 62 ∨ v 2
  c1656 : ¬ v 264 ∨ ¬ v 88 ∨ v 4
  c1657 : ¬ v 264 ∨ ¬ v 89 ∨ v 14
  c1660 : ¬ v 264 ∨ ¬ v 92 ∨ v 32
  c1661 : v 2 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264
  c1662 : ¬ v 265 ∨ v 39
  c1670 : ¬ v 266 ∨ v 47
  c1671 : ¬ v 266 ∨ ¬ v 49
  c1678 : ¬ v 267 ∨ v 55
  c1679 : ¬ v 267 ∨ ¬ v 57
  c1680 : ¬ v 267 ∨ ¬ v 54 ∨ v 5
  c1681 : ¬ v 267 ∨ ¬ v 83 ∨ v 6
  c1682 : ¬ v 267 ∨ ¬ v 84 ∨ v 15
  c1683 : ¬ v 267 ∨ ¬ v 85 ∨ v 21
  c1685 : ¬ v 267 ∨ ¬ v 87 ∨ v 33
  c1686 : ¬ v 268 ∨ v 63
  c1687 : ¬ v 268 ∨ ¬ v 65
  c1688 : ¬ v 268 ∨ ¬ v 62 ∨ v 5
  c1690 : ¬ v 268 ∨ ¬ v 89 ∨ v 15
  c1692 : ¬ v 268 ∨ ¬ v 91 ∨ v 27
  c1694 : v 5 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268
  c1695 : ¬ v 269 ∨ v 39
  c1703 : ¬ v 270 ∨ v 47
  c1704 : ¬ v 270 ∨ ¬ v 50
  c1711 : ¬ v 271 ∨ v 55
  c1712 : ¬ v 271 ∨ ¬ v 58
  c1716 : ¬ v 271 ∨ ¬ v 85 ∨ v 22
  c1719 : ¬ v 272 ∨ v 63
  c1720 : ¬ v 272 ∨ ¬ v 66
  c1722 : ¬ v 272 ∨ ¬ v 88 ∨ v 8
  c1724 : ¬ v 272 ∨ ¬ v 90 ∨ v 22
  c1727 : v 7 ∨ v 269 ∨ v 270 ∨ v 271 ∨ v 272
  c1728 : ¬ v 273 ∨ v 39
  c1736 : ¬ v 274 ∨ v 47
  c1737 : ¬ v 274 ∨ ¬ v 51
  c1744 : ¬ v 275 ∨ v 55
  c1745 : ¬ v 275 ∨ ¬ v 59
  c1747 : ¬ v 275 ∨ ¬ v 83 ∨ v 10
  c1748 : ¬ v 275 ∨ ¬ v 84 ∨ v 17
  c1750 : ¬ v 275 ∨ ¬ v 86 ∨ v 29
  c1751 : ¬ v 275 ∨ ¬ v 87 ∨ v 35
  c1752 : ¬ v 276 ∨ v 63
  c1753 : ¬ v 276 ∨ ¬ v 67
  c1754 : ¬ v 276 ∨ ¬ v 62 ∨ v 9
  c1755 : ¬ v 276 ∨ ¬ v 88 ∨ v 10
  c1758 : ¬ v 276 ∨ ¬ v 91 ∨ v 29
  c1759 : ¬ v 276 ∨ ¬ v 92 ∨ v 35
  c1760 : v 9 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276
  c1761 : ¬ v 277 ∨ v 39
  c1769 : ¬ v 278 ∨ v 47
  c1770 : ¬ v 278 ∨ ¬ v 52
  c1777 : ¬ v 279 ∨ v 55
  c1778 : ¬ v 279 ∨ ¬ v 60
  c1784 : ¬ v 279 ∨ ¬ v 87 ∨ v 36
  c1785 : ¬ v 280 ∨ v 63
  c1786 : ¬ v 280 ∨ ¬ v 68
  c1787 : ¬ v 280 ∨ ¬ v 62 ∨ v 11
  c1788 : ¬ v 280 ∨ ¬ v 88 ∨ v 12
  c1792 : ¬ v 280 ∨ ¬ v 92 ∨ v 36
  c1793 : v 11 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280
  c1794 : ¬ v 40
  c1795 : ¬ v 281 ∨ v 40
  c1802 : ¬ v 282 ∨ v 48
  c1809 : ¬ v 283 ∨ v 56
  c1810 : ¬ v 283 ∨ ¬ v 54
  c1811 : ¬ v 283 ∨ ¬ v 83
  c1812 : ¬ v 283 ∨ ¬ v 84
  c1813 : ¬ v 283 ∨ ¬ v 85
  c1814 : ¬ v 283 ∨ ¬ v 86
  c1815 : ¬ v 283 ∨ ¬ v 87
  c1816 : ¬ v 284 ∨ v 64
  c1817 : ¬ v 284 ∨ ¬ v 62
  c1818 : ¬ v 284 ∨ ¬ v 88
  c1819 : ¬ v 284 ∨ ¬ v 89
  c1820 : ¬ v 284 ∨ ¬ v 90
  c1821 : ¬ v 284 ∨ ¬ v 91
  c1822 : ¬ v 284 ∨ ¬ v 92
  c1823 : v 281 ∨ v 282 ∨ v 283 ∨ v 284

structure Input13 (v : Nat → Prop) : Prop where
  c1824 : v 285 ∨ v 286 ∨ v 287 ∨ v 288
  c1825 : ¬ v 285 ∨ v 40
  c1832 : ¬ v 286 ∨ v 48
  c1834 : ¬ v 286 ∨ ¬ v 47 ∨ v 3
  c1835 : ¬ v 286 ∨ ¬ v 49 ∨ v 6
  c1836 : ¬ v 286 ∨ ¬ v 50 ∨ v 8
  c1837 : ¬ v 286 ∨ ¬ v 51 ∨ v 10
  c1838 : ¬ v 286 ∨ ¬ v 52 ∨ v 12
  c1839 : ¬ v 287 ∨ v 56
  c1840 : ¬ v 287 ∨ ¬ v 83
  c1841 : ¬ v 287 ∨ ¬ v 55 ∨ v 3
  c1842 : ¬ v 287 ∨ ¬ v 57 ∨ v 6
  c1843 : ¬ v 287 ∨ ¬ v 58 ∨ v 8
  c1844 : ¬ v 287 ∨ ¬ v 59 ∨ v 10
  c1845 : ¬ v 287 ∨ ¬ v 60 ∨ v 12
  c1846 : ¬ v 288 ∨ v 64
  c1847 : ¬ v 288 ∨ ¬ v 88
  c1848 : ¬ v 288 ∨ ¬ v 63 ∨ v 3
  c1849 : ¬ v 288 ∨ ¬ v 65 ∨ v 6
  c1850 : ¬ v 288 ∨ ¬ v 66 ∨ v 8
  c1851 : ¬ v 288 ∨ ¬ v 67 ∨ v 10
  c1852 : ¬ v 288 ∨ ¬ v 68 ∨ v 12
  c1853 : ¬ v 289 ∨ v 40
  c1861 : ¬ v 290 ∨ v 48
  c1862 : ¬ v 290 ∨ ¬ v 47
  c1869 : ¬ v 291 ∨ v 56
  c1870 : ¬ v 291 ∨ ¬ v 55
  c1871 : ¬ v 291 ∨ ¬ v 54 ∨ v 1
  c1875 : ¬ v 291 ∨ ¬ v 86 ∨ v 25
  c1876 : ¬ v 291 ∨ ¬ v 87 ∨ v 31
  c1877 : ¬ v 292 ∨ v 64
  c1878 : ¬ v 292 ∨ ¬ v 63
  c1879 : ¬ v 292 ∨ ¬ v 62 ∨ v 1
  c1885 : v 3 ∨ v 289 ∨ v 290 ∨ v 291 ∨ v 292
  c1886 : ¬ v 293 ∨ v 40
  c1894 : ¬ v 294 ∨ v 48
  c1895 : ¬ v 294 ∨ ¬ v 49
  c1902 : ¬ v 295 ∨ v 56
  c1903 : ¬ v 295 ∨ ¬ v 57
  c1904 : ¬ v 295 ∨ ¬ v 54 ∨ v 5
  c1905 : ¬ v 295 ∨ ¬ v 83 ∨ v 6
  c1906 : ¬ v 295 ∨ ¬ v 84 ∨ v 15
  c1910 : ¬ v 296 ∨ v 64
  c1911 : ¬ v 296 ∨ ¬ v 65
  c1913 : ¬ v 296 ∨ ¬ v 88 ∨ v 6
  c1914 : ¬ v 296 ∨ ¬ v 89 ∨ v 15
  c1917 : ¬ v 296 ∨ ¬ v 92 ∨ v 33
  c1918 : v 6 ∨ v 293 ∨ v 294 ∨ v 295 ∨ v 296
  c1919 : ¬ v 297 ∨ v 40
  c1927 : ¬ v 298 ∨ v 48
  c1928 : ¬ v 298 ∨ ¬ v 50
  c1935 : ¬ v 299 ∨ v 56
  c1936 : ¬ v 299 ∨ ¬ v 58
  c1937 : ¬ v 299 ∨ ¬ v 54 ∨ v 7
  c1943 : ¬ v 300 ∨ v 64
  c1944 : ¬ v 300 ∨ ¬ v 66
  c1945 : ¬ v 300 ∨ ¬ v 62 ∨ v 7
  c1948 : ¬ v 300 ∨ ¬ v 90 ∨ v 22
  c1951 : v 8 ∨ v 297 ∨ v 298 ∨ v 299 ∨ v 300
  c1952 : ¬ v 301 ∨ v 40
  c1960 : ¬ v 302 ∨ v 48
  c1961 : ¬ v 302 ∨ ¬ v 51
  c1968 : ¬ v 303 ∨ v 56
  c1969 : ¬ v 303 ∨ ¬ v 59
  c1970 : ¬ v 303 ∨ ¬ v 54 ∨ v 9
  c1971 : ¬ v 303 ∨ ¬ v 83 ∨ v 10
  c1972 : ¬ v 303 ∨ ¬ v 84 ∨ v 17
  c1974 : ¬ v 303 ∨ ¬ v 86 ∨ v 29
  c1975 : ¬ v 303 ∨ ¬ v 87 ∨ v 35
  c1976 : ¬ v 304 ∨ v 64
  c1977 : ¬ v 304 ∨ ¬ v 67
  c1982 : ¬ v 304 ∨ ¬ v 91 ∨ v 29
  c1984 : v 10 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304
  c1985 : ¬ v 305 ∨ v 40
  c1993 : ¬ v 306 ∨ v 48
  c1994 : ¬ v 306 ∨ ¬ v 52
  c2001 : ¬ v 307 ∨ v 56
  c2002 : ¬ v 307 ∨ ¬ v 60
  c2003 : ¬ v 307 ∨ ¬ v 54 ∨ v 11
  c2005 : ¬ v 307 ∨ ¬ v 84 ∨ v 18

structure Input14 (v : Nat → Prop) : Prop where
  c2008 : ¬ v 307 ∨ ¬ v 87 ∨ v 36
  c2009 : ¬ v 308 ∨ v 64
  c2010 : ¬ v 308 ∨ ¬ v 68
  c2011 : ¬ v 308 ∨ ¬ v 62 ∨ v 11
  c2015 : ¬ v 308 ∨ ¬ v 91 ∨ v 30
  c2016 : ¬ v 308 ∨ ¬ v 92 ∨ v 36
  c2017 : v 12 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308
  c2018 : ¬ v 41
  c2019 : ¬ v 309 ∨ v 41
  c2026 : ¬ v 310 ∨ v 49
  c2033 : ¬ v 311 ∨ v 57
  c2034 : ¬ v 311 ∨ ¬ v 54
  c2035 : ¬ v 311 ∨ ¬ v 83
  c2036 : ¬ v 311 ∨ ¬ v 84
  c2037 : ¬ v 311 ∨ ¬ v 85
  c2038 : ¬ v 311 ∨ ¬ v 86
  c2039 : ¬ v 311 ∨ ¬ v 87
  c2040 : ¬ v 312 ∨ v 65
  c2041 : ¬ v 312 ∨ ¬ v 62
  c2042 : ¬ v 312 ∨ ¬ v 88
  c2043 : ¬ v 312 ∨ ¬ v 89
  c2044 : ¬ v 312 ∨ ¬ v 90
  c2045 : ¬ v 312 ∨ ¬ v 91
  c2046 : ¬ v 312 ∨ ¬ v 92
  c2047 : v 309 ∨ v 310 ∨ v 311 ∨ v 312
  c2048 : v 313 ∨ v 314 ∨ v 315 ∨ v 316
  c2049 : ¬ v 313 ∨ v 41
  c2056 : ¬ v 314 ∨ v 49
  c2058 : ¬ v 314 ∨ ¬ v 47 ∨ v 13
  c2059 : ¬ v 314 ∨ ¬ v 48 ∨ v 14
  c2060 : ¬ v 314 ∨ ¬ v 50 ∨ v 16
  c2061 : ¬ v 314 ∨ ¬ v 51 ∨ v 17
  c2062 : ¬ v 314 ∨ ¬ v 52 ∨ v 18
  c2063 : ¬ v 315 ∨ v 57
  c2064 : ¬ v 315 ∨ ¬ v 84
  c2065 : ¬ v 315 ∨ ¬ v 55 ∨ v 13
  c2066 : ¬ v 315 ∨ ¬ v 56 ∨ v 14
  c2067 : ¬ v 315 ∨ ¬ v 58 ∨ v 16
  c2068 : ¬ v 315 ∨ ¬ v 59 ∨ v 17
  c2069 : ¬ v 315 ∨ ¬ v 60 ∨ v 18
  c2070 : ¬ v 316 ∨ v 65
  c2071 : ¬ v 316 ∨ ¬ v 89
  c2072 : ¬ v 316 ∨ ¬ v 63 ∨ v 13
  c2073 : ¬ v 316 ∨ ¬ v 64 ∨ v 14
  c2074 : ¬ v 316 ∨ ¬ v 66 ∨ v 16
  c2075 : ¬ v 316 ∨ ¬ v 67 ∨ v 17
  c2076 : ¬ v 316 ∨ ¬ v 68 ∨ v 18
  c2077 : ¬ v 317 ∨ v 41
  c2085 : ¬ v 318 ∨ v 49
  c2086 : ¬ v 318 ∨ ¬ v 47
  c2093 : ¬ v 319 ∨ v 57
  c2094 : ¬ v 319 ∨ ¬ v 55
  c2095 : ¬ v 319 ∨ ¬ v 54 ∨ v 1
  c2096 : ¬ v 319 ∨ ¬ v 83 ∨ v 3
  c2098 : ¬ v 319 ∨ ¬ v 85 ∨ v 19
  c2099 : ¬ v 319 ∨ ¬ v 86 ∨ v 25
  c2100 : ¬ v 319 ∨ ¬ v 87 ∨ v 31
  c2101 : ¬ v 320 ∨ v 65
  c2102 : ¬ v 320 ∨ ¬ v 63
  c2103 : ¬ v 320 ∨ ¬ v 62 ∨ v 1
  c2104 : ¬ v 320 ∨ ¬ v 88 ∨ v 3
  c2107 : ¬ v 320 ∨ ¬ v 91 ∨ v 25
  c2108 : ¬ v 320 ∨ ¬ v 92 ∨ v 31
  c2109 : v 13 ∨ v 317 ∨ v 318 ∨ v 319 ∨ v 320
  c2110 : ¬ v 321 ∨ v 41
  c2118 : ¬ v 322 ∨ v 49
  c2119 : ¬ v 322 ∨ ¬ v 48
  c2126 : ¬ v 323 ∨ v 57
  c2127 : ¬ v 323 ∨ ¬ v 56
  c2129 : ¬ v 323 ∨ ¬ v 83 ∨ v 4
  c2131 : ¬ v 323 ∨ ¬ v 85 ∨ v 20
  c2133 : ¬ v 323 ∨ ¬ v 87 ∨ v 32
  c2134 : ¬ v 324 ∨ v 65
  c2135 : ¬ v 324 ∨ ¬ v 64
  c2136 : ¬ v 324 ∨ ¬ v 62 ∨ v 2
  c2137 : ¬ v 324 ∨ ¬ v 88 ∨ v 4
  c2141 : ¬ v 324 ∨ ¬ v 92 ∨ v 32
  c2142 : v 14 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324
  c2143 : ¬ v 325 ∨ v 41
  c2151 : ¬ v 326 ∨ v 49

structure Input15 (v : Nat → Prop) : Prop where
  c2152 : ¬ v 326 ∨ ¬ v 50
  c2159 : ¬ v 327 ∨ v 57
  c2160 : ¬ v 327 ∨ ¬ v 58
  c2161 : ¬ v 327 ∨ ¬ v 54 ∨ v 7
  c2164 : ¬ v 327 ∨ ¬ v 85 ∨ v 22
  c2167 : ¬ v 328 ∨ v 65
  c2168 : ¬ v 328 ∨ ¬ v 66
  c2173 : ¬ v 328 ∨ ¬ v 91 ∨ v 28
  c2174 : ¬ v 328 ∨ ¬ v 92 ∨ v 34
  c2175 : v 16 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328
  c2176 : ¬ v 329 ∨ v 41
  c2184 : ¬ v 330 ∨ v 49
  c2185 : ¬ v 330 ∨ ¬ v 51
  c2192 : ¬ v 331 ∨ v 57
  c2193 : ¬ v 331 ∨ ¬ v 59
  c2195 : ¬ v 331 ∨ ¬ v 83 ∨ v 10
  c2196 : ¬ v 331 ∨ ¬ v 84 ∨ v 17
  c2198 : ¬ v 331 ∨ ¬ v 86 ∨ v 29
  c2199 : ¬ v 331 ∨ ¬ v 87 ∨ v 35
  c2200 : ¬ v 332 ∨ v 65
  c2201 : ¬ v 332 ∨ ¬ v 67
  c2202 : ¬ v 332 ∨ ¬ v 62 ∨ v 9
  c2203 : ¬ v 332 ∨ ¬ v 88 ∨ v 10
  c2204 : ¬ v 332 ∨ ¬ v 89 ∨ v 17
  c2205 : ¬ v 332 ∨ ¬ v 90 ∨ v 23
  c2206 : ¬ v 332 ∨ ¬ v 91 ∨ v 29
  c2208 : v 17 ∨ v 329 ∨ v 330 ∨ v 331 ∨ v 332
  c2209 : ¬ v 333 ∨ v 41
  c2217 : ¬ v 334 ∨ v 49
  c2218 : ¬ v 334 ∨ ¬ v 52
  c2225 : ¬ v 335 ∨ v 57
  c2226 : ¬ v 335 ∨ ¬ v 60
  c2228 : ¬ v 335 ∨ ¬ v 83 ∨ v 12
  c2230 : ¬ v 335 ∨ ¬ v 85 ∨ v 24
  c2231 : ¬ v 335 ∨ ¬ v 86 ∨ v 30
  c2232 : ¬ v 335 ∨ ¬ v 87 ∨ v 36
  c2233 : ¬ v 336 ∨ v 65
  c2234 : ¬ v 336 ∨ ¬ v 68
  c2236 : ¬ v 336 ∨ ¬ v 88 ∨ v 12
  c2239 : ¬ v 336 ∨ ¬ v 91 ∨ v 30
  c2240 : ¬ v 336 ∨ ¬ v 92 ∨ v 36
  c2241 : v 18 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336
  c2242 : ¬ v 42
  c2243 : ¬ v 337 ∨ v 42
  c2250 : ¬ v 338 ∨ v 50
  c2257 : ¬ v 339 ∨ v 58
  c2258 : ¬ v 339 ∨ ¬ v 54
  c2259 : ¬ v 339 ∨ ¬ v 83
  c2260 : ¬ v 339 ∨ ¬ v 84
  c2261 : ¬ v 339 ∨ ¬ v 85
  c2262 : ¬ v 339 ∨ ¬ v 86
  c2263 : ¬ v 339 ∨ ¬ v 87
  c2264 : ¬ v 340 ∨ v 66
  c2265 : ¬ v 340 ∨ ¬ v 62
  c2266 : ¬ v 340 ∨ ¬ v 88
  c2267 : ¬ v 340 ∨ ¬ v 89
  c2268 : ¬ v 340 ∨ ¬ v 90
  c2269 : ¬ v 340 ∨ ¬ v 91
  c2270 : ¬ v 340 ∨ ¬ v 92
  c2271 : v 337 ∨ v 338 ∨ v 339 ∨ v 340
  c2272 : v 341 ∨ v 342 ∨ v 343 ∨ v 344
  c2273 : ¬ v 341 ∨ v 42
  c2280 : ¬ v 342 ∨ v 50
  c2282 : ¬ v 342 ∨ ¬ v 47 ∨ v 19
  c2283 : ¬ v 342 ∨ ¬ v 48 ∨ v 20
  c2284 : ¬ v 342 ∨ ¬ v 49 ∨ v 21
  c2285 : ¬ v 342 ∨ ¬ v 51 ∨ v 23
  c2286 : ¬ v 342 ∨ ¬ v 52 ∨ v 24
  c2287 : ¬ v 343 ∨ v 58
  c2288 : ¬ v 343 ∨ ¬ v 85
  c2289 : ¬ v 343 ∨ ¬ v 55 ∨ v 19
  c2290 : ¬ v 343 ∨ ¬ v 56 ∨ v 20
  c2291 : ¬ v 343 ∨ ¬ v 57 ∨ v 21
  c2292 : ¬ v 343 ∨ ¬ v 59 ∨ v 23
  c2293 : ¬ v 343 ∨ ¬ v 60 ∨ v 24
  c2294 : ¬ v 344 ∨ v 66
  c2295 : ¬ v 344 ∨ ¬ v 90
  c2296 : ¬ v 344 ∨ ¬ v 63 ∨ v 19
  c2297 : ¬ v 344 ∨ ¬ v 64 ∨ v 20
  c2298 : ¬ v 344 ∨ ¬ v 65 ∨ v 21

structure Input16 (v : Nat → Prop) : Prop where
  c2299 : ¬ v 344 ∨ ¬ v 67 ∨ v 23
  c2300 : ¬ v 344 ∨ ¬ v 68 ∨ v 24
  c2301 : ¬ v 345 ∨ v 42
  c2309 : ¬ v 346 ∨ v 50
  c2310 : ¬ v 346 ∨ ¬ v 47
  c2317 : ¬ v 347 ∨ v 58
  c2318 : ¬ v 347 ∨ ¬ v 55
  c2319 : ¬ v 347 ∨ ¬ v 54 ∨ v 1
  c2320 : ¬ v 347 ∨ ¬ v 83 ∨ v 3
  c2321 : ¬ v 347 ∨ ¬ v 84 ∨ v 13
  c2323 : ¬ v 347 ∨ ¬ v 86 ∨ v 25
  c2324 : ¬ v 347 ∨ ¬ v 87 ∨ v 31
  c2325 : ¬ v 348 ∨ v 66
  c2326 : ¬ v 348 ∨ ¬ v 63
  c2327 : ¬ v 348 ∨ ¬ v 62 ∨ v 1
  c2328 : ¬ v 348 ∨ ¬ v 88 ∨ v 3
  c2329 : ¬ v 348 ∨ ¬ v 89 ∨ v 13
  c2331 : ¬ v 348 ∨ ¬ v 91 ∨ v 25
  c2333 : v 19 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348
  c2334 : ¬ v 349 ∨ v 42
  c2342 : ¬ v 350 ∨ v 50
  c2343 : ¬ v 350 ∨ ¬ v 48
  c2350 : ¬ v 351 ∨ v 58
  c2351 : ¬ v 351 ∨ ¬ v 56
  c2352 : ¬ v 351 ∨ ¬ v 54 ∨ v 2
  c2353 : ¬ v 351 ∨ ¬ v 83 ∨ v 4
  c2357 : ¬ v 351 ∨ ¬ v 87 ∨ v 32
  c2358 : ¬ v 352 ∨ v 66
  c2359 : ¬ v 352 ∨ ¬ v 64
  c2360 : ¬ v 352 ∨ ¬ v 62 ∨ v 2
  c2361 : ¬ v 352 ∨ ¬ v 88 ∨ v 4
  c2362 : ¬ v 352 ∨ ¬ v 89 ∨ v 14
  c2366 : v 20 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352
  c2367 : ¬ v 353 ∨ v 42
  c2375 : ¬ v 354 ∨ v 50
  c2376 : ¬ v 354 ∨ ¬ v 49
  c2383 : ¬ v 355 ∨ v 58
  c2384 : ¬ v 355 ∨ ¬ v 57
  c2385 : ¬ v 355 ∨ ¬ v 54 ∨ v 5
  c2386 : ¬ v 355 ∨ ¬ v 83 ∨ v 6
  c2387 : ¬ v 355 ∨ ¬ v 84 ∨ v 15
  c2390 : ¬ v 355 ∨ ¬ v 87 ∨ v 33
  c2391 : ¬ v 356 ∨ v 66
  c2392 : ¬ v 356 ∨ ¬ v 65
  c2393 : ¬ v 356 ∨ ¬ v 62 ∨ v 5
  c2395 : ¬ v 356 ∨ ¬ v 89 ∨ v 15
  c2398 : ¬ v 356 ∨ ¬ v 92 ∨ v 33
  c2399 : v 21 ∨ v 353 ∨ v 354 ∨ v 355 ∨ v 356
  c2400 : ¬ v 357 ∨ v 42
  c2408 : ¬ v 358 ∨ v 50
  c2409 : ¬ v 358 ∨ ¬ v 51
  c2416 : ¬ v 359 ∨ v 58
  c2417 : ¬ v 359 ∨ ¬ v 59
  c2418 : ¬ v 359 ∨ ¬ v 54 ∨ v 9
  c2419 : ¬ v 359 ∨ ¬ v 83 ∨ v 10
  c2420 : ¬ v 359 ∨ ¬ v 84 ∨ v 17
  c2421 : ¬ v 359 ∨ ¬ v 85 ∨ v 23
  c2422 : ¬ v 359 ∨ ¬ v 86 ∨ v 29
  c2423 : ¬ v 359 ∨ ¬ v 87 ∨ v 35
  c2424 : ¬ v 360 ∨ v 66
  c2425 : ¬ v 360 ∨ ¬ v 67
  c2426 : ¬ v 360 ∨ ¬ v 62 ∨ v 9
  c2427 : ¬ v 360 ∨ ¬ v 88 ∨ v 10
  c2428 : ¬ v 360 ∨ ¬ v 89 ∨ v 17
  c2430 : ¬ v 360 ∨ ¬ v 91 ∨ v 29
  c2431 : ¬ v 360 ∨ ¬ v 92 ∨ v 35
  c2432 : v 23 ∨ v 357 ∨ v 358 ∨ v 359 ∨ v 360
  c2433 : ¬ v 361 ∨ v 42
  c2441 : ¬ v 362 ∨ v 50
  c2442 : ¬ v 362 ∨ ¬ v 52
  c2449 : ¬ v 363 ∨ v 58
  c2450 : ¬ v 363 ∨ ¬ v 60
  c2452 : ¬ v 363 ∨ ¬ v 83 ∨ v 12
  c2455 : ¬ v 363 ∨ ¬ v 86 ∨ v 30
  c2456 : ¬ v 363 ∨ ¬ v 87 ∨ v 36
  c2457 : ¬ v 364 ∨ v 66
  c2458 : ¬ v 364 ∨ ¬ v 68
  c2461 : ¬ v 364 ∨ ¬ v 89 ∨ v 18
  c2462 : ¬ v 364 ∨ ¬ v 90 ∨ v 24
  c2463 : ¬ v 364 ∨ ¬ v 91 ∨ v 30

structure Input17 (v : Nat → Prop) : Prop where
  c2464 : ¬ v 364 ∨ ¬ v 92 ∨ v 36
  c2465 : v 24 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c2466 : ¬ v 43
  c2467 : ¬ v 365 ∨ v 43
  c2474 : ¬ v 366 ∨ v 51
  c2481 : ¬ v 367 ∨ v 59
  c2482 : ¬ v 367 ∨ ¬ v 54
  c2483 : ¬ v 367 ∨ ¬ v 83
  c2484 : ¬ v 367 ∨ ¬ v 84
  c2485 : ¬ v 367 ∨ ¬ v 85
  c2486 : ¬ v 367 ∨ ¬ v 86
  c2487 : ¬ v 367 ∨ ¬ v 87
  c2488 : ¬ v 368 ∨ v 67
  c2489 : ¬ v 368 ∨ ¬ v 62
  c2490 : ¬ v 368 ∨ ¬ v 88
  c2491 : ¬ v 368 ∨ ¬ v 89
  c2492 : ¬ v 368 ∨ ¬ v 90
  c2493 : ¬ v 368 ∨ ¬ v 91
  c2494 : ¬ v 368 ∨ ¬ v 92
  c2495 : v 365 ∨ v 366 ∨ v 367 ∨ v 368
  c2496 : v 369 ∨ v 370 ∨ v 371 ∨ v 372
  c2497 : ¬ v 369 ∨ v 43
  c2504 : ¬ v 370 ∨ v 51
  c2506 : ¬ v 370 ∨ ¬ v 47 ∨ v 25
  c2507 : ¬ v 370 ∨ ¬ v 48 ∨ v 26
  c2508 : ¬ v 370 ∨ ¬ v 49 ∨ v 27
  c2509 : ¬ v 370 ∨ ¬ v 50 ∨ v 28
  c2510 : ¬ v 370 ∨ ¬ v 52 ∨ v 30
  c2511 : ¬ v 371 ∨ v 59
  c2512 : ¬ v 371 ∨ ¬ v 86
  c2513 : ¬ v 371 ∨ ¬ v 55 ∨ v 25
  c2514 : ¬ v 371 ∨ ¬ v 56 ∨ v 26
  c2515 : ¬ v 371 ∨ ¬ v 57 ∨ v 27
  c2516 : ¬ v 371 ∨ ¬ v 58 ∨ v 28
  c2517 : ¬ v 371 ∨ ¬ v 60 ∨ v 30
  c2518 : ¬ v 372 ∨ v 67
  c2519 : ¬ v 372 ∨ ¬ v 91
  c2520 : ¬ v 372 ∨ ¬ v 63 ∨ v 25
  c2521 : ¬ v 372 ∨ ¬ v 64 ∨ v 26
  c2522 : ¬ v 372 ∨ ¬ v 65 ∨ v 27
  c2523 : ¬ v 372 ∨ ¬ v 66 ∨ v 28
  c2524 : ¬ v 372 ∨ ¬ v 68 ∨ v 30
  c2525 : ¬ v 373 ∨ v 43
  c2533 : ¬ v 374 ∨ v 51
  c2534 : ¬ v 374 ∨ ¬ v 47
  c2541 : ¬ v 375 ∨ v 59
  c2542 : ¬ v 375 ∨ ¬ v 55
  c2543 : ¬ v 375 ∨ ¬ v 54 ∨ v 1
  c2544 : ¬ v 375 ∨ ¬ v 83 ∨ v 3
  c2545 : ¬ v 375 ∨ ¬ v 84 ∨ v 13
  c2547 : ¬ v 375 ∨ ¬ v 86 ∨ v 25
  c2549 : ¬ v 376 ∨ v 67
  c2550 : ¬ v 376 ∨ ¬ v 63
  c2551 : ¬ v 376 ∨ ¬ v 62 ∨ v 1
  c2552 : ¬ v 376 ∨ ¬ v 88 ∨ v 3
  c2553 : ¬ v 376 ∨ ¬ v 89 ∨ v 13
  c2557 : v 25 ∨ v 373 ∨ v 374 ∨ v 375 ∨ v 376
  c2558 : ¬ v 377 ∨ v 43
  c2566 : ¬ v 378 ∨ v 51
  c2567 : ¬ v 378 ∨ ¬ v 48
  c2574 : ¬ v 379 ∨ v 59
  c2575 : ¬ v 379 ∨ ¬ v 56
  c2576 : ¬ v 379 ∨ ¬ v 54 ∨ v 2
  c2577 : ¬ v 379 ∨ ¬ v 83 ∨ v 4
  c2579 : ¬ v 379 ∨ ¬ v 85 ∨ v 20
  c2582 : ¬ v 380 ∨ v 67
  c2583 : ¬ v 380 ∨ ¬ v 64
  c2584 : ¬ v 380 ∨ ¬ v 62 ∨ v 2
  c2585 : ¬ v 380 ∨ ¬ v 88 ∨ v 4
  c2586 : ¬ v 380 ∨ ¬ v 89 ∨ v 14
  c2589 : ¬ v 380 ∨ ¬ v 92 ∨ v 32
  c2590 : v 26 ∨ v 377 ∨ v 378 ∨ v 379 ∨ v 380
  c2591 : ¬ v 381 ∨ v 43
  c2599 : ¬ v 382 ∨ v 51
  c2600 : ¬ v 382 ∨ ¬ v 49
  c2607 : ¬ v 383 ∨ v 59
  c2608 : ¬ v 383 ∨ ¬ v 57
  c2609 : ¬ v 383 ∨ ¬ v 54 ∨ v 5
  c2610 : ¬ v 383 ∨ ¬ v 83 ∨ v 6
  c2611 : ¬ v 383 ∨ ¬ v 84 ∨ v 15

structure Input18 (v : Nat → Prop) : Prop where
  c2612 : ¬ v 383 ∨ ¬ v 85 ∨ v 21
  c2615 : ¬ v 384 ∨ v 67
  c2616 : ¬ v 384 ∨ ¬ v 65
  c2617 : ¬ v 384 ∨ ¬ v 62 ∨ v 5
  c2618 : ¬ v 384 ∨ ¬ v 88 ∨ v 6
  c2619 : ¬ v 384 ∨ ¬ v 89 ∨ v 15
  c2621 : ¬ v 384 ∨ ¬ v 91 ∨ v 27
  c2622 : ¬ v 384 ∨ ¬ v 92 ∨ v 33
  c2623 : v 27 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384
  c2624 : ¬ v 385 ∨ v 43
  c2632 : ¬ v 386 ∨ v 51
  c2633 : ¬ v 386 ∨ ¬ v 50
  c2640 : ¬ v 387 ∨ v 59
  c2641 : ¬ v 387 ∨ ¬ v 58
  c2642 : ¬ v 387 ∨ ¬ v 54 ∨ v 7
  c2643 : ¬ v 387 ∨ ¬ v 83 ∨ v 8
  c2648 : ¬ v 388 ∨ v 67
  c2649 : ¬ v 388 ∨ ¬ v 66
  c2656 : v 28 ∨ v 385 ∨ v 386 ∨ v 387 ∨ v 388
  c2657 : ¬ v 389 ∨ v 43
  c2665 : ¬ v 390 ∨ v 51
  c2666 : ¬ v 390 ∨ ¬ v 52
  c2673 : ¬ v 391 ∨ v 59
  c2674 : ¬ v 391 ∨ ¬ v 60
  c2676 : ¬ v 391 ∨ ¬ v 83 ∨ v 12
  c2677 : ¬ v 391 ∨ ¬ v 84 ∨ v 18
  c2680 : ¬ v 391 ∨ ¬ v 87 ∨ v 36
  c2681 : ¬ v 392 ∨ v 67
  c2682 : ¬ v 392 ∨ ¬ v 68
  c2683 : ¬ v 392 ∨ ¬ v 62 ∨ v 11
  c2684 : ¬ v 392 ∨ ¬ v 88 ∨ v 12
  c2685 : ¬ v 392 ∨ ¬ v 89 ∨ v 18
  c2688 : ¬ v 392 ∨ ¬ v 92 ∨ v 36
  c2689 : v 30 ∨ v 389 ∨ v 390 ∨ v 391 ∨ v 392
  c2690 : ¬ v 44
  c2691 : ¬ v 393 ∨ v 44
  c2698 : ¬ v 394 ∨ v 52
  c2705 : ¬ v 395 ∨ v 60
  c2706 : ¬ v 395 ∨ ¬ v 54
  c2707 : ¬ v 395 ∨ ¬ v 83
  c2708 : ¬ v 395 ∨ ¬ v 84
  c2709 : ¬ v 395 ∨ ¬ v 85
  c2710 : ¬ v 395 ∨ ¬ v 86
  c2711 : ¬ v 395 ∨ ¬ v 87
  c2712 : ¬ v 396 ∨ v 68
  c2713 : ¬ v 396 ∨ ¬ v 62
  c2714 : ¬ v 396 ∨ ¬ v 88
  c2715 : ¬ v 396 ∨ ¬ v 89
  c2716 : ¬ v 396 ∨ ¬ v 90
  c2717 : ¬ v 396 ∨ ¬ v 91
  c2718 : ¬ v 396 ∨ ¬ v 92
  c2719 : v 393 ∨ v 394 ∨ v 395 ∨ v 396
  c2720 : v 397 ∨ v 398 ∨ v 399 ∨ v 400
  c2721 : ¬ v 397 ∨ v 44
  c2728 : ¬ v 398 ∨ v 52
  c2730 : ¬ v 398 ∨ ¬ v 47 ∨ v 31
  c2731 : ¬ v 398 ∨ ¬ v 48 ∨ v 32
  c2732 : ¬ v 398 ∨ ¬ v 49 ∨ v 33
  c2733 : ¬ v 398 ∨ ¬ v 50 ∨ v 34
  c2734 : ¬ v 398 ∨ ¬ v 51 ∨ v 35
  c2735 : ¬ v 399 ∨ v 60
  c2736 : ¬ v 399 ∨ ¬ v 87
  c2737 : ¬ v 399 ∨ ¬ v 55 ∨ v 31
  c2738 : ¬ v 399 ∨ ¬ v 56 ∨ v 32
  c2739 : ¬ v 399 ∨ ¬ v 57 ∨ v 33
  c2740 : ¬ v 399 ∨ ¬ v 58 ∨ v 34
  c2741 : ¬ v 399 ∨ ¬ v 59 ∨ v 35
  c2742 : ¬ v 400 ∨ v 68
  c2743 : ¬ v 400 ∨ ¬ v 92
  c2744 : ¬ v 400 ∨ ¬ v 63 ∨ v 31
  c2745 : ¬ v 400 ∨ ¬ v 64 ∨ v 32
  c2746 : ¬ v 400 ∨ ¬ v 65 ∨ v 33
  c2747 : ¬ v 400 ∨ ¬ v 66 ∨ v 34
  c2748 : ¬ v 400 ∨ ¬ v 67 ∨ v 35
  c2749 : ¬ v 401 ∨ v 44
  c2757 : ¬ v 402 ∨ v 52
  c2758 : ¬ v 402 ∨ ¬ v 47
  c2765 : ¬ v 403 ∨ v 60
  c2768 : ¬ v 403 ∨ ¬ v 83 ∨ v 3
  c2769 : ¬ v 403 ∨ ¬ v 84 ∨ v 13

structure Input19 (v : Nat → Prop) : Prop where
  c2773 : ¬ v 404 ∨ v 68
  c2774 : ¬ v 404 ∨ ¬ v 63
  c2781 : v 31 ∨ v 401 ∨ v 402 ∨ v 403 ∨ v 404
  c2782 : ¬ v 405 ∨ v 44
  c2790 : ¬ v 406 ∨ v 52
  c2791 : ¬ v 406 ∨ ¬ v 48
  c2798 : ¬ v 407 ∨ v 60
  c2800 : ¬ v 407 ∨ ¬ v 54 ∨ v 2
  c2801 : ¬ v 407 ∨ ¬ v 83 ∨ v 4
  c2806 : ¬ v 408 ∨ v 68
  c2807 : ¬ v 408 ∨ ¬ v 64
  c2814 : v 32 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408
  c2815 : ¬ v 409 ∨ v 44
  c2823 : ¬ v 410 ∨ v 52
  c2824 : ¬ v 410 ∨ ¬ v 49
  c2831 : ¬ v 411 ∨ v 60
  c2833 : ¬ v 411 ∨ ¬ v 54 ∨ v 5
  c2834 : ¬ v 411 ∨ ¬ v 83 ∨ v 6
  c2835 : ¬ v 411 ∨ ¬ v 84 ∨ v 15
  c2839 : ¬ v 412 ∨ v 68
  c2840 : ¬ v 412 ∨ ¬ v 65
  c2847 : v 33 ∨ v 409 ∨ v 410 ∨ v 411 ∨ v 412
  c2848 : ¬ v 413 ∨ v 44
  c2856 : ¬ v 414 ∨ v 52
  c2857 : ¬ v 414 ∨ ¬ v 50
  c2864 : ¬ v 415 ∨ v 60
  c2866 : ¬ v 415 ∨ ¬ v 54 ∨ v 7
  c2867 : ¬ v 415 ∨ ¬ v 83 ∨ v 8
  c2869 : ¬ v 415 ∨ ¬ v 85 ∨ v 22
  c2872 : ¬ v 416 ∨ v 68
  c2873 : ¬ v 416 ∨ ¬ v 66
  c2880 : v 34 ∨ v 413 ∨ v 414 ∨ v 415 ∨ v 416
  c2881 : ¬ v 417 ∨ v 44
  c2889 : ¬ v 418 ∨ v 52
  c2890 : ¬ v 418 ∨ ¬ v 51
  c2897 : ¬ v 419 ∨ v 60
  c2899 : ¬ v 419 ∨ ¬ v 54 ∨ v 9
  c2901 : ¬ v 419 ∨ ¬ v 84 ∨ v 17
  c2903 : ¬ v 419 ∨ ¬ v 86 ∨ v 29
  c2904 : ¬ v 419 ∨ ¬ v 87 ∨ v 35
  c2905 : ¬ v 420 ∨ v 68
  c2906 : ¬ v 420 ∨ ¬ v 67
  c2907 : ¬ v 420 ∨ ¬ v 62 ∨ v 9
  c2908 : ¬ v 420 ∨ ¬ v 88 ∨ v 10
  c2909 : ¬ v 420 ∨ ¬ v 89 ∨ v 17
  c2910 : ¬ v 420 ∨ ¬ v 90 ∨ v 23
  c2911 : ¬ v 420 ∨ ¬ v 91 ∨ v 29
  c2912 : ¬ v 420 ∨ ¬ v 92 ∨ v 35
  c2913 : v 35 ∨ v 417 ∨ v 418 ∨ v 419 ∨ v 420
  c2924 : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 73 ∨ v 421
  c2925 : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 75 ∨ v 421
  c2926 : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 76 ∨ v 421
  c2927 : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 77 ∨ v 421
  c2929 : ¬ v 69 ∨ ¬ v 173 ∨ ¬ v 74 ∨ v 421
  c2931 : ¬ v 69 ∨ ¬ v 173 ∨ ¬ v 77 ∨ v 421
  c2932 : ¬ v 69 ∨ ¬ v 201 ∨ ¬ v 73 ∨ v 421
  c2935 : ¬ v 69 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421
  c2936 : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 73 ∨ v 421
  c2937 : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421
  c2938 : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 75 ∨ v 421
  c2939 : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 76 ∨ v 421
  c2940 : ¬ v 117 ∨ ¬ v 145 ∨ ¬ v 38 ∨ v 421
  c2941 : ¬ v 117 ∨ ¬ v 145 ∨ ¬ v 75 ∨ v 421
  c2943 : ¬ v 117 ∨ ¬ v 145 ∨ ¬ v 77 ∨ v 421
  c2944 : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 38 ∨ v 421
  c2945 : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 74 ∨ v 421
  c2946 : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 76 ∨ v 421
  c2947 : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 77 ∨ v 421
  c2948 : ¬ v 117 ∨ ¬ v 201 ∨ ¬ v 38 ∨ v 421
  c2950 : ¬ v 117 ∨ ¬ v 201 ∨ ¬ v 75 ∨ v 421
  c2951 : ¬ v 117 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421
  c2953 : ¬ v 117 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421
  c2955 : ¬ v 117 ∨ ¬ v 229 ∨ ¬ v 76 ∨ v 421
  c2956 : ¬ v 145 ∨ ¬ v 173 ∨ ¬ v 38 ∨ v 421
  c2958 : ¬ v 145 ∨ ¬ v 173 ∨ ¬ v 76 ∨ v 421
  c2960 : ¬ v 145 ∨ ¬ v 201 ∨ ¬ v 38 ∨ v 421
  c2961 : ¬ v 145 ∨ ¬ v 201 ∨ ¬ v 73 ∨ v 421
  c2963 : ¬ v 145 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421
  c2964 : ¬ v 145 ∨ ¬ v 229 ∨ ¬ v 38 ∨ v 421
  c2965 : ¬ v 145 ∨ ¬ v 229 ∨ ¬ v 73 ∨ v 421

structure Input20 (v : Nat → Prop) : Prop where
  c2969 : ¬ v 173 ∨ ¬ v 201 ∨ ¬ v 73 ∨ v 421
  c2970 : ¬ v 173 ∨ ¬ v 201 ∨ ¬ v 74 ∨ v 421
  c2971 : ¬ v 173 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421
  c2972 : ¬ v 173 ∨ ¬ v 229 ∨ ¬ v 38 ∨ v 421
  c2974 : ¬ v 173 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421
  c2975 : ¬ v 173 ∨ ¬ v 229 ∨ ¬ v 76 ∨ v 421
  c2978 : ¬ v 201 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421
  c2980 : v 422
  c3047 : ¬ v 255 ∨ v 423
  c3048 : ¬ v 283 ∨ v 423
  c3049 : ¬ v 311 ∨ v 423
  c3051 : ¬ v 367 ∨ v 423
  c3052 : ¬ v 395 ∨ v 423
  c3053 : ¬ v 71 ∨ ¬ v 119 ∨ ¬ v 84 ∨ v 423
  c3056 : ¬ v 71 ∨ ¬ v 119 ∨ ¬ v 87 ∨ v 423
  c3057 : ¬ v 71 ∨ ¬ v 147 ∨ ¬ v 83 ∨ v 423
  c3058 : ¬ v 71 ∨ ¬ v 147 ∨ ¬ v 85 ∨ v 423
  c3062 : ¬ v 71 ∨ ¬ v 175 ∨ ¬ v 84 ∨ v 423
  c3064 : ¬ v 71 ∨ ¬ v 175 ∨ ¬ v 87 ∨ v 423
  c3070 : ¬ v 71 ∨ ¬ v 231 ∨ ¬ v 84 ∨ v 423
  c3073 : ¬ v 119 ∨ ¬ v 147 ∨ ¬ v 54 ∨ v 423
  c3074 : ¬ v 119 ∨ ¬ v 147 ∨ ¬ v 85 ∨ v 423
  c3075 : ¬ v 119 ∨ ¬ v 147 ∨ ¬ v 86 ∨ v 423
  c3083 : ¬ v 119 ∨ ¬ v 203 ∨ ¬ v 85 ∨ v 423
  c3084 : ¬ v 119 ∨ ¬ v 203 ∨ ¬ v 87 ∨ v 423
  c3085 : ¬ v 119 ∨ ¬ v 231 ∨ ¬ v 54 ∨ v 423
  c3088 : ¬ v 119 ∨ ¬ v 231 ∨ ¬ v 86 ∨ v 423
  c3089 : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 54 ∨ v 423
  c3090 : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 83 ∨ v 423
  c3091 : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 86 ∨ v 423
  c3092 : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 87 ∨ v 423
  c3094 : ¬ v 147 ∨ ¬ v 203 ∨ ¬ v 83 ∨ v 423
  c3096 : ¬ v 147 ∨ ¬ v 203 ∨ ¬ v 87 ∨ v 423
  c3097 : ¬ v 147 ∨ ¬ v 231 ∨ ¬ v 54 ∨ v 423
  c3101 : ¬ v 175 ∨ ¬ v 203 ∨ ¬ v 54 ∨ v 423
  c3106 : ¬ v 175 ∨ ¬ v 231 ∨ ¬ v 83 ∨ v 423
  c3108 : ¬ v 175 ∨ ¬ v 231 ∨ ¬ v 86 ∨ v 423
  c3110 : ¬ v 203 ∨ ¬ v 231 ∨ ¬ v 83 ∨ v 423
  c3112 : ¬ v 203 ∨ ¬ v 231 ∨ ¬ v 85 ∨ v 423
  c3113 : ¬ v 256 ∨ v 424
  c3115 : ¬ v 312 ∨ v 424
  c3117 : ¬ v 368 ∨ v 424
  c3118 : ¬ v 396 ∨ v 424
  c3120 : ¬ v 72 ∨ ¬ v 120 ∨ ¬ v 90 ∨ v 424
  c3121 : ¬ v 72 ∨ ¬ v 120 ∨ ¬ v 91 ∨ v 424
  c3125 : ¬ v 72 ∨ ¬ v 148 ∨ ¬ v 91 ∨ v 424
  c3127 : ¬ v 72 ∨ ¬ v 176 ∨ ¬ v 88 ∨ v 424
  c3129 : ¬ v 72 ∨ ¬ v 176 ∨ ¬ v 91 ∨ v 424
  c3134 : ¬ v 72 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424
  c3135 : ¬ v 72 ∨ ¬ v 232 ∨ ¬ v 88 ∨ v 424
  c3136 : ¬ v 72 ∨ ¬ v 232 ∨ ¬ v 89 ∨ v 424
  c3144 : ¬ v 120 ∨ ¬ v 176 ∨ ¬ v 89 ∨ v 424
  c3145 : ¬ v 120 ∨ ¬ v 176 ∨ ¬ v 91 ∨ v 424
  c3148 : ¬ v 120 ∨ ¬ v 204 ∨ ¬ v 89 ∨ v 424
  c3149 : ¬ v 120 ∨ ¬ v 204 ∨ ¬ v 90 ∨ v 424
  c3150 : ¬ v 120 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424
  c3153 : ¬ v 120 ∨ ¬ v 232 ∨ ¬ v 90 ∨ v 424
  c3154 : ¬ v 120 ∨ ¬ v 232 ∨ ¬ v 91 ∨ v 424
  c3156 : ¬ v 148 ∨ ¬ v 176 ∨ ¬ v 88 ∨ v 424
  c3157 : ¬ v 148 ∨ ¬ v 176 ∨ ¬ v 91 ∨ v 424
  c3162 : ¬ v 148 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424
  c3167 : ¬ v 176 ∨ ¬ v 204 ∨ ¬ v 62 ∨ v 424
  c3168 : ¬ v 176 ∨ ¬ v 204 ∨ ¬ v 88 ∨ v 424
  c3170 : ¬ v 176 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424
  c3173 : ¬ v 176 ∨ ¬ v 232 ∨ ¬ v 89 ∨ v 424
  c3176 : ¬ v 204 ∨ ¬ v 232 ∨ ¬ v 88 ∨ v 424
  c3177 : ¬ v 204 ∨ ¬ v 232 ∨ ¬ v 89 ∨ v 424
  c3179 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 7
  c3180 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 9
  c3181 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 11
  c3182 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 9
  c3183 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 11
  c3184 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 9 ∨ v 11
  c3185 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 9
  c3186 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 11
  c3187 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 9 ∨ v 11
  c3188 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 7 ∨ v 9 ∨ v 11
  c3209 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 7
  c3210 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 9
  c3211 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 11

structure Input21 (v : Nat → Prop) : Prop where
  c3212 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 9
  c3213 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 11
  c3214 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 9 ∨ v 11
  c3215 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 9
  c3216 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 11
  c3217 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 9 ∨ v 11
  c3218 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 7 ∨ v 9 ∨ v 11
  c3220 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 2 ∨ v 5 ∨ v 7 ∨ v 11
  c3224 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 7
  c3225 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 9
  c3226 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 11
  c3227 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 9
  c3228 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 11
  c3229 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 9 ∨ v 11
  c3230 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 9
  c3231 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 11
  c3232 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 5 ∨ v 9 ∨ v 11
  c3233 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 7 ∨ v 9 ∨ v 11
  c3239 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 8
  c3240 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 10
  c3241 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 12
  c3242 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 10
  c3243 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 12
  c3244 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 10 ∨ v 12
  c3249 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 10
  c3250 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 12
  c3251 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 10 ∨ v 12
  c3252 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 8 ∨ v 10 ∨ v 12
  c3269 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 8
  c3270 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 10
  c3271 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 12
  c3272 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 10
  c3273 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 12
  c3274 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 10 ∨ v 12
  c3279 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 10
  c3280 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 12
  c3281 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 10 ∨ v 12
  c3282 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 8 ∨ v 10 ∨ v 12
  c3284 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 8
  c3285 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 10
  c3286 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 12
  c3287 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 10
  c3288 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 12
  c3289 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 10 ∨ v 12
  c3294 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 10
  c3295 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 12
  c3296 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 6 ∨ v 10 ∨ v 12
  c3297 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 8 ∨ v 10 ∨ v 12
  c3299 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 16
  c3300 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 17
  c3301 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 18
  c3302 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 16 ∨ v 17
  c3303 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 16 ∨ v 18
  c3305 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 17
  c3306 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 18
  c3307 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 17 ∨ v 18
  c3309 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 17
  c3310 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 18
  c3311 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 17 ∨ v 18
  c3313 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 15 ∨ v 16 ∨ v 17 ∨ v 18
  c3329 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 16
  c3330 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 17
  c3331 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 18
  c3335 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 17
  c3336 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 18
  c3337 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 17 ∨ v 18
  c3339 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 17
  c3340 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 18
  c3341 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 17 ∨ v 18
  c3343 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 15 ∨ v 16 ∨ v 17 ∨ v 18
  c3344 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 16
  c3345 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 17
  c3346 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 18
  c3350 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 17
  c3351 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 18
  c3352 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 15 ∨ v 17 ∨ v 18
  c3354 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 17
  c3355 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 18
  c3356 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 14 ∨ v 15 ∨ v 17 ∨ v 18
  c3358 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 15 ∨ v 16 ∨ v 17 ∨ v 18

structure Input22 (v : Nat → Prop) : Prop where
  c3359 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 21 ∨ v 22
  c3362 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 23
  c3363 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 24
  c3365 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 23
  c3366 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 24
  c3368 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 22 ∨ v 23 ∨ v 24
  c3369 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 23
  c3370 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 24
  c3372 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 20 ∨ v 22 ∨ v 23 ∨ v 24
  c3373 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24
  c3389 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 21 ∨ v 22
  c3392 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 23
  c3393 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 24
  c3395 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 23
  c3396 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 24
  c3398 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 22 ∨ v 23 ∨ v 24
  c3399 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 23
  c3400 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 24
  c3402 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 20 ∨ v 22 ∨ v 23 ∨ v 24
  c3403 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24
  c3404 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 20 ∨ v 21 ∨ v 22
  c3407 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 23
  c3408 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 24
  c3410 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 23
  c3414 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 23
  c3415 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 24
  c3417 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 20 ∨ v 22 ∨ v 23 ∨ v 24
  c3418 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24
  c3420 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 29
  c3422 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 28 ∨ v 29
  c3424 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 30
  c3425 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 29
  c3426 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 30
  c3427 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 29 ∨ v 30
  c3428 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 28 ∨ v 29 ∨ v 30
  c3429 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 28 ∨ v 29
  c3431 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 29 ∨ v 30
  c3432 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 26 ∨ v 28 ∨ v 29 ∨ v 30
  c3433 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 27 ∨ v 28 ∨ v 29 ∨ v 30
  c3450 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 29
  c3452 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 28 ∨ v 29
  c3454 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 30
  c3455 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 29
  c3457 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 29 ∨ v 30
  c3458 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 28 ∨ v 29 ∨ v 30
  c3459 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 28 ∨ v 29
  c3461 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 29 ∨ v 30
  c3462 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 26 ∨ v 28 ∨ v 29 ∨ v 30
  c3463 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 27 ∨ v 28 ∨ v 29 ∨ v 30
  c3465 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 29
  c3467 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 26 ∨ v 28 ∨ v 29
  c3469 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 30
  c3470 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 29
  c3472 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 27 ∨ v 29 ∨ v 30
  c3473 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 28 ∨ v 29 ∨ v 30
  c3474 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 26 ∨ v 27 ∨ v 28 ∨ v 29
  c3476 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 26 ∨ v 27 ∨ v 29 ∨ v 30
  c3477 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 26 ∨ v 28 ∨ v 29 ∨ v 30
  c3478 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 27 ∨ v 28 ∨ v 29 ∨ v 30
  c3481 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 33 ∨ v 36
  c3483 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 34 ∨ v 36
  c3484 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 35 ∨ v 36
  c3486 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 36
  c3487 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 33 ∨ v 35 ∨ v 36
  c3488 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 34 ∨ v 35 ∨ v 36
  c3490 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 36
  c3491 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 35 ∨ v 36
  c3492 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 32 ∨ v 34 ∨ v 35 ∨ v 36
  c3493 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 33 ∨ v 34 ∨ v 35 ∨ v 36
  c3511 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 33 ∨ v 36
  c3513 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 34 ∨ v 36
  c3514 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 35 ∨ v 36
  c3516 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 36
  c3518 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 34 ∨ v 35 ∨ v 36
  c3520 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 36
  c3521 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 35 ∨ v 36
  c3522 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 32 ∨ v 34 ∨ v 35 ∨ v 36
  c3523 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 33 ∨ v 34 ∨ v 35 ∨ v 36
  c3526 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 32 ∨ v 33 ∨ v 36
  c3528 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 32 ∨ v 34 ∨ v 36

structure Input23 (v : Nat → Prop) : Prop where
  c3529 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 32 ∨ v 35 ∨ v 36
  c3531 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 36
  c3532 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 33 ∨ v 35 ∨ v 36
  c3533 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 34 ∨ v 35 ∨ v 36
  c3535 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 36
  c3537 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 32 ∨ v 34 ∨ v 35 ∨ v 36
  c3538 : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 33 ∨ v 34 ∨ v 35 ∨ v 36
  c3539 : v 425
  c3613 : ¬ v 258 ∨ ¬ v 286 ∨ ¬ v 50 ∨ v 426
  c3614 : ¬ v 258 ∨ ¬ v 286 ∨ ¬ v 51 ∨ v 426
  c3615 : ¬ v 258 ∨ ¬ v 286 ∨ ¬ v 52 ∨ v 426
  c3616 : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 48 ∨ v 426
  c3617 : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 50 ∨ v 426
  c3618 : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 51 ∨ v 426
  c3619 : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 52 ∨ v 426
  c3620 : ¬ v 258 ∨ ¬ v 342 ∨ ¬ v 48 ∨ v 426
  c3622 : ¬ v 258 ∨ ¬ v 342 ∨ ¬ v 51 ∨ v 426
  c3623 : ¬ v 258 ∨ ¬ v 342 ∨ ¬ v 52 ∨ v 426
  c3624 : ¬ v 258 ∨ ¬ v 370 ∨ ¬ v 48 ∨ v 426
  c3626 : ¬ v 258 ∨ ¬ v 370 ∨ ¬ v 50 ∨ v 426
  c3628 : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426
  c3629 : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 49 ∨ v 426
  c3630 : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426
  c3631 : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426
  c3632 : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 47 ∨ v 426
  c3633 : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 50 ∨ v 426
  c3634 : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 51 ∨ v 426
  c3635 : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 52 ∨ v 426
  c3636 : ¬ v 286 ∨ ¬ v 342 ∨ ¬ v 47 ∨ v 426
  c3638 : ¬ v 286 ∨ ¬ v 342 ∨ ¬ v 51 ∨ v 426
  c3641 : ¬ v 286 ∨ ¬ v 370 ∨ ¬ v 49 ∨ v 426
  c3642 : ¬ v 286 ∨ ¬ v 370 ∨ ¬ v 50 ∨ v 426
  c3643 : ¬ v 286 ∨ ¬ v 370 ∨ ¬ v 52 ∨ v 426
  c3644 : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 47 ∨ v 426
  c3645 : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 49 ∨ v 426
  c3646 : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426
  c3647 : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426
  c3648 : ¬ v 314 ∨ ¬ v 342 ∨ ¬ v 47 ∨ v 426
  c3649 : ¬ v 314 ∨ ¬ v 342 ∨ ¬ v 48 ∨ v 426
  c3651 : ¬ v 314 ∨ ¬ v 342 ∨ ¬ v 52 ∨ v 426
  c3652 : ¬ v 314 ∨ ¬ v 370 ∨ ¬ v 47 ∨ v 426
  c3653 : ¬ v 314 ∨ ¬ v 370 ∨ ¬ v 48 ∨ v 426
  c3654 : ¬ v 314 ∨ ¬ v 370 ∨ ¬ v 50 ∨ v 426
  c3656 : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 47 ∨ v 426
  c3657 : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426
  c3658 : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426
  c3659 : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426
  c3660 : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 47 ∨ v 426
  c3661 : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 48 ∨ v 426
  c3662 : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 49 ∨ v 426
  c3663 : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 52 ∨ v 426
  c3664 : ¬ v 342 ∨ ¬ v 398 ∨ ¬ v 47 ∨ v 426
  c3665 : ¬ v 342 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426
  c3667 : ¬ v 342 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426
  c3669 : ¬ v 370 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426
  c3671 : ¬ v 370 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426
  c3672 : ¬ v 53 ∨ v 427
  c3673 : ¬ v 115 ∨ v 427
  c3674 : ¬ v 143 ∨ v 427
  c3675 : ¬ v 171 ∨ v 427
  c3676 : ¬ v 199 ∨ v 427
  c3677 : ¬ v 227 ∨ v 427
  c3678 : ¬ v 259 ∨ ¬ v 287 ∨ ¬ v 57 ∨ v 427
  c3680 : ¬ v 259 ∨ ¬ v 287 ∨ ¬ v 59 ∨ v 427
  c3681 : ¬ v 259 ∨ ¬ v 287 ∨ ¬ v 60 ∨ v 427
  c3685 : ¬ v 259 ∨ ¬ v 315 ∨ ¬ v 60 ∨ v 427
  c3686 : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 56 ∨ v 427
  c3687 : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 57 ∨ v 427
  c3688 : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 59 ∨ v 427
  c3689 : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 60 ∨ v 427
  c3692 : ¬ v 259 ∨ ¬ v 371 ∨ ¬ v 58 ∨ v 427
  c3693 : ¬ v 259 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427
  c3694 : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427
  c3695 : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 57 ∨ v 427
  c3696 : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 58 ∨ v 427
  c3697 : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 59 ∨ v 427
  c3698 : ¬ v 287 ∨ ¬ v 315 ∨ ¬ v 55 ∨ v 427
  c3700 : ¬ v 287 ∨ ¬ v 315 ∨ ¬ v 59 ∨ v 427
  c3701 : ¬ v 287 ∨ ¬ v 315 ∨ ¬ v 60 ∨ v 427
  c3702 : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 55 ∨ v 427

structure Input24 (v : Nat → Prop) : Prop where
  c3703 : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 57 ∨ v 427
  c3704 : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 59 ∨ v 427
  c3705 : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 60 ∨ v 427
  c3706 : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 55 ∨ v 427
  c3707 : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 57 ∨ v 427
  c3708 : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 58 ∨ v 427
  c3709 : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427
  c3711 : ¬ v 287 ∨ ¬ v 399 ∨ ¬ v 57 ∨ v 427
  c3712 : ¬ v 287 ∨ ¬ v 399 ∨ ¬ v 58 ∨ v 427
  c3713 : ¬ v 287 ∨ ¬ v 399 ∨ ¬ v 59 ∨ v 427
  c3714 : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 55 ∨ v 427
  c3715 : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 56 ∨ v 427
  c3716 : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 59 ∨ v 427
  c3717 : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 60 ∨ v 427
  c3718 : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 55 ∨ v 427
  c3719 : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 56 ∨ v 427
  c3720 : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 58 ∨ v 427
  c3721 : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427
  c3722 : ¬ v 315 ∨ ¬ v 399 ∨ ¬ v 55 ∨ v 427
  c3723 : ¬ v 315 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427
  c3725 : ¬ v 315 ∨ ¬ v 399 ∨ ¬ v 59 ∨ v 427
  c3726 : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 55 ∨ v 427
  c3727 : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 56 ∨ v 427
  c3728 : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 57 ∨ v 427
  c3729 : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427
  c3731 : ¬ v 343 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427
  c3734 : ¬ v 371 ∨ ¬ v 399 ∨ ¬ v 55 ∨ v 427
  c3735 : ¬ v 371 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427
  c3736 : ¬ v 371 ∨ ¬ v 399 ∨ ¬ v 57 ∨ v 427
  c3738 : ¬ v 61 ∨ v 428
  c3739 : ¬ v 116 ∨ v 428
  c3740 : ¬ v 144 ∨ v 428
  c3741 : ¬ v 172 ∨ v 428
  c3742 : ¬ v 200 ∨ v 428
  c3743 : ¬ v 228 ∨ v 428
  c3744 : ¬ v 260 ∨ ¬ v 288 ∨ ¬ v 65 ∨ v 428
  c3746 : ¬ v 260 ∨ ¬ v 288 ∨ ¬ v 67 ∨ v 428
  c3747 : ¬ v 260 ∨ ¬ v 288 ∨ ¬ v 68 ∨ v 428
  c3748 : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 64 ∨ v 428
  c3749 : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 66 ∨ v 428
  c3750 : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 67 ∨ v 428
  c3751 : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 68 ∨ v 428
  c3752 : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 64 ∨ v 428
  c3753 : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 65 ∨ v 428
  c3754 : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 67 ∨ v 428
  c3755 : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 68 ∨ v 428
  c3756 : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 64 ∨ v 428
  c3757 : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 65 ∨ v 428
  c3758 : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 66 ∨ v 428
  c3759 : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428
  c3760 : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428
  c3761 : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428
  c3762 : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 66 ∨ v 428
  c3763 : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428
  c3764 : ¬ v 288 ∨ ¬ v 316 ∨ ¬ v 63 ∨ v 428
  c3766 : ¬ v 288 ∨ ¬ v 316 ∨ ¬ v 67 ∨ v 428
  c3767 : ¬ v 288 ∨ ¬ v 316 ∨ ¬ v 68 ∨ v 428
  c3770 : ¬ v 288 ∨ ¬ v 344 ∨ ¬ v 67 ∨ v 428
  c3771 : ¬ v 288 ∨ ¬ v 344 ∨ ¬ v 68 ∨ v 428
  c3775 : ¬ v 288 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428
  c3776 : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 63 ∨ v 428
  c3777 : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428
  c3778 : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 66 ∨ v 428
  c3779 : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428
  c3780 : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 63 ∨ v 428
  c3781 : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 64 ∨ v 428
  c3782 : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 67 ∨ v 428
  c3783 : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 68 ∨ v 428
  c3784 : ¬ v 316 ∨ ¬ v 372 ∨ ¬ v 63 ∨ v 428
  c3786 : ¬ v 316 ∨ ¬ v 372 ∨ ¬ v 66 ∨ v 428
  c3787 : ¬ v 316 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428
  c3789 : ¬ v 316 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428
  c3791 : ¬ v 316 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428
  c3793 : ¬ v 344 ∨ ¬ v 372 ∨ ¬ v 64 ∨ v 428
  c3795 : ¬ v 344 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428
  c3797 : ¬ v 344 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428
  c3798 : ¬ v 344 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428
  c3799 : ¬ v 344 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428
  c3801 : ¬ v 372 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428
  c3802 : ¬ v 372 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428

structure Input25 (v : Nat → Prop) : Prop where
  c3820 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 25
  c3821 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 31
  c3822 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 25
  c3823 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 31
  c3825 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 13 ∨ v 19 ∨ v 25
  c3826 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 13 ∨ v 19 ∨ v 31
  c3827 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 13 ∨ v 25 ∨ v 31
  c3828 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 19 ∨ v 25 ∨ v 31
  c3849 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 19
  c3850 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 25
  c3852 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 25
  c3853 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 31
  c3854 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 25 ∨ v 31
  c3855 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 13 ∨ v 19 ∨ v 25
  c3858 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 19 ∨ v 25 ∨ v 31
  c3862 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 3 ∨ v 19 ∨ v 25 ∨ v 31
  c3879 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 20
  c3880 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 26
  c3881 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 32
  c3883 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 20 ∨ v 32
  c3889 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 4 ∨ v 14 ∨ v 20 ∨ v 26
  c3891 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 4 ∨ v 14 ∨ v 26 ∨ v 32
  c3896 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 32
  c3905 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 64 ∨ v 4 ∨ v 14 ∨ v 20 ∨ v 32
  c3910 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 26
  c3912 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 2 ∨ v 4 ∨ v 20 ∨ v 26
  c3914 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 2 ∨ v 4 ∨ v 26 ∨ v 32
  c3919 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 4 ∨ v 14 ∨ v 20 ∨ v 26
  c3939 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 6 ∨ v 15 ∨ v 21
  c3941 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 6 ∨ v 15 ∨ v 33
  c3946 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 33
  c3947 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 27 ∨ v 33
  c3951 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 6 ∨ v 15 ∨ v 27 ∨ v 33
  c3953 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 15 ∨ v 21 ∨ v 27 ∨ v 33
  c3960 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 27
  c3962 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 27 ∨ v 33
  c3970 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 5 ∨ v 6 ∨ v 15 ∨ v 27
  c3975 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 27
  c3976 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 33
  c3979 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 6 ∨ v 15 ∨ v 21 ∨ v 27
  c3981 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 6 ∨ v 15 ∨ v 27 ∨ v 33
  c3983 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 15 ∨ v 21 ∨ v 27 ∨ v 33
  c4003 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 7 ∨ v 8 ∨ v 22 ∨ v 34
  c4005 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 28
  c4006 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 34
  c4009 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 8 ∨ v 16 ∨ v 22 ∨ v 28
  c4010 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 8 ∨ v 16 ∨ v 22 ∨ v 34
  c4012 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 8 ∨ v 22 ∨ v 28 ∨ v 34
  c4023 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 66 ∨ v 7 ∨ v 22 ∨ v 28 ∨ v 34
  c4028 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 66 ∨ v 16 ∨ v 22 ∨ v 28 ∨ v 34
  c4029 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 8 ∨ v 16 ∨ v 22
  c4031 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 8 ∨ v 16 ∨ v 34
  c4032 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 8 ∨ v 22 ∨ v 28
  c4035 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 28
  c4036 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 34
  c4039 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 8 ∨ v 16 ∨ v 22 ∨ v 28
  c4042 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 8 ∨ v 22 ∨ v 28 ∨ v 34
  c4043 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 16 ∨ v 22 ∨ v 28 ∨ v 34
  c4059 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 23
  c4060 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 29
  c4061 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 35
  c4062 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 23 ∨ v 29
  c4063 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 23 ∨ v 35
  c4064 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 29 ∨ v 35
  c4065 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 17 ∨ v 23 ∨ v 29
  c4066 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 17 ∨ v 23 ∨ v 35
  c4067 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 17 ∨ v 29 ∨ v 35
  c4068 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 23 ∨ v 29 ∨ v 35
  c4069 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 17 ∨ v 23 ∨ v 29
  c4070 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 17 ∨ v 23 ∨ v 35
  c4071 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 17 ∨ v 29 ∨ v 35
  c4072 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 23 ∨ v 29 ∨ v 35
  c4073 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 17 ∨ v 23 ∨ v 29 ∨ v 35
  c4089 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 23
  c4090 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 29
  c4094 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 10 ∨ v 29 ∨ v 35
  c4095 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 17 ∨ v 23 ∨ v 29
  c4098 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 23 ∨ v 29 ∨ v 35
  c4099 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 10 ∨ v 17 ∨ v 23 ∨ v 29
  c4121 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 12 ∨ v 18 ∨ v 36

structure Input26 (v : Nat → Prop) : Prop where
  c4124 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 12 ∨ v 30 ∨ v 36
  c4126 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 18 ∨ v 24 ∨ v 36
  c4127 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 18 ∨ v 30 ∨ v 36
  c4131 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 12 ∨ v 18 ∨ v 30 ∨ v 36
  c4132 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 12 ∨ v 24 ∨ v 30 ∨ v 36
  c4133 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 18 ∨ v 24 ∨ v 30 ∨ v 36
  c4138 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 11 ∨ v 12 ∨ v 24 ∨ v 36
  c4143 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 11 ∨ v 24 ∨ v 30 ∨ v 36
  c4145 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 12 ∨ v 18 ∨ v 24 ∨ v 36
  c4146 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 12 ∨ v 18 ∨ v 30 ∨ v 36
  c4148 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 18 ∨ v 24 ∨ v 30 ∨ v 36
  c4151 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 18 ∨ v 36
  c4152 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 24 ∨ v 30
  c4153 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 24 ∨ v 36
  c4154 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 30 ∨ v 36
  c4156 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 18 ∨ v 24 ∨ v 36
  c4157 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 18 ∨ v 30 ∨ v 36
  c4158 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 24 ∨ v 30 ∨ v 36
  c4160 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 12 ∨ v 18 ∨ v 24 ∨ v 36
  c4161 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 12 ∨ v 18 ∨ v 30 ∨ v 36
  c4162 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 12 ∨ v 24 ∨ v 30 ∨ v 36
  c4163 : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 18 ∨ v 24 ∨ v 30 ∨ v 36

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
theorem i76 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c76
theorem i77 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c77
theorem i78 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c78
theorem i79 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 17 := h.g0.c79
theorem i80 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 18 := h.g0.c80
theorem i81 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 15 := h.g1.c81
theorem i82 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 16 := h.g1.c82
theorem i83 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 17 := h.g1.c83
theorem i84 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 18 := h.g1.c84
theorem i85 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 16 := h.g1.c85
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 17 := h.g1.c86
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 18 := h.g1.c87
theorem i88 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 17 := h.g1.c88
theorem i89 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 18 := h.g1.c89
theorem i90 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 18 := h.g1.c90
theorem i91 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20 := h.g1.c91
theorem i92 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21 := h.g1.c92
theorem i93 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 22 := h.g1.c93
theorem i94 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23 := h.g1.c94
theorem i95 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 24 := h.g1.c95
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21 := h.g1.c96
theorem i98 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23 := h.g1.c98
theorem i99 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 24 := h.g1.c99
theorem i100 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 22 := h.g1.c100
theorem i101 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23 := h.g1.c101
theorem i102 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 24 := h.g1.c102
theorem i103 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 23 := h.g1.c103
theorem i104 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 24 := h.g1.c104
theorem i105 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 24 := h.g1.c105
theorem i106 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26 := h.g1.c106
theorem i107 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27 := h.g1.c107
theorem i108 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28 := h.g1.c108
theorem i109 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29 := h.g1.c109
theorem i110 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 25 ∨ ¬ v 30 := h.g1.c110
theorem i111 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27 := h.g1.c111
theorem i112 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28 := h.g1.c112
theorem i113 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29 := h.g1.c113
theorem i114 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 30 := h.g1.c114
theorem i115 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28 := h.g1.c115
theorem i116 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 29 := h.g1.c116
theorem i117 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30 := h.g1.c117
theorem i118 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29 := h.g1.c118
theorem i119 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30 := h.g1.c119
theorem i120 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30 := h.g1.c120
theorem i121 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 31 ∨ ¬ v 32 := h.g1.c121
theorem i122 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 33 := h.g1.c122
theorem i123 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 34 := h.g1.c123
theorem i124 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 35 := h.g1.c124
theorem i125 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 36 := h.g1.c125
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 33 := h.g1.c126
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 32 ∨ ¬ v 34 := h.g1.c127
theorem i128 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 35 := h.g1.c128
theorem i129 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 36 := h.g1.c129
theorem i130 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 34 := h.g1.c130
theorem i131 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 35 := h.g1.c131
theorem i132 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36 := h.g1.c132
theorem i133 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c133
theorem i134 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 34 ∨ ¬ v 36 := h.g1.c134
theorem i135 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 36 := h.g1.c135
theorem i136 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 20 := h.g1.c136
theorem i137 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 21 := h.g1.c137
theorem i138 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 22 := h.g1.c138
theorem i139 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 23 := h.g1.c139
theorem i140 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 24 := h.g1.c140
theorem i141 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 21 := h.g1.c141
theorem i142 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 22 := h.g1.c142
theorem i143 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 23 := h.g1.c143
theorem i144 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 24 := h.g1.c144
theorem i145 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 22 := h.g1.c145
theorem i146 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 23 := h.g1.c146
theorem i147 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 24 := h.g1.c147
theorem i148 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 23 := h.g1.c148
theorem i149 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 24 := h.g1.c149
theorem i150 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 24 := h.g1.c150
theorem i151 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 26 := h.g1.c151
theorem i152 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 27 := h.g1.c152
theorem i153 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 28 := h.g1.c153
theorem i154 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 29 := h.g1.c154
theorem i155 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 30 := h.g1.c155
theorem i156 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 27 := h.g1.c156
theorem i157 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 28 := h.g1.c157
theorem i158 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 29 := h.g1.c158
theorem i159 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 30 := h.g1.c159
theorem i160 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 28 := h.g1.c160
theorem i162 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 27 ∨ ¬ v 30 := h.g1.c162
theorem i163 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 28 ∨ ¬ v 29 := h.g2.c163
theorem i164 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 30 := h.g2.c164
theorem i165 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c165
theorem i166 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c166
theorem i167 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 33 := h.g2.c167
theorem i168 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 34 := h.g2.c168
theorem i169 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 35 := h.g2.c169
theorem i170 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36 := h.g2.c170
theorem i171 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 33 := h.g2.c171
theorem i172 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 34 := h.g2.c172
theorem i173 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 35 := h.g2.c173
theorem i174 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 36 := h.g2.c174
theorem i175 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c175
theorem i176 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 35 := h.g2.c176
theorem i177 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 36 := h.g2.c177
theorem i178 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c178
theorem i179 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36 := h.g2.c179
theorem i180 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 36 := h.g2.c180
theorem i181 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 26 := h.g2.c181
theorem i182 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 27 := h.g2.c182
theorem i183 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 28 := h.g2.c183
theorem i184 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 29 := h.g2.c184
theorem i185 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 30 := h.g2.c185
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 27 := h.g2.c186
theorem i187 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 28 := h.g2.c187
theorem i188 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 29 := h.g2.c188
theorem i189 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 30 := h.g2.c189
theorem i190 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 28 := h.g2.c190
theorem i191 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 29 := h.g2.c191
theorem i192 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 30 := h.g2.c192
theorem i194 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 30 := h.g2.c194
theorem i195 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c195
theorem i196 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c196
theorem i197 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 33 := h.g2.c197
theorem i198 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 31 ∨ ¬ v 34 := h.g2.c198
theorem i199 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 35 := h.g2.c199
theorem i200 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 36 := h.g2.c200
theorem i201 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 33 := h.g2.c201
theorem i202 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 32 ∨ ¬ v 34 := h.g2.c202
theorem i203 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 32 ∨ ¬ v 35 := h.g2.c203
theorem i204 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 36 := h.g2.c204
theorem i205 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c205
theorem i206 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 35 := h.g2.c206
theorem i207 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 36 := h.g2.c207
theorem i208 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c208
theorem i210 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 36 := h.g2.c210
theorem i211 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c211
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 33 := h.g2.c212
theorem i213 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 34 := h.g2.c213
theorem i214 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 35 := h.g2.c214
theorem i215 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 36 := h.g2.c215
theorem i216 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 33 := h.g2.c216
theorem i217 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 34 := h.g2.c217
theorem i218 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 35 := h.g2.c218
theorem i219 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 36 := h.g2.c219
theorem i220 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 34 := h.g2.c220
theorem i221 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 35 := h.g2.c221
theorem i222 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 36 := h.g2.c222
theorem i223 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c223
theorem i224 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 36 := h.g2.c224
theorem i225 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 36 := h.g2.c225
theorem i226 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ v 38 := h.g2.c226
theorem i233 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 := h.g2.c233
theorem i234 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ v 45 := h.g2.c234
theorem i241 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 54 := h.g2.c241
theorem i242 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 55 := h.g2.c242
theorem i243 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 56 := h.g2.c243
theorem i244 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 57 := h.g2.c244
theorem i245 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 58 := h.g2.c245
theorem i246 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 59 := h.g2.c246
theorem i247 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 60 := h.g2.c247
theorem i248 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 62 := h.g2.c248
theorem i249 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 63 := h.g2.c249
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 64 := h.g2.c250
theorem i251 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 65 := h.g2.c251
theorem i252 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 66 := h.g2.c252
theorem i253 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 67 := h.g2.c253
theorem i254 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 68 := h.g2.c254
theorem i255 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 46 ∨ v 53 ∨ v 61 := h.g2.c255
theorem i256 (v : Nat → Prop) (h : Inputs v) : v 69 ∨ v 70 ∨ v 71 ∨ v 72 := h.g2.c256
theorem i257 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ v 38 := h.g3.c257
theorem i259 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 73 ∨ v 3 := h.g3.c259
theorem i260 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 74 ∨ v 13 := h.g3.c260
theorem i261 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 75 ∨ v 19 := h.g3.c261
theorem i262 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 76 ∨ v 25 := h.g3.c262
theorem i263 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 77 ∨ v 31 := h.g3.c263
theorem i264 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 ∨ v 45 := h.g3.c264
theorem i271 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ v 54 := h.g3.c271
theorem i272 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 55 := h.g3.c272
theorem i273 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 83 ∨ v 3 := h.g3.c273
theorem i274 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 84 ∨ v 13 := h.g3.c274
theorem i275 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 85 ∨ v 19 := h.g3.c275
theorem i276 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 86 ∨ v 25 := h.g3.c276
theorem i277 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 87 ∨ v 31 := h.g3.c277
theorem i278 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ v 62 := h.g3.c278
theorem i279 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 63 := h.g3.c279
theorem i280 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 88 ∨ v 3 := h.g3.c280
theorem i281 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 89 ∨ v 13 := h.g3.c281
theorem i282 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 90 ∨ v 19 := h.g3.c282
theorem i283 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 91 ∨ v 25 := h.g3.c283
theorem i284 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 92 ∨ v 31 := h.g3.c284
theorem i285 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 38 := h.g3.c285
theorem i286 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 73 := h.g3.c286
theorem i293 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 45 := h.g3.c293
theorem i301 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 54 := h.g3.c301
theorem i302 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 83 := h.g3.c302
theorem i303 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 55 ∨ v 3 := h.g3.c303
theorem i304 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 56 ∨ v 4 := h.g3.c304
theorem i305 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 57 ∨ v 6 := h.g3.c305
theorem i307 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 59 ∨ v 10 := h.g3.c307
theorem i308 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 60 ∨ v 12 := h.g3.c308
theorem i309 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 62 := h.g3.c309
theorem i310 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 88 := h.g3.c310
theorem i311 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 63 ∨ v 3 := h.g3.c311
theorem i312 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 64 ∨ v 4 := h.g3.c312
theorem i314 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 66 ∨ v 8 := h.g3.c314
theorem i316 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 68 ∨ v 12 := h.g3.c316
theorem i317 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 93 ∨ v 94 ∨ v 95 ∨ v 96 := h.g3.c317
theorem i318 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ v 38 := h.g3.c318
theorem i319 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 74 := h.g3.c319
theorem i326 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 45 := h.g3.c326
theorem i334 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 54 := h.g3.c334
theorem i335 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 84 := h.g3.c335
theorem i336 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 55 ∨ v 13 := h.g3.c336
theorem i337 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 56 ∨ v 14 := h.g3.c337
theorem i338 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 57 ∨ v 15 := h.g3.c338
theorem i340 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 59 ∨ v 17 := h.g3.c340
theorem i342 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 62 := h.g3.c342
theorem i343 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 89 := h.g3.c343
theorem i344 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 63 ∨ v 13 := h.g3.c344
theorem i345 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 64 ∨ v 14 := h.g3.c345
theorem i346 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 65 ∨ v 15 := h.g3.c346
theorem i347 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 66 ∨ v 16 := h.g3.c347
theorem i348 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 67 ∨ v 17 := h.g3.c348
theorem i349 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 68 ∨ v 18 := h.g3.c349
theorem i350 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 97 ∨ v 98 ∨ v 99 ∨ v 100 := h.g3.c350
theorem i351 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 38 := h.g3.c351
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 75 := h.g3.c352
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 45 := h.g3.c359
theorem i367 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 54 := h.g3.c367
theorem i368 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 85 := h.g3.c368
theorem i375 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 62 := h.g3.c375
theorem i380 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 66 ∨ v 22 := h.g3.c380
theorem i382 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 68 ∨ v 24 := h.g3.c382
theorem i383 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 101 ∨ v 102 ∨ v 103 ∨ v 104 := h.g3.c383
theorem i384 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 38 := h.g3.c384
theorem i385 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 76 := h.g3.c385
theorem i392 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 45 := h.g3.c392
theorem i400 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 54 := h.g3.c400
theorem i401 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 86 := h.g3.c401
theorem i402 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 55 ∨ v 25 := h.g3.c402
theorem i405 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 58 ∨ v 28 := h.g3.c405
theorem i406 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 59 ∨ v 29 := h.g3.c406
theorem i408 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ v 62 := h.g3.c408
theorem i409 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 91 := h.g3.c409
theorem i410 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 63 ∨ v 25 := h.g3.c410
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 64 ∨ v 26 := h.g3.c411
theorem i412 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 65 ∨ v 27 := h.g3.c412
theorem i413 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 66 ∨ v 28 := h.g3.c413
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 67 ∨ v 29 := h.g3.c414
theorem i416 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 105 ∨ v 106 ∨ v 107 ∨ v 108 := h.g4.c416
theorem i417 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 38 := h.g4.c417
theorem i418 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 77 := h.g4.c418
theorem i425 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 45 := h.g4.c425
theorem i433 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ v 54 := h.g4.c433
theorem i434 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 87 := h.g4.c434
theorem i435 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 55 ∨ v 31 := h.g4.c435
theorem i437 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 57 ∨ v 33 := h.g4.c437
theorem i440 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 60 ∨ v 36 := h.g4.c440
theorem i441 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 62 := h.g4.c441
theorem i442 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 92 := h.g4.c442
theorem i443 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 63 ∨ v 31 := h.g4.c443
theorem i445 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 65 ∨ v 33 := h.g4.c445
theorem i448 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 68 ∨ v 36 := h.g4.c448
theorem i449 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 109 ∨ v 110 ∨ v 111 ∨ v 112 := h.g4.c449
theorem i450 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 73 := h.g4.c450
theorem i457 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 := h.g4.c457
theorem i458 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 78 := h.g4.c458
theorem i465 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 83 := h.g4.c465
theorem i466 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 55 := h.g4.c466
theorem i467 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 56 := h.g4.c467
theorem i468 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 57 := h.g4.c468
theorem i469 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 58 := h.g4.c469
theorem i470 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 59 := h.g4.c470
theorem i471 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 60 := h.g4.c471
theorem i472 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 88 := h.g4.c472
theorem i473 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 63 := h.g4.c473
theorem i474 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 64 := h.g4.c474
theorem i475 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 65 := h.g4.c475
theorem i476 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 66 := h.g4.c476
theorem i477 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 67 := h.g4.c477
theorem i478 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 68 := h.g4.c478
theorem i479 (v : Nat → Prop) (h : Inputs v) : v 113 ∨ v 114 ∨ v 115 ∨ v 116 := h.g4.c479
theorem i480 (v : Nat → Prop) (h : Inputs v) : v 117 ∨ v 118 ∨ v 119 ∨ v 120 := h.g4.c480
theorem i481 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ v 73 := h.g4.c481
theorem i483 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 38 ∨ v 2 := h.g4.c483
theorem i484 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 74 ∨ v 14 := h.g4.c484
theorem i485 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 75 ∨ v 20 := h.g4.c485
theorem i486 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 76 ∨ v 26 := h.g4.c486
theorem i487 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 77 ∨ v 32 := h.g4.c487
theorem i488 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 78 := h.g4.c488
theorem i495 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ v 83 := h.g4.c495
theorem i496 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 56 := h.g4.c496
theorem i497 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 54 ∨ v 2 := h.g4.c497
theorem i498 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 84 ∨ v 14 := h.g4.c498
theorem i499 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 85 ∨ v 20 := h.g4.c499
theorem i500 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 86 ∨ v 26 := h.g4.c500
theorem i501 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 87 ∨ v 32 := h.g4.c501
theorem i502 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 88 := h.g4.c502
theorem i503 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 64 := h.g4.c503
theorem i504 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 62 ∨ v 2 := h.g4.c504
theorem i505 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 89 ∨ v 14 := h.g4.c505
theorem i506 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 90 ∨ v 20 := h.g4.c506
theorem i507 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 91 ∨ v 26 := h.g4.c507
theorem i508 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 92 ∨ v 32 := h.g4.c508
theorem i509 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ v 73 := h.g4.c509
theorem i510 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 38 := h.g4.c510
theorem i517 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 78 := h.g4.c517
theorem i525 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 83 := h.g4.c525
theorem i526 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 54 := h.g4.c526
theorem i527 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 55 ∨ v 1 := h.g4.c527
theorem i528 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 56 ∨ v 2 := h.g4.c528
theorem i529 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 57 ∨ v 5 := h.g4.c529
theorem i531 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 59 ∨ v 9 := h.g4.c531
theorem i532 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 60 ∨ v 11 := h.g4.c532
theorem i533 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ v 88 := h.g4.c533
theorem i534 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 62 := h.g4.c534
theorem i535 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 63 ∨ v 1 := h.g4.c535
theorem i536 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 64 ∨ v 2 := h.g4.c536
theorem i537 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 65 ∨ v 5 := h.g4.c537
theorem i539 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 67 ∨ v 9 := h.g4.c539
theorem i540 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 68 ∨ v 11 := h.g4.c540
theorem i541 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 121 ∨ v 122 ∨ v 123 ∨ v 124 := h.g4.c541
theorem i542 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 73 := h.g4.c542
theorem i543 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 74 := h.g4.c543
theorem i550 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 78 := h.g4.c550
theorem i558 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 83 := h.g4.c558
theorem i559 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 84 := h.g4.c559
theorem i560 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 55 ∨ v 13 := h.g4.c560
theorem i562 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 57 ∨ v 15 := h.g4.c562
theorem i564 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 59 ∨ v 17 := h.g5.c564
theorem i565 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 60 ∨ v 18 := h.g5.c565
theorem i566 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ v 88 := h.g5.c566
theorem i567 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 89 := h.g5.c567
theorem i568 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 63 ∨ v 13 := h.g5.c568
theorem i569 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 64 ∨ v 14 := h.g5.c569
theorem i570 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 65 ∨ v 15 := h.g5.c570
theorem i572 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 67 ∨ v 17 := h.g5.c572
theorem i573 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 68 ∨ v 18 := h.g5.c573
theorem i574 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 125 ∨ v 126 ∨ v 127 ∨ v 128 := h.g5.c574
theorem i575 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ v 73 := h.g5.c575
theorem i576 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 75 := h.g5.c576
theorem i583 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ v 78 := h.g5.c583
theorem i591 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ v 83 := h.g5.c591
theorem i592 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 85 := h.g5.c592
theorem i595 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 57 ∨ v 21 := h.g5.c595
theorem i599 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 88 := h.g5.c599
theorem i600 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 90 := h.g5.c600
theorem i601 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 63 ∨ v 19 := h.g5.c601
theorem i605 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 67 ∨ v 23 := h.g5.c605
theorem i606 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 68 ∨ v 24 := h.g5.c606
theorem i607 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 129 ∨ v 130 ∨ v 131 ∨ v 132 := h.g5.c607
theorem i608 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ v 73 := h.g5.c608
theorem i609 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 76 := h.g5.c609
theorem i616 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ v 78 := h.g5.c616
theorem i624 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 83 := h.g5.c624
theorem i625 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 86 := h.g5.c625
theorem i626 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 55 ∨ v 25 := h.g5.c626
theorem i630 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 59 ∨ v 29 := h.g5.c630
theorem i631 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 60 ∨ v 30 := h.g5.c631
theorem i632 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 88 := h.g5.c632
theorem i633 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 91 := h.g5.c633
theorem i634 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 63 ∨ v 25 := h.g5.c634
theorem i636 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 65 ∨ v 27 := h.g5.c636
theorem i640 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 133 ∨ v 134 ∨ v 135 ∨ v 136 := h.g5.c640
theorem i641 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 73 := h.g5.c641
theorem i642 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 77 := h.g5.c642
theorem i649 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 78 := h.g5.c649
theorem i657 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ v 83 := h.g5.c657
theorem i658 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 87 := h.g5.c658
theorem i659 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 55 ∨ v 31 := h.g5.c659
theorem i660 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 56 ∨ v 32 := h.g5.c660
theorem i661 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 57 ∨ v 33 := h.g5.c661
theorem i662 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 58 ∨ v 34 := h.g5.c662
theorem i663 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 59 ∨ v 35 := h.g5.c663
theorem i664 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 ∨ ¬ v 60 ∨ v 36 := h.g5.c664
theorem i665 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 88 := h.g5.c665
theorem i666 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 92 := h.g5.c666
theorem i667 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 63 ∨ v 31 := h.g5.c667
theorem i668 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 64 ∨ v 32 := h.g5.c668
theorem i671 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 67 ∨ v 35 := h.g5.c671
theorem i672 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 68 ∨ v 36 := h.g5.c672
theorem i673 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 137 ∨ v 138 ∨ v 139 ∨ v 140 := h.g5.c673
theorem i674 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 74 := h.g5.c674
theorem i681 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 := h.g5.c681
theorem i682 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 79 := h.g5.c682
theorem i689 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 84 := h.g5.c689
theorem i690 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 55 := h.g5.c690
theorem i691 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 56 := h.g5.c691
theorem i692 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 57 := h.g5.c692
theorem i693 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 58 := h.g5.c693
theorem i694 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 59 := h.g5.c694
theorem i695 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 60 := h.g5.c695
theorem i696 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 89 := h.g5.c696
theorem i697 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 63 := h.g5.c697
theorem i698 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 64 := h.g5.c698
theorem i699 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 65 := h.g5.c699
theorem i700 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 66 := h.g5.c700
theorem i701 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 67 := h.g5.c701
theorem i702 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 68 := h.g5.c702
theorem i703 (v : Nat → Prop) (h : Inputs v) : v 141 ∨ v 142 ∨ v 143 ∨ v 144 := h.g5.c703
theorem i704 (v : Nat → Prop) (h : Inputs v) : v 145 ∨ v 146 ∨ v 147 ∨ v 148 := h.g5.c704
theorem i705 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 74 := h.g5.c705
theorem i707 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 38 ∨ v 5 := h.g5.c707
theorem i708 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 73 ∨ v 6 := h.g5.c708
theorem i709 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 75 ∨ v 21 := h.g5.c709
theorem i710 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 76 ∨ v 27 := h.g5.c710
theorem i711 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 77 ∨ v 33 := h.g5.c711
theorem i712 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 79 := h.g5.c712
theorem i719 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ v 84 := h.g5.c719
theorem i720 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 57 := h.g6.c720
theorem i721 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 54 ∨ v 5 := h.g6.c721
theorem i722 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 83 ∨ v 6 := h.g6.c722
theorem i723 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 85 ∨ v 21 := h.g6.c723
theorem i724 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 86 ∨ v 27 := h.g6.c724
theorem i725 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 87 ∨ v 33 := h.g6.c725
theorem i726 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 89 := h.g6.c726
theorem i727 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 65 := h.g6.c727
theorem i728 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 62 ∨ v 5 := h.g6.c728
theorem i729 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 88 ∨ v 6 := h.g6.c729
theorem i730 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 90 ∨ v 21 := h.g6.c730
theorem i731 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 91 ∨ v 27 := h.g6.c731
theorem i732 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 92 ∨ v 33 := h.g6.c732
theorem i733 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 74 := h.g6.c733
theorem i734 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 38 := h.g6.c734
theorem i741 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 79 := h.g6.c741
theorem i749 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 84 := h.g6.c749
theorem i750 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 54 := h.g6.c750
theorem i751 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 55 ∨ v 1 := h.g6.c751
theorem i752 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 56 ∨ v 2 := h.g6.c752
theorem i753 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 57 ∨ v 5 := h.g6.c753
theorem i754 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 58 ∨ v 7 := h.g6.c754
theorem i756 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 60 ∨ v 11 := h.g6.c756
theorem i757 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 89 := h.g6.c757
theorem i758 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 62 := h.g6.c758
theorem i759 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 63 ∨ v 1 := h.g6.c759
theorem i760 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 64 ∨ v 2 := h.g6.c760
theorem i761 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 65 ∨ v 5 := h.g6.c761
theorem i762 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 66 ∨ v 7 := h.g6.c762
theorem i763 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 67 ∨ v 9 := h.g6.c763
theorem i764 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 68 ∨ v 11 := h.g6.c764
theorem i765 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 149 ∨ v 150 ∨ v 151 ∨ v 152 := h.g6.c765
theorem i766 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 74 := h.g6.c766
theorem i767 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 73 := h.g6.c767
theorem i774 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 79 := h.g6.c774
theorem i782 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 84 := h.g6.c782
theorem i783 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 83 := h.g6.c783
theorem i784 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 55 ∨ v 3 := h.g6.c784
theorem i785 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 56 ∨ v 4 := h.g6.c785
theorem i786 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 57 ∨ v 6 := h.g6.c786
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 58 ∨ v 8 := h.g6.c787
theorem i788 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 59 ∨ v 10 := h.g6.c788
theorem i789 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 60 ∨ v 12 := h.g6.c789
theorem i790 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 89 := h.g6.c790
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 88 := h.g6.c791
theorem i792 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 63 ∨ v 3 := h.g6.c792
theorem i793 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 64 ∨ v 4 := h.g6.c793
theorem i794 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 65 ∨ v 6 := h.g6.c794
theorem i795 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 66 ∨ v 8 := h.g6.c795
theorem i797 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 68 ∨ v 12 := h.g6.c797
theorem i798 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 153 ∨ v 154 ∨ v 155 ∨ v 156 := h.g6.c798
theorem i799 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 74 := h.g6.c799
theorem i800 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 75 := h.g6.c800
theorem i807 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 79 := h.g6.c807
theorem i815 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 84 := h.g6.c815
theorem i816 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 85 := h.g6.c816
theorem i823 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 89 := h.g6.c823
theorem i824 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 90 := h.g6.c824
theorem i830 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 68 ∨ v 24 := h.g6.c830
theorem i831 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 157 ∨ v 158 ∨ v 159 ∨ v 160 := h.g6.c831
theorem i832 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 74 := h.g6.c832
theorem i833 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 76 := h.g6.c833
theorem i840 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 79 := h.g6.c840
theorem i848 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 84 := h.g6.c848
theorem i849 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 86 := h.g6.c849
theorem i852 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 57 ∨ v 27 := h.g6.c852
theorem i854 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 59 ∨ v 29 := h.g6.c854
theorem i855 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 60 ∨ v 30 := h.g6.c855
theorem i856 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ v 89 := h.g6.c856
theorem i857 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 91 := h.g6.c857
theorem i864 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164 := h.g6.c864
theorem i865 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 74 := h.g6.c865
theorem i866 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 77 := h.g6.c866
theorem i873 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 79 := h.g6.c873
theorem i881 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 84 := h.g6.c881
theorem i882 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 87 := h.g6.c882
theorem i884 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 56 ∨ v 32 := h.g6.c884
theorem i885 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 57 ∨ v 33 := h.g6.c885
theorem i887 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 59 ∨ v 35 := h.g6.c887
theorem i888 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 60 ∨ v 36 := h.g6.c888
theorem i889 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 89 := h.g7.c889
theorem i890 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 92 := h.g7.c890
theorem i891 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 63 ∨ v 31 := h.g7.c891
theorem i892 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 64 ∨ v 32 := h.g7.c892
theorem i893 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 65 ∨ v 33 := h.g7.c893
theorem i896 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 68 ∨ v 36 := h.g7.c896
theorem i897 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168 := h.g7.c897
theorem i898 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 75 := h.g7.c898
theorem i905 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 := h.g7.c905
theorem i906 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 80 := h.g7.c906
theorem i913 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 85 := h.g7.c913
theorem i914 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 55 := h.g7.c914
theorem i915 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 56 := h.g7.c915
theorem i916 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 57 := h.g7.c916
theorem i917 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 58 := h.g7.c917
theorem i918 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 59 := h.g7.c918
theorem i919 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 60 := h.g7.c919
theorem i920 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 90 := h.g7.c920
theorem i921 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 63 := h.g7.c921
theorem i922 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 64 := h.g7.c922
theorem i923 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 65 := h.g7.c923
theorem i924 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 66 := h.g7.c924
theorem i925 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 67 := h.g7.c925
theorem i926 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 68 := h.g7.c926
theorem i927 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ v 170 ∨ v 171 ∨ v 172 := h.g7.c927
theorem i928 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ v 174 ∨ v 175 ∨ v 176 := h.g7.c928
theorem i929 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 75 := h.g7.c929
theorem i931 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 38 ∨ v 7 := h.g7.c931
theorem i932 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 73 ∨ v 8 := h.g7.c932
theorem i933 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 74 ∨ v 16 := h.g7.c933
theorem i934 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 76 ∨ v 28 := h.g7.c934
theorem i935 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 77 ∨ v 34 := h.g7.c935
theorem i936 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 80 := h.g7.c936
theorem i943 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 85 := h.g7.c943
theorem i944 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 58 := h.g7.c944
theorem i945 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 54 ∨ v 7 := h.g7.c945
theorem i946 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 83 ∨ v 8 := h.g7.c946
theorem i947 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 84 ∨ v 16 := h.g7.c947
theorem i948 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 86 ∨ v 28 := h.g7.c948
theorem i949 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 87 ∨ v 34 := h.g7.c949
theorem i950 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 90 := h.g7.c950
theorem i951 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 66 := h.g7.c951
theorem i952 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 62 ∨ v 7 := h.g7.c952
theorem i953 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 88 ∨ v 8 := h.g7.c953
theorem i954 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 89 ∨ v 16 := h.g7.c954
theorem i955 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 91 ∨ v 28 := h.g7.c955
theorem i956 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 92 ∨ v 34 := h.g7.c956
theorem i957 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 75 := h.g7.c957
theorem i958 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 38 := h.g7.c958
theorem i965 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 80 := h.g7.c965
theorem i973 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 85 := h.g7.c973
theorem i974 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 54 := h.g7.c974
theorem i975 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 55 ∨ v 1 := h.g7.c975
theorem i977 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 57 ∨ v 5 := h.g7.c977
theorem i978 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 58 ∨ v 7 := h.g7.c978
theorem i980 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 60 ∨ v 11 := h.g7.c980
theorem i981 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 90 := h.g7.c981
theorem i982 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 62 := h.g7.c982
theorem i983 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 63 ∨ v 1 := h.g7.c983
theorem i985 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 65 ∨ v 5 := h.g7.c985
theorem i986 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 66 ∨ v 7 := h.g7.c986
theorem i988 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 68 ∨ v 11 := h.g7.c988
theorem i989 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 177 ∨ v 178 ∨ v 179 ∨ v 180 := h.g7.c989
theorem i990 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 75 := h.g7.c990
theorem i991 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 73 := h.g7.c991
theorem i998 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 80 := h.g7.c998
theorem i1006 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 85 := h.g7.c1006
theorem i1007 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 83 := h.g7.c1007
theorem i1008 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 55 ∨ v 3 := h.g7.c1008
theorem i1009 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 56 ∨ v 4 := h.g7.c1009
theorem i1010 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 57 ∨ v 6 := h.g7.c1010
theorem i1011 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 58 ∨ v 8 := h.g7.c1011
theorem i1012 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 59 ∨ v 10 := h.g7.c1012
theorem i1013 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 60 ∨ v 12 := h.g7.c1013
theorem i1014 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 90 := h.g7.c1014
theorem i1015 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 88 := h.g7.c1015
theorem i1017 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 64 ∨ v 4 := h.g7.c1017
theorem i1018 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 65 ∨ v 6 := h.g7.c1018
theorem i1019 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 66 ∨ v 8 := h.g7.c1019
theorem i1021 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 68 ∨ v 12 := h.g7.c1021
theorem i1022 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 := h.g8.c1022
theorem i1023 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 75 := h.g8.c1023
theorem i1024 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 74 := h.g8.c1024
theorem i1031 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 80 := h.g8.c1031
theorem i1039 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 85 := h.g8.c1039
theorem i1040 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 84 := h.g8.c1040
theorem i1042 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 56 ∨ v 14 := h.g8.c1042
theorem i1043 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 57 ∨ v 15 := h.g8.c1043
theorem i1044 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 58 ∨ v 16 := h.g8.c1044
theorem i1047 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 90 := h.g8.c1047
theorem i1048 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 89 := h.g8.c1048
theorem i1049 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 63 ∨ v 13 := h.g8.c1049
theorem i1050 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 64 ∨ v 14 := h.g8.c1050
theorem i1054 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 68 ∨ v 18 := h.g8.c1054
theorem i1055 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 := h.g8.c1055
theorem i1056 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 75 := h.g8.c1056
theorem i1057 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 76 := h.g8.c1057
theorem i1064 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 80 := h.g8.c1064
theorem i1072 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 85 := h.g8.c1072
theorem i1073 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 86 := h.g8.c1073
theorem i1079 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 60 ∨ v 30 := h.g8.c1079
theorem i1080 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 90 := h.g8.c1080
theorem i1081 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 91 := h.g8.c1081
theorem i1084 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 65 ∨ v 27 := h.g8.c1084
theorem i1087 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 68 ∨ v 30 := h.g8.c1087
theorem i1088 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 := h.g8.c1088
theorem i1089 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 75 := h.g8.c1089
theorem i1090 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 77 := h.g8.c1090
theorem i1097 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 80 := h.g8.c1097
theorem i1105 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 85 := h.g8.c1105
theorem i1106 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 87 := h.g8.c1106
theorem i1111 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 59 ∨ v 35 := h.g8.c1111
theorem i1112 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 60 ∨ v 36 := h.g8.c1112
theorem i1113 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 90 := h.g8.c1113
theorem i1114 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 92 := h.g8.c1114
theorem i1115 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 63 ∨ v 31 := h.g8.c1115
theorem i1120 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 68 ∨ v 36 := h.g8.c1120
theorem i1121 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 193 ∨ v 194 ∨ v 195 ∨ v 196 := h.g8.c1121
theorem i1122 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 76 := h.g8.c1122
theorem i1129 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 := h.g8.c1129
theorem i1130 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 81 := h.g8.c1130
theorem i1137 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 86 := h.g8.c1137
theorem i1138 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 55 := h.g8.c1138
theorem i1139 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 56 := h.g8.c1139
theorem i1140 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 57 := h.g8.c1140
theorem i1141 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 58 := h.g8.c1141
theorem i1142 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 59 := h.g8.c1142
theorem i1143 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 60 := h.g8.c1143
theorem i1144 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 91 := h.g8.c1144
theorem i1145 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 63 := h.g8.c1145
theorem i1146 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 64 := h.g8.c1146
theorem i1147 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 65 := h.g8.c1147
theorem i1148 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 66 := h.g8.c1148
theorem i1149 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 67 := h.g8.c1149
theorem i1150 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 68 := h.g8.c1150
theorem i1151 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ v 198 ∨ v 199 ∨ v 200 := h.g8.c1151
theorem i1152 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ v 202 ∨ v 203 ∨ v 204 := h.g8.c1152
theorem i1153 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 76 := h.g8.c1153
theorem i1155 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 38 ∨ v 9 := h.g8.c1155
theorem i1156 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 73 ∨ v 10 := h.g8.c1156
theorem i1157 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 74 ∨ v 17 := h.g8.c1157
theorem i1158 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 75 ∨ v 23 := h.g8.c1158
theorem i1159 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 77 ∨ v 35 := h.g8.c1159
theorem i1160 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 81 := h.g8.c1160
theorem i1167 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 86 := h.g8.c1167
theorem i1168 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 59 := h.g8.c1168
theorem i1169 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 54 ∨ v 9 := h.g8.c1169
theorem i1170 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 83 ∨ v 10 := h.g8.c1170
theorem i1171 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 84 ∨ v 17 := h.g8.c1171
theorem i1172 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 85 ∨ v 23 := h.g8.c1172
theorem i1173 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 87 ∨ v 35 := h.g8.c1173
theorem i1174 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 91 := h.g8.c1174
theorem i1175 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 67 := h.g8.c1175
theorem i1176 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 62 ∨ v 9 := h.g8.c1176
theorem i1177 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 88 ∨ v 10 := h.g8.c1177
theorem i1178 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 89 ∨ v 17 := h.g8.c1178
theorem i1179 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 90 ∨ v 23 := h.g8.c1179
theorem i1180 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 92 ∨ v 35 := h.g8.c1180
theorem i1181 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 76 := h.g8.c1181
theorem i1182 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 38 := h.g8.c1182
theorem i1189 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 81 := h.g9.c1189
theorem i1197 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 86 := h.g9.c1197
theorem i1198 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 54 := h.g9.c1198
theorem i1199 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 55 ∨ v 1 := h.g9.c1199
theorem i1203 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 59 ∨ v 9 := h.g9.c1203
theorem i1204 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 60 ∨ v 11 := h.g9.c1204
theorem i1205 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 91 := h.g9.c1205
theorem i1206 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 62 := h.g9.c1206
theorem i1207 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 63 ∨ v 1 := h.g9.c1207
theorem i1208 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 64 ∨ v 2 := h.g9.c1208
theorem i1211 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 67 ∨ v 9 := h.g9.c1211
theorem i1212 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 68 ∨ v 11 := h.g9.c1212
theorem i1213 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 := h.g9.c1213
theorem i1214 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 76 := h.g9.c1214
theorem i1215 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 73 := h.g9.c1215
theorem i1222 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 81 := h.g9.c1222
theorem i1230 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 86 := h.g9.c1230
theorem i1231 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 83 := h.g9.c1231
theorem i1232 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 55 ∨ v 3 := h.g9.c1232
theorem i1233 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 56 ∨ v 4 := h.g9.c1233
theorem i1235 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 58 ∨ v 8 := h.g9.c1235
theorem i1236 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 59 ∨ v 10 := h.g9.c1236
theorem i1237 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 60 ∨ v 12 := h.g9.c1237
theorem i1238 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 91 := h.g9.c1238
theorem i1239 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 88 := h.g9.c1239
theorem i1240 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 63 ∨ v 3 := h.g9.c1240
theorem i1241 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 64 ∨ v 4 := h.g9.c1241
theorem i1242 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 65 ∨ v 6 := h.g9.c1242
theorem i1243 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 66 ∨ v 8 := h.g9.c1243
theorem i1244 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 67 ∨ v 10 := h.g9.c1244
theorem i1245 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 68 ∨ v 12 := h.g9.c1245
theorem i1246 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 209 ∨ v 210 ∨ v 211 ∨ v 212 := h.g9.c1246
theorem i1247 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 76 := h.g9.c1247
theorem i1248 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 74 := h.g9.c1248
theorem i1255 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 81 := h.g9.c1255
theorem i1263 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 86 := h.g9.c1263
theorem i1264 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 84 := h.g9.c1264
theorem i1265 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 55 ∨ v 13 := h.g9.c1265
theorem i1266 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 56 ∨ v 14 := h.g9.c1266
theorem i1267 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 57 ∨ v 15 := h.g9.c1267
theorem i1268 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 58 ∨ v 16 := h.g9.c1268
theorem i1269 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 59 ∨ v 17 := h.g9.c1269
theorem i1270 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 60 ∨ v 18 := h.g9.c1270
theorem i1271 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 91 := h.g9.c1271
theorem i1272 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 89 := h.g9.c1272
theorem i1273 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 63 ∨ v 13 := h.g9.c1273
theorem i1275 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 65 ∨ v 15 := h.g9.c1275
theorem i1277 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 67 ∨ v 17 := h.g9.c1277
theorem i1278 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 68 ∨ v 18 := h.g9.c1278
theorem i1279 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 213 ∨ v 214 ∨ v 215 ∨ v 216 := h.g9.c1279
theorem i1280 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 76 := h.g9.c1280
theorem i1281 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 75 := h.g9.c1281
theorem i1288 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 81 := h.g9.c1288
theorem i1296 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 86 := h.g9.c1296
theorem i1297 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 85 := h.g9.c1297
theorem i1302 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 59 ∨ v 23 := h.g9.c1302
theorem i1304 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 91 := h.g9.c1304
theorem i1309 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 66 ∨ v 22 := h.g9.c1309
theorem i1311 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 68 ∨ v 24 := h.g9.c1311
theorem i1312 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 217 ∨ v 218 ∨ v 219 ∨ v 220 := h.g9.c1312
theorem i1313 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 76 := h.g9.c1313
theorem i1314 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 77 := h.g9.c1314
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 81 := h.g9.c1321
theorem i1329 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 86 := h.g9.c1329
theorem i1330 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 87 := h.g9.c1330
theorem i1332 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 56 ∨ v 32 := h.g9.c1332
theorem i1335 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 59 ∨ v 35 := h.g9.c1335
theorem i1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 60 ∨ v 36 := h.g9.c1336
theorem i1337 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 91 := h.g9.c1337
theorem i1338 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 92 := h.g9.c1338
theorem i1343 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 67 ∨ v 35 := h.g9.c1343
theorem i1344 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 68 ∨ v 36 := h.g9.c1344
theorem i1345 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224 := h.g9.c1345
theorem i1346 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 77 := h.g9.c1346
theorem i1353 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 := h.g9.c1353
theorem i1354 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 82 := h.g9.c1354
theorem i1361 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 87 := h.g9.c1361
theorem i1362 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 55 := h.g9.c1362
theorem i1363 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 56 := h.g9.c1363
theorem i1364 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 57 := h.g9.c1364
theorem i1365 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 58 := h.g10.c1365
theorem i1366 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 59 := h.g10.c1366
theorem i1367 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 60 := h.g10.c1367
theorem i1368 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 92 := h.g10.c1368
theorem i1369 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 63 := h.g10.c1369
theorem i1370 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 64 := h.g10.c1370
theorem i1371 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 65 := h.g10.c1371
theorem i1372 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 66 := h.g10.c1372
theorem i1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 67 := h.g10.c1373
theorem i1374 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 68 := h.g10.c1374
theorem i1375 (v : Nat → Prop) (h : Inputs v) : v 225 ∨ v 226 ∨ v 227 ∨ v 228 := h.g10.c1375
theorem i1376 (v : Nat → Prop) (h : Inputs v) : v 229 ∨ v 230 ∨ v 231 ∨ v 232 := h.g10.c1376
theorem i1377 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 77 := h.g10.c1377
theorem i1379 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 38 ∨ v 11 := h.g10.c1379
theorem i1380 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 73 ∨ v 12 := h.g10.c1380
theorem i1381 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 74 ∨ v 18 := h.g10.c1381
theorem i1382 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 75 ∨ v 24 := h.g10.c1382
theorem i1383 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 76 ∨ v 30 := h.g10.c1383
theorem i1384 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 82 := h.g10.c1384
theorem i1391 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 87 := h.g10.c1391
theorem i1392 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 60 := h.g10.c1392
theorem i1393 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 54 ∨ v 11 := h.g10.c1393
theorem i1394 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 83 ∨ v 12 := h.g10.c1394
theorem i1395 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 84 ∨ v 18 := h.g10.c1395
theorem i1396 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 85 ∨ v 24 := h.g10.c1396
theorem i1397 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 86 ∨ v 30 := h.g10.c1397
theorem i1398 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 92 := h.g10.c1398
theorem i1399 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 68 := h.g10.c1399
theorem i1400 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 62 ∨ v 11 := h.g10.c1400
theorem i1401 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 88 ∨ v 12 := h.g10.c1401
theorem i1402 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 89 ∨ v 18 := h.g10.c1402
theorem i1403 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 90 ∨ v 24 := h.g10.c1403
theorem i1404 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 91 ∨ v 30 := h.g10.c1404
theorem i1405 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 77 := h.g10.c1405
theorem i1406 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 38 := h.g10.c1406
theorem i1413 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 82 := h.g10.c1413
theorem i1421 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 87 := h.g10.c1421
theorem i1422 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 54 := h.g10.c1422
theorem i1423 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 55 ∨ v 1 := h.g10.c1423
theorem i1424 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 56 ∨ v 2 := h.g10.c1424
theorem i1425 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 57 ∨ v 5 := h.g10.c1425
theorem i1426 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 58 ∨ v 7 := h.g10.c1426
theorem i1427 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 59 ∨ v 9 := h.g10.c1427
theorem i1428 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 60 ∨ v 11 := h.g10.c1428
theorem i1429 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 92 := h.g10.c1429
theorem i1430 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 62 := h.g10.c1430
theorem i1431 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 63 ∨ v 1 := h.g10.c1431
theorem i1434 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 66 ∨ v 7 := h.g10.c1434
theorem i1435 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 67 ∨ v 9 := h.g10.c1435
theorem i1436 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 68 ∨ v 11 := h.g10.c1436
theorem i1437 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 233 ∨ v 234 ∨ v 235 ∨ v 236 := h.g10.c1437
theorem i1438 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 77 := h.g10.c1438
theorem i1439 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 73 := h.g10.c1439
theorem i1446 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 82 := h.g10.c1446
theorem i1454 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 87 := h.g10.c1454
theorem i1455 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 83 := h.g10.c1455
theorem i1456 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 55 ∨ v 3 := h.g10.c1456
theorem i1457 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 56 ∨ v 4 := h.g10.c1457
theorem i1458 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 57 ∨ v 6 := h.g10.c1458
theorem i1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 58 ∨ v 8 := h.g10.c1459
theorem i1460 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 59 ∨ v 10 := h.g10.c1460
theorem i1461 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 60 ∨ v 12 := h.g10.c1461
theorem i1462 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 92 := h.g10.c1462
theorem i1463 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 88 := h.g10.c1463
theorem i1464 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 63 ∨ v 3 := h.g10.c1464
theorem i1465 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 64 ∨ v 4 := h.g10.c1465
theorem i1466 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 65 ∨ v 6 := h.g10.c1466
theorem i1467 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 66 ∨ v 8 := h.g10.c1467
theorem i1468 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 67 ∨ v 10 := h.g10.c1468
theorem i1469 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 68 ∨ v 12 := h.g10.c1469
theorem i1470 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 237 ∨ v 238 ∨ v 239 ∨ v 240 := h.g10.c1470
theorem i1471 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 77 := h.g10.c1471
theorem i1472 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 74 := h.g10.c1472
theorem i1479 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 82 := h.g10.c1479
theorem i1487 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 87 := h.g10.c1487
theorem i1488 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 84 := h.g10.c1488
theorem i1489 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 55 ∨ v 13 := h.g10.c1489
theorem i1490 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 56 ∨ v 14 := h.g10.c1490
theorem i1491 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 57 ∨ v 15 := h.g10.c1491
theorem i1493 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 59 ∨ v 17 := h.g10.c1493
theorem i1494 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 60 ∨ v 18 := h.g11.c1494
theorem i1495 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 92 := h.g11.c1495
theorem i1496 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 89 := h.g11.c1496
theorem i1497 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 63 ∨ v 13 := h.g11.c1497
theorem i1499 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 65 ∨ v 15 := h.g11.c1499
theorem i1502 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 68 ∨ v 18 := h.g11.c1502
theorem i1503 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244 := h.g11.c1503
theorem i1504 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 77 := h.g11.c1504
theorem i1505 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 75 := h.g11.c1505
theorem i1512 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 82 := h.g11.c1512
theorem i1520 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 87 := h.g11.c1520
theorem i1523 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 56 ∨ v 20 := h.g11.c1523
theorem i1525 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 58 ∨ v 22 := h.g11.c1525
theorem i1528 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 92 := h.g11.c1528
theorem i1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 90 := h.g11.c1529
theorem i1530 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 63 ∨ v 19 := h.g11.c1530
theorem i1531 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 64 ∨ v 20 := h.g11.c1531
theorem i1535 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 68 ∨ v 24 := h.g11.c1535
theorem i1536 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 := h.g11.c1536
theorem i1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 77 := h.g11.c1537
theorem i1538 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 76 := h.g11.c1538
theorem i1545 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 82 := h.g11.c1545
theorem i1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 87 := h.g11.c1553
theorem i1554 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 86 := h.g11.c1554
theorem i1556 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 56 ∨ v 26 := h.g11.c1556
theorem i1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 58 ∨ v 28 := h.g11.c1558
theorem i1559 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 59 ∨ v 29 := h.g11.c1559
theorem i1561 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 92 := h.g11.c1561
theorem i1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 91 := h.g11.c1562
theorem i1563 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 63 ∨ v 25 := h.g11.c1563
theorem i1566 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 66 ∨ v 28 := h.g11.c1566
theorem i1568 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 68 ∨ v 30 := h.g11.c1568
theorem i1569 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 249 ∨ v 250 ∨ v 251 ∨ v 252 := h.g11.c1569
theorem i1570 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 := h.g11.c1570
theorem i1571 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 39 := h.g11.c1571
theorem i1578 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 47 := h.g11.c1578
theorem i1585 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 55 := h.g11.c1585
theorem i1586 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 54 := h.g11.c1586
theorem i1587 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 83 := h.g11.c1587
theorem i1588 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 84 := h.g11.c1588
theorem i1589 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 85 := h.g11.c1589
theorem i1590 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 86 := h.g11.c1590
theorem i1591 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 87 := h.g11.c1591
theorem i1592 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 63 := h.g11.c1592
theorem i1593 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 62 := h.g11.c1593
theorem i1594 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 88 := h.g11.c1594
theorem i1595 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 89 := h.g11.c1595
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 90 := h.g11.c1596
theorem i1597 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 91 := h.g11.c1597
theorem i1598 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 92 := h.g11.c1598
theorem i1599 (v : Nat → Prop) (h : Inputs v) : v 253 ∨ v 254 ∨ v 255 ∨ v 256 := h.g11.c1599
theorem i1600 (v : Nat → Prop) (h : Inputs v) : v 257 ∨ v 258 ∨ v 259 ∨ v 260 := h.g11.c1600
theorem i1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 39 := h.g11.c1601
theorem i1608 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 47 := h.g11.c1608
theorem i1610 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 48 ∨ v 2 := h.g11.c1610
theorem i1611 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 49 ∨ v 5 := h.g11.c1611
theorem i1612 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 50 ∨ v 7 := h.g11.c1612
theorem i1613 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 51 ∨ v 9 := h.g11.c1613
theorem i1614 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 52 ∨ v 11 := h.g11.c1614
theorem i1615 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 55 := h.g11.c1615
theorem i1616 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 54 := h.g11.c1616
theorem i1617 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 56 ∨ v 2 := h.g11.c1617
theorem i1618 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 57 ∨ v 5 := h.g11.c1618
theorem i1619 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 58 ∨ v 7 := h.g11.c1619
theorem i1620 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 59 ∨ v 9 := h.g11.c1620
theorem i1621 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 60 ∨ v 11 := h.g11.c1621
theorem i1622 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 63 := h.g11.c1622
theorem i1623 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 62 := h.g11.c1623
theorem i1624 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 64 ∨ v 2 := h.g11.c1624
theorem i1625 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 65 ∨ v 5 := h.g11.c1625
theorem i1626 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 66 ∨ v 7 := h.g11.c1626
theorem i1627 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 67 ∨ v 9 := h.g11.c1627
theorem i1628 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 68 ∨ v 11 := h.g11.c1628
theorem i1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 39 := h.g11.c1629
theorem i1637 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 47 := h.g11.c1637
theorem i1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 48 := h.g11.c1638
theorem i1645 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 55 := h.g11.c1645
theorem i1646 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 56 := h.g11.c1646
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 83 ∨ v 4 := h.g11.c1648
theorem i1652 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 87 ∨ v 32 := h.g11.c1652
theorem i1653 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 63 := h.g12.c1653
theorem i1654 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 64 := h.g12.c1654
theorem i1655 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 62 ∨ v 2 := h.g12.c1655
theorem i1656 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 88 ∨ v 4 := h.g12.c1656
theorem i1657 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 89 ∨ v 14 := h.g12.c1657
theorem i1660 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 92 ∨ v 32 := h.g12.c1660
theorem i1661 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264 := h.g12.c1661
theorem i1662 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 39 := h.g12.c1662
theorem i1670 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 47 := h.g12.c1670
theorem i1671 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 49 := h.g12.c1671
theorem i1678 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 55 := h.g12.c1678
theorem i1679 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 57 := h.g12.c1679
theorem i1680 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 54 ∨ v 5 := h.g12.c1680
theorem i1681 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 83 ∨ v 6 := h.g12.c1681
theorem i1682 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 84 ∨ v 15 := h.g12.c1682
theorem i1683 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 85 ∨ v 21 := h.g12.c1683
theorem i1685 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 87 ∨ v 33 := h.g12.c1685
theorem i1686 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 63 := h.g12.c1686
theorem i1687 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 65 := h.g12.c1687
theorem i1688 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 62 ∨ v 5 := h.g12.c1688
theorem i1690 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 89 ∨ v 15 := h.g12.c1690
theorem i1692 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 91 ∨ v 27 := h.g12.c1692
theorem i1694 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 := h.g12.c1694
theorem i1695 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 39 := h.g12.c1695
theorem i1703 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 47 := h.g12.c1703
theorem i1704 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 50 := h.g12.c1704
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 55 := h.g12.c1711
theorem i1712 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 58 := h.g12.c1712
theorem i1716 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 85 ∨ v 22 := h.g12.c1716
theorem i1719 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 63 := h.g12.c1719
theorem i1720 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 66 := h.g12.c1720
theorem i1722 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 88 ∨ v 8 := h.g12.c1722
theorem i1724 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 90 ∨ v 22 := h.g12.c1724
theorem i1727 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 269 ∨ v 270 ∨ v 271 ∨ v 272 := h.g12.c1727
theorem i1728 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 39 := h.g12.c1728
theorem i1736 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 47 := h.g12.c1736
theorem i1737 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 51 := h.g12.c1737
theorem i1744 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 55 := h.g12.c1744
theorem i1745 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 59 := h.g12.c1745
theorem i1747 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 83 ∨ v 10 := h.g12.c1747
theorem i1748 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 84 ∨ v 17 := h.g12.c1748
theorem i1750 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 86 ∨ v 29 := h.g12.c1750
theorem i1751 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 87 ∨ v 35 := h.g12.c1751
theorem i1752 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 63 := h.g12.c1752
theorem i1753 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 67 := h.g12.c1753
theorem i1754 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 62 ∨ v 9 := h.g12.c1754
theorem i1755 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 88 ∨ v 10 := h.g12.c1755
theorem i1758 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 91 ∨ v 29 := h.g12.c1758
theorem i1759 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 92 ∨ v 35 := h.g12.c1759
theorem i1760 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276 := h.g12.c1760
theorem i1761 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 39 := h.g12.c1761
theorem i1769 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 47 := h.g12.c1769
theorem i1770 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 52 := h.g12.c1770
theorem i1777 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 55 := h.g12.c1777
theorem i1778 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ ¬ v 60 := h.g12.c1778
theorem i1784 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ ¬ v 87 ∨ v 36 := h.g12.c1784
theorem i1785 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 63 := h.g12.c1785
theorem i1786 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 68 := h.g12.c1786
theorem i1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 62 ∨ v 11 := h.g12.c1787
theorem i1788 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 88 ∨ v 12 := h.g12.c1788
theorem i1792 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ ¬ v 92 ∨ v 36 := h.g12.c1792
theorem i1793 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280 := h.g12.c1793
theorem i1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 := h.g12.c1794
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 40 := h.g12.c1795
theorem i1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 48 := h.g12.c1802
theorem i1809 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 56 := h.g12.c1809
theorem i1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 54 := h.g12.c1810
theorem i1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 83 := h.g12.c1811
theorem i1812 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 84 := h.g12.c1812
theorem i1813 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 85 := h.g12.c1813
theorem i1814 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 86 := h.g12.c1814
theorem i1815 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 87 := h.g12.c1815
theorem i1816 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 64 := h.g12.c1816
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 62 := h.g12.c1817
theorem i1818 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 88 := h.g12.c1818
theorem i1819 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 89 := h.g12.c1819
theorem i1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 90 := h.g12.c1820
theorem i1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 91 := h.g12.c1821
theorem i1822 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 92 := h.g12.c1822
theorem i1823 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 282 ∨ v 283 ∨ v 284 := h.g12.c1823
theorem i1824 (v : Nat → Prop) (h : Inputs v) : v 285 ∨ v 286 ∨ v 287 ∨ v 288 := h.g13.c1824
theorem i1825 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 40 := h.g13.c1825
theorem i1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 48 := h.g13.c1832
theorem i1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 47 ∨ v 3 := h.g13.c1834
theorem i1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 49 ∨ v 6 := h.g13.c1835
theorem i1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 50 ∨ v 8 := h.g13.c1836
theorem i1837 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 51 ∨ v 10 := h.g13.c1837
theorem i1838 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 52 ∨ v 12 := h.g13.c1838
theorem i1839 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 56 := h.g13.c1839
theorem i1840 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 83 := h.g13.c1840
theorem i1841 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 55 ∨ v 3 := h.g13.c1841
theorem i1842 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 57 ∨ v 6 := h.g13.c1842
theorem i1843 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 58 ∨ v 8 := h.g13.c1843
theorem i1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 59 ∨ v 10 := h.g13.c1844
theorem i1845 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 60 ∨ v 12 := h.g13.c1845
theorem i1846 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 64 := h.g13.c1846
theorem i1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 88 := h.g13.c1847
theorem i1848 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 63 ∨ v 3 := h.g13.c1848
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 65 ∨ v 6 := h.g13.c1849
theorem i1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 66 ∨ v 8 := h.g13.c1850
theorem i1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 67 ∨ v 10 := h.g13.c1851
theorem i1852 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 68 ∨ v 12 := h.g13.c1852
theorem i1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 40 := h.g13.c1853
theorem i1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 48 := h.g13.c1861
theorem i1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 47 := h.g13.c1862
theorem i1869 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 56 := h.g13.c1869
theorem i1870 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 55 := h.g13.c1870
theorem i1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 54 ∨ v 1 := h.g13.c1871
theorem i1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 86 ∨ v 25 := h.g13.c1875
theorem i1876 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 87 ∨ v 31 := h.g13.c1876
theorem i1877 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 64 := h.g13.c1877
theorem i1878 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 63 := h.g13.c1878
theorem i1879 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 62 ∨ v 1 := h.g13.c1879
theorem i1885 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 289 ∨ v 290 ∨ v 291 ∨ v 292 := h.g13.c1885
theorem i1886 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 40 := h.g13.c1886
theorem i1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 48 := h.g13.c1894
theorem i1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 49 := h.g13.c1895
theorem i1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 56 := h.g13.c1902
theorem i1903 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 57 := h.g13.c1903
theorem i1904 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 54 ∨ v 5 := h.g13.c1904
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 83 ∨ v 6 := h.g13.c1905
theorem i1906 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 84 ∨ v 15 := h.g13.c1906
theorem i1910 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 64 := h.g13.c1910
theorem i1911 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 65 := h.g13.c1911
theorem i1913 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 88 ∨ v 6 := h.g13.c1913
theorem i1914 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 89 ∨ v 15 := h.g13.c1914
theorem i1917 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 92 ∨ v 33 := h.g13.c1917
theorem i1918 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 293 ∨ v 294 ∨ v 295 ∨ v 296 := h.g13.c1918
theorem i1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 40 := h.g13.c1919
theorem i1927 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 48 := h.g13.c1927
theorem i1928 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 50 := h.g13.c1928
theorem i1935 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 56 := h.g13.c1935
theorem i1936 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 58 := h.g13.c1936
theorem i1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 54 ∨ v 7 := h.g13.c1937
theorem i1943 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 64 := h.g13.c1943
theorem i1944 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 66 := h.g13.c1944
theorem i1945 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 62 ∨ v 7 := h.g13.c1945
theorem i1948 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 90 ∨ v 22 := h.g13.c1948
theorem i1951 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 297 ∨ v 298 ∨ v 299 ∨ v 300 := h.g13.c1951
theorem i1952 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 40 := h.g13.c1952
theorem i1960 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 48 := h.g13.c1960
theorem i1961 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 51 := h.g13.c1961
theorem i1968 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 56 := h.g13.c1968
theorem i1969 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 59 := h.g13.c1969
theorem i1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 54 ∨ v 9 := h.g13.c1970
theorem i1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 83 ∨ v 10 := h.g13.c1971
theorem i1972 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 84 ∨ v 17 := h.g13.c1972
theorem i1974 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 86 ∨ v 29 := h.g13.c1974
theorem i1975 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 87 ∨ v 35 := h.g13.c1975
theorem i1976 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 64 := h.g13.c1976
theorem i1977 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 67 := h.g13.c1977
theorem i1982 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 91 ∨ v 29 := h.g13.c1982
theorem i1984 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 := h.g13.c1984
theorem i1985 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 40 := h.g13.c1985
theorem i1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 48 := h.g13.c1993
theorem i1994 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 52 := h.g13.c1994
theorem i2001 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 56 := h.g13.c2001
theorem i2002 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 60 := h.g13.c2002
theorem i2003 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 54 ∨ v 11 := h.g13.c2003
theorem i2005 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 84 ∨ v 18 := h.g13.c2005
theorem i2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 87 ∨ v 36 := h.g14.c2008
theorem i2009 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 64 := h.g14.c2009
theorem i2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 68 := h.g14.c2010
theorem i2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 62 ∨ v 11 := h.g14.c2011
theorem i2015 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 91 ∨ v 30 := h.g14.c2015
theorem i2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 92 ∨ v 36 := h.g14.c2016
theorem i2017 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308 := h.g14.c2017
theorem i2018 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 := h.g14.c2018
theorem i2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 41 := h.g14.c2019
theorem i2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 49 := h.g14.c2026
theorem i2033 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 57 := h.g14.c2033
theorem i2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 54 := h.g14.c2034
theorem i2035 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 83 := h.g14.c2035
theorem i2036 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 84 := h.g14.c2036
theorem i2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 85 := h.g14.c2037
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 86 := h.g14.c2038
theorem i2039 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 87 := h.g14.c2039
theorem i2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 65 := h.g14.c2040
theorem i2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 62 := h.g14.c2041
theorem i2042 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 88 := h.g14.c2042
theorem i2043 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 89 := h.g14.c2043
theorem i2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 90 := h.g14.c2044
theorem i2045 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 91 := h.g14.c2045
theorem i2046 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 92 := h.g14.c2046
theorem i2047 (v : Nat → Prop) (h : Inputs v) : v 309 ∨ v 310 ∨ v 311 ∨ v 312 := h.g14.c2047
theorem i2048 (v : Nat → Prop) (h : Inputs v) : v 313 ∨ v 314 ∨ v 315 ∨ v 316 := h.g14.c2048
theorem i2049 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 41 := h.g14.c2049
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 49 := h.g14.c2056
theorem i2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 47 ∨ v 13 := h.g14.c2058
theorem i2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 48 ∨ v 14 := h.g14.c2059
theorem i2060 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 50 ∨ v 16 := h.g14.c2060
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 51 ∨ v 17 := h.g14.c2061
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 52 ∨ v 18 := h.g14.c2062
theorem i2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 57 := h.g14.c2063
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 84 := h.g14.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 55 ∨ v 13 := h.g14.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 56 ∨ v 14 := h.g14.c2066
theorem i2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 58 ∨ v 16 := h.g14.c2067
theorem i2068 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 59 ∨ v 17 := h.g14.c2068
theorem i2069 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 60 ∨ v 18 := h.g14.c2069
theorem i2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 65 := h.g14.c2070
theorem i2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 89 := h.g14.c2071
theorem i2072 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 63 ∨ v 13 := h.g14.c2072
theorem i2073 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 64 ∨ v 14 := h.g14.c2073
theorem i2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 66 ∨ v 16 := h.g14.c2074
theorem i2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 67 ∨ v 17 := h.g14.c2075
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 68 ∨ v 18 := h.g14.c2076
theorem i2077 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 41 := h.g14.c2077
theorem i2085 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 49 := h.g14.c2085
theorem i2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ ¬ v 47 := h.g14.c2086
theorem i2093 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 57 := h.g14.c2093
theorem i2094 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 55 := h.g14.c2094
theorem i2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 54 ∨ v 1 := h.g14.c2095
theorem i2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 83 ∨ v 3 := h.g14.c2096
theorem i2098 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 85 ∨ v 19 := h.g14.c2098
theorem i2099 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 86 ∨ v 25 := h.g14.c2099
theorem i2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 87 ∨ v 31 := h.g14.c2100
theorem i2101 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 65 := h.g14.c2101
theorem i2102 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 63 := h.g14.c2102
theorem i2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 62 ∨ v 1 := h.g14.c2103
theorem i2104 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 88 ∨ v 3 := h.g14.c2104
theorem i2107 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 91 ∨ v 25 := h.g14.c2107
theorem i2108 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 92 ∨ v 31 := h.g14.c2108
theorem i2109 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 317 ∨ v 318 ∨ v 319 ∨ v 320 := h.g14.c2109
theorem i2110 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 41 := h.g14.c2110
theorem i2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 49 := h.g14.c2118
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 48 := h.g14.c2119
theorem i2126 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 57 := h.g14.c2126
theorem i2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 56 := h.g14.c2127
theorem i2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 83 ∨ v 4 := h.g14.c2129
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 85 ∨ v 20 := h.g14.c2131
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 87 ∨ v 32 := h.g14.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 65 := h.g14.c2134
theorem i2135 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 64 := h.g14.c2135
theorem i2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 62 ∨ v 2 := h.g14.c2136
theorem i2137 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 88 ∨ v 4 := h.g14.c2137
theorem i2141 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 92 ∨ v 32 := h.g14.c2141
theorem i2142 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324 := h.g14.c2142
theorem i2143 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 41 := h.g14.c2143
theorem i2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 49 := h.g14.c2151
theorem i2152 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 50 := h.g15.c2152
theorem i2159 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 57 := h.g15.c2159
theorem i2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 58 := h.g15.c2160
theorem i2161 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 54 ∨ v 7 := h.g15.c2161
theorem i2164 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 85 ∨ v 22 := h.g15.c2164
theorem i2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 65 := h.g15.c2167
theorem i2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 66 := h.g15.c2168
theorem i2173 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 91 ∨ v 28 := h.g15.c2173
theorem i2174 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 92 ∨ v 34 := h.g15.c2174
theorem i2175 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328 := h.g15.c2175
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 41 := h.g15.c2176
theorem i2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 49 := h.g15.c2184
theorem i2185 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 51 := h.g15.c2185
theorem i2192 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 57 := h.g15.c2192
theorem i2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 59 := h.g15.c2193
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 83 ∨ v 10 := h.g15.c2195
theorem i2196 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 84 ∨ v 17 := h.g15.c2196
theorem i2198 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 86 ∨ v 29 := h.g15.c2198
theorem i2199 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 87 ∨ v 35 := h.g15.c2199
theorem i2200 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 65 := h.g15.c2200
theorem i2201 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 67 := h.g15.c2201
theorem i2202 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 62 ∨ v 9 := h.g15.c2202
theorem i2203 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 88 ∨ v 10 := h.g15.c2203
theorem i2204 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 89 ∨ v 17 := h.g15.c2204
theorem i2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 90 ∨ v 23 := h.g15.c2205
theorem i2206 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 91 ∨ v 29 := h.g15.c2206
theorem i2208 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 329 ∨ v 330 ∨ v 331 ∨ v 332 := h.g15.c2208
theorem i2209 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 41 := h.g15.c2209
theorem i2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 49 := h.g15.c2217
theorem i2218 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 52 := h.g15.c2218
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 57 := h.g15.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 60 := h.g15.c2226
theorem i2228 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 83 ∨ v 12 := h.g15.c2228
theorem i2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 85 ∨ v 24 := h.g15.c2230
theorem i2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 86 ∨ v 30 := h.g15.c2231
theorem i2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 87 ∨ v 36 := h.g15.c2232
theorem i2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 65 := h.g15.c2233
theorem i2234 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 68 := h.g15.c2234
theorem i2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 88 ∨ v 12 := h.g15.c2236
theorem i2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 91 ∨ v 30 := h.g15.c2239
theorem i2240 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 92 ∨ v 36 := h.g15.c2240
theorem i2241 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336 := h.g15.c2241
theorem i2242 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 := h.g15.c2242
theorem i2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 42 := h.g15.c2243
theorem i2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 50 := h.g15.c2250
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 58 := h.g15.c2257
theorem i2258 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 54 := h.g15.c2258
theorem i2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 83 := h.g15.c2259
theorem i2260 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 84 := h.g15.c2260
theorem i2261 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 85 := h.g15.c2261
theorem i2262 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 86 := h.g15.c2262
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 87 := h.g15.c2263
theorem i2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 66 := h.g15.c2264
theorem i2265 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 62 := h.g15.c2265
theorem i2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 88 := h.g15.c2266
theorem i2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 89 := h.g15.c2267
theorem i2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 90 := h.g15.c2268
theorem i2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 91 := h.g15.c2269
theorem i2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 92 := h.g15.c2270
theorem i2271 (v : Nat → Prop) (h : Inputs v) : v 337 ∨ v 338 ∨ v 339 ∨ v 340 := h.g15.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : v 341 ∨ v 342 ∨ v 343 ∨ v 344 := h.g15.c2272
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 42 := h.g15.c2273
theorem i2280 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 50 := h.g15.c2280
theorem i2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 47 ∨ v 19 := h.g15.c2282
theorem i2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 48 ∨ v 20 := h.g15.c2283
theorem i2284 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 49 ∨ v 21 := h.g15.c2284
theorem i2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 51 ∨ v 23 := h.g15.c2285
theorem i2286 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 52 ∨ v 24 := h.g15.c2286
theorem i2287 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 58 := h.g15.c2287
theorem i2288 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 85 := h.g15.c2288
theorem i2289 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 55 ∨ v 19 := h.g15.c2289
theorem i2290 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 56 ∨ v 20 := h.g15.c2290
theorem i2291 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 57 ∨ v 21 := h.g15.c2291
theorem i2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 59 ∨ v 23 := h.g15.c2292
theorem i2293 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 60 ∨ v 24 := h.g15.c2293
theorem i2294 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 66 := h.g15.c2294
theorem i2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 90 := h.g15.c2295
theorem i2296 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 63 ∨ v 19 := h.g15.c2296
theorem i2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 64 ∨ v 20 := h.g15.c2297
theorem i2298 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 65 ∨ v 21 := h.g15.c2298
theorem i2299 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 67 ∨ v 23 := h.g16.c2299
theorem i2300 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 68 ∨ v 24 := h.g16.c2300
theorem i2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 42 := h.g16.c2301
theorem i2309 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 50 := h.g16.c2309
theorem i2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 47 := h.g16.c2310
theorem i2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 58 := h.g16.c2317
theorem i2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 55 := h.g16.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 54 ∨ v 1 := h.g16.c2319
theorem i2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 83 ∨ v 3 := h.g16.c2320
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 84 ∨ v 13 := h.g16.c2321
theorem i2323 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 86 ∨ v 25 := h.g16.c2323
theorem i2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 87 ∨ v 31 := h.g16.c2324
theorem i2325 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 66 := h.g16.c2325
theorem i2326 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 63 := h.g16.c2326
theorem i2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 62 ∨ v 1 := h.g16.c2327
theorem i2328 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 88 ∨ v 3 := h.g16.c2328
theorem i2329 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 89 ∨ v 13 := h.g16.c2329
theorem i2331 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 91 ∨ v 25 := h.g16.c2331
theorem i2333 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 := h.g16.c2333
theorem i2334 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 42 := h.g16.c2334
theorem i2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 50 := h.g16.c2342
theorem i2343 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 48 := h.g16.c2343
theorem i2350 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 58 := h.g16.c2350
theorem i2351 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 56 := h.g16.c2351
theorem i2352 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 54 ∨ v 2 := h.g16.c2352
theorem i2353 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 83 ∨ v 4 := h.g16.c2353
theorem i2357 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 87 ∨ v 32 := h.g16.c2357
theorem i2358 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 66 := h.g16.c2358
theorem i2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 64 := h.g16.c2359
theorem i2360 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 62 ∨ v 2 := h.g16.c2360
theorem i2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 88 ∨ v 4 := h.g16.c2361
theorem i2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 89 ∨ v 14 := h.g16.c2362
theorem i2366 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352 := h.g16.c2366
theorem i2367 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 42 := h.g16.c2367
theorem i2375 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 50 := h.g16.c2375
theorem i2376 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 49 := h.g16.c2376
theorem i2383 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 58 := h.g16.c2383
theorem i2384 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 57 := h.g16.c2384
theorem i2385 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 54 ∨ v 5 := h.g16.c2385
theorem i2386 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 83 ∨ v 6 := h.g16.c2386
theorem i2387 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 84 ∨ v 15 := h.g16.c2387
theorem i2390 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 87 ∨ v 33 := h.g16.c2390
theorem i2391 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 66 := h.g16.c2391
theorem i2392 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 65 := h.g16.c2392
theorem i2393 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 62 ∨ v 5 := h.g16.c2393
theorem i2395 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 89 ∨ v 15 := h.g16.c2395
theorem i2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 92 ∨ v 33 := h.g16.c2398
theorem i2399 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 353 ∨ v 354 ∨ v 355 ∨ v 356 := h.g16.c2399
theorem i2400 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 42 := h.g16.c2400
theorem i2408 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 50 := h.g16.c2408
theorem i2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 51 := h.g16.c2409
theorem i2416 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 58 := h.g16.c2416
theorem i2417 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 59 := h.g16.c2417
theorem i2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 54 ∨ v 9 := h.g16.c2418
theorem i2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 83 ∨ v 10 := h.g16.c2419
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 84 ∨ v 17 := h.g16.c2420
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 85 ∨ v 23 := h.g16.c2421
theorem i2422 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 86 ∨ v 29 := h.g16.c2422
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 87 ∨ v 35 := h.g16.c2423
theorem i2424 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 66 := h.g16.c2424
theorem i2425 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 67 := h.g16.c2425
theorem i2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 62 ∨ v 9 := h.g16.c2426
theorem i2427 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 88 ∨ v 10 := h.g16.c2427
theorem i2428 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 89 ∨ v 17 := h.g16.c2428
theorem i2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 91 ∨ v 29 := h.g16.c2430
theorem i2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 92 ∨ v 35 := h.g16.c2431
theorem i2432 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 357 ∨ v 358 ∨ v 359 ∨ v 360 := h.g16.c2432
theorem i2433 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 42 := h.g16.c2433
theorem i2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 50 := h.g16.c2441
theorem i2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 52 := h.g16.c2442
theorem i2449 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 58 := h.g16.c2449
theorem i2450 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 60 := h.g16.c2450
theorem i2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 83 ∨ v 12 := h.g16.c2452
theorem i2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 86 ∨ v 30 := h.g16.c2455
theorem i2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 87 ∨ v 36 := h.g16.c2456
theorem i2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 66 := h.g16.c2457
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 68 := h.g16.c2458
theorem i2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 89 ∨ v 18 := h.g16.c2461
theorem i2462 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 90 ∨ v 24 := h.g16.c2462
theorem i2463 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 91 ∨ v 30 := h.g16.c2463
theorem i2464 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 92 ∨ v 36 := h.g17.c2464
theorem i2465 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 := h.g17.c2465
theorem i2466 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 := h.g17.c2466
theorem i2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 43 := h.g17.c2467
theorem i2474 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 51 := h.g17.c2474
theorem i2481 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 59 := h.g17.c2481
theorem i2482 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 54 := h.g17.c2482
theorem i2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 83 := h.g17.c2483
theorem i2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 84 := h.g17.c2484
theorem i2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 85 := h.g17.c2485
theorem i2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 86 := h.g17.c2486
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 87 := h.g17.c2487
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 67 := h.g17.c2488
theorem i2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 62 := h.g17.c2489
theorem i2490 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 88 := h.g17.c2490
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 89 := h.g17.c2491
theorem i2492 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 90 := h.g17.c2492
theorem i2493 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 91 := h.g17.c2493
theorem i2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 92 := h.g17.c2494
theorem i2495 (v : Nat → Prop) (h : Inputs v) : v 365 ∨ v 366 ∨ v 367 ∨ v 368 := h.g17.c2495
theorem i2496 (v : Nat → Prop) (h : Inputs v) : v 369 ∨ v 370 ∨ v 371 ∨ v 372 := h.g17.c2496
theorem i2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 43 := h.g17.c2497
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 51 := h.g17.c2504
theorem i2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 47 ∨ v 25 := h.g17.c2506
theorem i2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 48 ∨ v 26 := h.g17.c2507
theorem i2508 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 49 ∨ v 27 := h.g17.c2508
theorem i2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 50 ∨ v 28 := h.g17.c2509
theorem i2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 52 ∨ v 30 := h.g17.c2510
theorem i2511 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 59 := h.g17.c2511
theorem i2512 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 86 := h.g17.c2512
theorem i2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 55 ∨ v 25 := h.g17.c2513
theorem i2514 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 56 ∨ v 26 := h.g17.c2514
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 57 ∨ v 27 := h.g17.c2515
theorem i2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 58 ∨ v 28 := h.g17.c2516
theorem i2517 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 60 ∨ v 30 := h.g17.c2517
theorem i2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 67 := h.g17.c2518
theorem i2519 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 91 := h.g17.c2519
theorem i2520 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 63 ∨ v 25 := h.g17.c2520
theorem i2521 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 64 ∨ v 26 := h.g17.c2521
theorem i2522 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 65 ∨ v 27 := h.g17.c2522
theorem i2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 66 ∨ v 28 := h.g17.c2523
theorem i2524 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 68 ∨ v 30 := h.g17.c2524
theorem i2525 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 43 := h.g17.c2525
theorem i2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 51 := h.g17.c2533
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 47 := h.g17.c2534
theorem i2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 59 := h.g17.c2541
theorem i2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 55 := h.g17.c2542
theorem i2543 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 54 ∨ v 1 := h.g17.c2543
theorem i2544 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 83 ∨ v 3 := h.g17.c2544
theorem i2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 84 ∨ v 13 := h.g17.c2545
theorem i2547 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 86 ∨ v 25 := h.g17.c2547
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 67 := h.g17.c2549
theorem i2550 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 63 := h.g17.c2550
theorem i2551 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 62 ∨ v 1 := h.g17.c2551
theorem i2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 88 ∨ v 3 := h.g17.c2552
theorem i2553 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 89 ∨ v 13 := h.g17.c2553
theorem i2557 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 373 ∨ v 374 ∨ v 375 ∨ v 376 := h.g17.c2557
theorem i2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 43 := h.g17.c2558
theorem i2566 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 51 := h.g17.c2566
theorem i2567 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 48 := h.g17.c2567
theorem i2574 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 59 := h.g17.c2574
theorem i2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 56 := h.g17.c2575
theorem i2576 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 54 ∨ v 2 := h.g17.c2576
theorem i2577 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 83 ∨ v 4 := h.g17.c2577
theorem i2579 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 85 ∨ v 20 := h.g17.c2579
theorem i2582 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 67 := h.g17.c2582
theorem i2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 64 := h.g17.c2583
theorem i2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 62 ∨ v 2 := h.g17.c2584
theorem i2585 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 88 ∨ v 4 := h.g17.c2585
theorem i2586 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 89 ∨ v 14 := h.g17.c2586
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 92 ∨ v 32 := h.g17.c2589
theorem i2590 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 377 ∨ v 378 ∨ v 379 ∨ v 380 := h.g17.c2590
theorem i2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 43 := h.g17.c2591
theorem i2599 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 51 := h.g17.c2599
theorem i2600 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 49 := h.g17.c2600
theorem i2607 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ v 59 := h.g17.c2607
theorem i2608 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 57 := h.g17.c2608
theorem i2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 54 ∨ v 5 := h.g17.c2609
theorem i2610 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 83 ∨ v 6 := h.g17.c2610
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 84 ∨ v 15 := h.g17.c2611
theorem i2612 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 85 ∨ v 21 := h.g18.c2612
theorem i2615 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ v 67 := h.g18.c2615
theorem i2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 65 := h.g18.c2616
theorem i2617 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 62 ∨ v 5 := h.g18.c2617
theorem i2618 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 88 ∨ v 6 := h.g18.c2618
theorem i2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 89 ∨ v 15 := h.g18.c2619
theorem i2621 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 91 ∨ v 27 := h.g18.c2621
theorem i2622 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 92 ∨ v 33 := h.g18.c2622
theorem i2623 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384 := h.g18.c2623
theorem i2624 (v : Nat → Prop) (h : Inputs v) : ¬ v 385 ∨ v 43 := h.g18.c2624
theorem i2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ v 51 := h.g18.c2632
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ ¬ v 50 := h.g18.c2633
theorem i2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 59 := h.g18.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ ¬ v 58 := h.g18.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ ¬ v 54 ∨ v 7 := h.g18.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ ¬ v 83 ∨ v 8 := h.g18.c2643
theorem i2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ v 67 := h.g18.c2648
theorem i2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 66 := h.g18.c2649
theorem i2656 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 385 ∨ v 386 ∨ v 387 ∨ v 388 := h.g18.c2656
theorem i2657 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ v 43 := h.g18.c2657
theorem i2665 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ v 51 := h.g18.c2665
theorem i2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ ¬ v 52 := h.g18.c2666
theorem i2673 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ v 59 := h.g18.c2673
theorem i2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 60 := h.g18.c2674
theorem i2676 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 83 ∨ v 12 := h.g18.c2676
theorem i2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 84 ∨ v 18 := h.g18.c2677
theorem i2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 87 ∨ v 36 := h.g18.c2680
theorem i2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 67 := h.g18.c2681
theorem i2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 68 := h.g18.c2682
theorem i2683 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 62 ∨ v 11 := h.g18.c2683
theorem i2684 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 88 ∨ v 12 := h.g18.c2684
theorem i2685 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 89 ∨ v 18 := h.g18.c2685
theorem i2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 92 ∨ v 36 := h.g18.c2688
theorem i2689 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 389 ∨ v 390 ∨ v 391 ∨ v 392 := h.g18.c2689
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 := h.g18.c2690
theorem i2691 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 44 := h.g18.c2691
theorem i2698 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 52 := h.g18.c2698
theorem i2705 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 60 := h.g18.c2705
theorem i2706 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 54 := h.g18.c2706
theorem i2707 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 83 := h.g18.c2707
theorem i2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 84 := h.g18.c2708
theorem i2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 85 := h.g18.c2709
theorem i2710 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 86 := h.g18.c2710
theorem i2711 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 87 := h.g18.c2711
theorem i2712 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 68 := h.g18.c2712
theorem i2713 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 62 := h.g18.c2713
theorem i2714 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 88 := h.g18.c2714
theorem i2715 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 89 := h.g18.c2715
theorem i2716 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 90 := h.g18.c2716
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 91 := h.g18.c2717
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 92 := h.g18.c2718
theorem i2719 (v : Nat → Prop) (h : Inputs v) : v 393 ∨ v 394 ∨ v 395 ∨ v 396 := h.g18.c2719
theorem i2720 (v : Nat → Prop) (h : Inputs v) : v 397 ∨ v 398 ∨ v 399 ∨ v 400 := h.g18.c2720
theorem i2721 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 44 := h.g18.c2721
theorem i2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 52 := h.g18.c2728
theorem i2730 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 47 ∨ v 31 := h.g18.c2730
theorem i2731 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 48 ∨ v 32 := h.g18.c2731
theorem i2732 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 49 ∨ v 33 := h.g18.c2732
theorem i2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 50 ∨ v 34 := h.g18.c2733
theorem i2734 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 51 ∨ v 35 := h.g18.c2734
theorem i2735 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 60 := h.g18.c2735
theorem i2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 87 := h.g18.c2736
theorem i2737 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 55 ∨ v 31 := h.g18.c2737
theorem i2738 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 56 ∨ v 32 := h.g18.c2738
theorem i2739 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 57 ∨ v 33 := h.g18.c2739
theorem i2740 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 58 ∨ v 34 := h.g18.c2740
theorem i2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 59 ∨ v 35 := h.g18.c2741
theorem i2742 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 68 := h.g18.c2742
theorem i2743 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 92 := h.g18.c2743
theorem i2744 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 63 ∨ v 31 := h.g18.c2744
theorem i2745 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 64 ∨ v 32 := h.g18.c2745
theorem i2746 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 65 ∨ v 33 := h.g18.c2746
theorem i2747 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 66 ∨ v 34 := h.g18.c2747
theorem i2748 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 67 ∨ v 35 := h.g18.c2748
theorem i2749 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 44 := h.g18.c2749
theorem i2757 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 52 := h.g18.c2757
theorem i2758 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 47 := h.g18.c2758
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ v 60 := h.g18.c2765
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 83 ∨ v 3 := h.g18.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 84 ∨ v 13 := h.g18.c2769
theorem i2773 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ v 68 := h.g19.c2773
theorem i2774 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 63 := h.g19.c2774
theorem i2781 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 401 ∨ v 402 ∨ v 403 ∨ v 404 := h.g19.c2781
theorem i2782 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 44 := h.g19.c2782
theorem i2790 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 52 := h.g19.c2790
theorem i2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 48 := h.g19.c2791
theorem i2798 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 60 := h.g19.c2798
theorem i2800 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 54 ∨ v 2 := h.g19.c2800
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 83 ∨ v 4 := h.g19.c2801
theorem i2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 68 := h.g19.c2806
theorem i2807 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 64 := h.g19.c2807
theorem i2814 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408 := h.g19.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 44 := h.g19.c2815
theorem i2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ v 52 := h.g19.c2823
theorem i2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ ¬ v 49 := h.g19.c2824
theorem i2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 60 := h.g19.c2831
theorem i2833 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 54 ∨ v 5 := h.g19.c2833
theorem i2834 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 83 ∨ v 6 := h.g19.c2834
theorem i2835 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 84 ∨ v 15 := h.g19.c2835
theorem i2839 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 68 := h.g19.c2839
theorem i2840 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 65 := h.g19.c2840
theorem i2847 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 409 ∨ v 410 ∨ v 411 ∨ v 412 := h.g19.c2847
theorem i2848 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 44 := h.g19.c2848
theorem i2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 52 := h.g19.c2856
theorem i2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 50 := h.g19.c2857
theorem i2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ v 60 := h.g19.c2864
theorem i2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 54 ∨ v 7 := h.g19.c2866
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 83 ∨ v 8 := h.g19.c2867
theorem i2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 85 ∨ v 22 := h.g19.c2869
theorem i2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ v 68 := h.g19.c2872
theorem i2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 66 := h.g19.c2873
theorem i2880 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 413 ∨ v 414 ∨ v 415 ∨ v 416 := h.g19.c2880
theorem i2881 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ v 44 := h.g19.c2881
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 52 := h.g19.c2889
theorem i2890 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 51 := h.g19.c2890
theorem i2897 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 60 := h.g19.c2897
theorem i2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 54 ∨ v 9 := h.g19.c2899
theorem i2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 84 ∨ v 17 := h.g19.c2901
theorem i2903 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 86 ∨ v 29 := h.g19.c2903
theorem i2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 87 ∨ v 35 := h.g19.c2904
theorem i2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 68 := h.g19.c2905
theorem i2906 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 67 := h.g19.c2906
theorem i2907 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 62 ∨ v 9 := h.g19.c2907
theorem i2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 88 ∨ v 10 := h.g19.c2908
theorem i2909 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 89 ∨ v 17 := h.g19.c2909
theorem i2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 90 ∨ v 23 := h.g19.c2910
theorem i2911 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 91 ∨ v 29 := h.g19.c2911
theorem i2912 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 92 ∨ v 35 := h.g19.c2912
theorem i2913 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 417 ∨ v 418 ∨ v 419 ∨ v 420 := h.g19.c2913
theorem i2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 73 ∨ v 421 := h.g19.c2924
theorem i2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 75 ∨ v 421 := h.g19.c2925
theorem i2926 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 76 ∨ v 421 := h.g19.c2926
theorem i2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 145 ∨ ¬ v 77 ∨ v 421 := h.g19.c2927
theorem i2929 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 173 ∨ ¬ v 74 ∨ v 421 := h.g19.c2929
theorem i2931 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 173 ∨ ¬ v 77 ∨ v 421 := h.g19.c2931
theorem i2932 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 201 ∨ ¬ v 73 ∨ v 421 := h.g19.c2932
theorem i2935 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421 := h.g19.c2935
theorem i2936 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 73 ∨ v 421 := h.g19.c2936
theorem i2937 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421 := h.g19.c2937
theorem i2938 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 75 ∨ v 421 := h.g19.c2938
theorem i2939 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 229 ∨ ¬ v 76 ∨ v 421 := h.g19.c2939
theorem i2940 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 145 ∨ ¬ v 38 ∨ v 421 := h.g19.c2940
theorem i2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 145 ∨ ¬ v 75 ∨ v 421 := h.g19.c2941
theorem i2943 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 145 ∨ ¬ v 77 ∨ v 421 := h.g19.c2943
theorem i2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 38 ∨ v 421 := h.g19.c2944
theorem i2945 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 74 ∨ v 421 := h.g19.c2945
theorem i2946 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 76 ∨ v 421 := h.g19.c2946
theorem i2947 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 173 ∨ ¬ v 77 ∨ v 421 := h.g19.c2947
theorem i2948 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 201 ∨ ¬ v 38 ∨ v 421 := h.g19.c2948
theorem i2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 201 ∨ ¬ v 75 ∨ v 421 := h.g19.c2950
theorem i2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421 := h.g19.c2951
theorem i2953 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421 := h.g19.c2953
theorem i2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 229 ∨ ¬ v 76 ∨ v 421 := h.g19.c2955
theorem i2956 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 173 ∨ ¬ v 38 ∨ v 421 := h.g19.c2956
theorem i2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 173 ∨ ¬ v 76 ∨ v 421 := h.g19.c2958
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 201 ∨ ¬ v 38 ∨ v 421 := h.g19.c2960
theorem i2961 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 201 ∨ ¬ v 73 ∨ v 421 := h.g19.c2961
theorem i2963 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421 := h.g19.c2963
theorem i2964 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 229 ∨ ¬ v 38 ∨ v 421 := h.g19.c2964
theorem i2965 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 229 ∨ ¬ v 73 ∨ v 421 := h.g19.c2965
theorem i2969 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 201 ∨ ¬ v 73 ∨ v 421 := h.g20.c2969
theorem i2970 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 201 ∨ ¬ v 74 ∨ v 421 := h.g20.c2970
theorem i2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 201 ∨ ¬ v 77 ∨ v 421 := h.g20.c2971
theorem i2972 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 229 ∨ ¬ v 38 ∨ v 421 := h.g20.c2972
theorem i2974 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421 := h.g20.c2974
theorem i2975 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 229 ∨ ¬ v 76 ∨ v 421 := h.g20.c2975
theorem i2978 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 229 ∨ ¬ v 74 ∨ v 421 := h.g20.c2978
theorem i2980 (v : Nat → Prop) (h : Inputs v) : v 422 := h.g20.c2980
theorem i3047 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 423 := h.g20.c3047
theorem i3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 423 := h.g20.c3048
theorem i3049 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 423 := h.g20.c3049
theorem i3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 423 := h.g20.c3051
theorem i3052 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 423 := h.g20.c3052
theorem i3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 119 ∨ ¬ v 84 ∨ v 423 := h.g20.c3053
theorem i3056 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 119 ∨ ¬ v 87 ∨ v 423 := h.g20.c3056
theorem i3057 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 147 ∨ ¬ v 83 ∨ v 423 := h.g20.c3057
theorem i3058 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 147 ∨ ¬ v 85 ∨ v 423 := h.g20.c3058
theorem i3062 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 175 ∨ ¬ v 84 ∨ v 423 := h.g20.c3062
theorem i3064 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 175 ∨ ¬ v 87 ∨ v 423 := h.g20.c3064
theorem i3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 71 ∨ ¬ v 231 ∨ ¬ v 84 ∨ v 423 := h.g20.c3070
theorem i3073 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 147 ∨ ¬ v 54 ∨ v 423 := h.g20.c3073
theorem i3074 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 147 ∨ ¬ v 85 ∨ v 423 := h.g20.c3074
theorem i3075 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 147 ∨ ¬ v 86 ∨ v 423 := h.g20.c3075
theorem i3083 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 203 ∨ ¬ v 85 ∨ v 423 := h.g20.c3083
theorem i3084 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 203 ∨ ¬ v 87 ∨ v 423 := h.g20.c3084
theorem i3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 231 ∨ ¬ v 54 ∨ v 423 := h.g20.c3085
theorem i3088 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 231 ∨ ¬ v 86 ∨ v 423 := h.g20.c3088
theorem i3089 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 54 ∨ v 423 := h.g20.c3089
theorem i3090 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 83 ∨ v 423 := h.g20.c3090
theorem i3091 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 86 ∨ v 423 := h.g20.c3091
theorem i3092 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 175 ∨ ¬ v 87 ∨ v 423 := h.g20.c3092
theorem i3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 203 ∨ ¬ v 83 ∨ v 423 := h.g20.c3094
theorem i3096 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 203 ∨ ¬ v 87 ∨ v 423 := h.g20.c3096
theorem i3097 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 231 ∨ ¬ v 54 ∨ v 423 := h.g20.c3097
theorem i3101 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 203 ∨ ¬ v 54 ∨ v 423 := h.g20.c3101
theorem i3106 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 231 ∨ ¬ v 83 ∨ v 423 := h.g20.c3106
theorem i3108 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 231 ∨ ¬ v 86 ∨ v 423 := h.g20.c3108
theorem i3110 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 231 ∨ ¬ v 83 ∨ v 423 := h.g20.c3110
theorem i3112 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 231 ∨ ¬ v 85 ∨ v 423 := h.g20.c3112
theorem i3113 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 424 := h.g20.c3113
theorem i3115 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 424 := h.g20.c3115
theorem i3117 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 424 := h.g20.c3117
theorem i3118 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 424 := h.g20.c3118
theorem i3120 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 120 ∨ ¬ v 90 ∨ v 424 := h.g20.c3120
theorem i3121 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 120 ∨ ¬ v 91 ∨ v 424 := h.g20.c3121
theorem i3125 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 148 ∨ ¬ v 91 ∨ v 424 := h.g20.c3125
theorem i3127 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 176 ∨ ¬ v 88 ∨ v 424 := h.g20.c3127
theorem i3129 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 176 ∨ ¬ v 91 ∨ v 424 := h.g20.c3129
theorem i3134 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424 := h.g20.c3134
theorem i3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 232 ∨ ¬ v 88 ∨ v 424 := h.g20.c3135
theorem i3136 (v : Nat → Prop) (h : Inputs v) : ¬ v 72 ∨ ¬ v 232 ∨ ¬ v 89 ∨ v 424 := h.g20.c3136
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 176 ∨ ¬ v 89 ∨ v 424 := h.g20.c3144
theorem i3145 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 176 ∨ ¬ v 91 ∨ v 424 := h.g20.c3145
theorem i3148 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 204 ∨ ¬ v 89 ∨ v 424 := h.g20.c3148
theorem i3149 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 204 ∨ ¬ v 90 ∨ v 424 := h.g20.c3149
theorem i3150 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424 := h.g20.c3150
theorem i3153 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 232 ∨ ¬ v 90 ∨ v 424 := h.g20.c3153
theorem i3154 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 232 ∨ ¬ v 91 ∨ v 424 := h.g20.c3154
theorem i3156 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 176 ∨ ¬ v 88 ∨ v 424 := h.g20.c3156
theorem i3157 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 176 ∨ ¬ v 91 ∨ v 424 := h.g20.c3157
theorem i3162 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424 := h.g20.c3162
theorem i3167 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 204 ∨ ¬ v 62 ∨ v 424 := h.g20.c3167
theorem i3168 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 204 ∨ ¬ v 88 ∨ v 424 := h.g20.c3168
theorem i3170 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 204 ∨ ¬ v 92 ∨ v 424 := h.g20.c3170
theorem i3173 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 232 ∨ ¬ v 89 ∨ v 424 := h.g20.c3173
theorem i3176 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 232 ∨ ¬ v 88 ∨ v 424 := h.g20.c3176
theorem i3177 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 232 ∨ ¬ v 89 ∨ v 424 := h.g20.c3177
theorem i3179 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 7 := h.g20.c3179
theorem i3180 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 9 := h.g20.c3180
theorem i3181 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 11 := h.g20.c3181
theorem i3182 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 9 := h.g20.c3182
theorem i3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 11 := h.g20.c3183
theorem i3184 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 9 ∨ v 11 := h.g20.c3184
theorem i3185 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 9 := h.g20.c3185
theorem i3186 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 11 := h.g20.c3186
theorem i3187 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 9 ∨ v 11 := h.g20.c3187
theorem i3188 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 45 ∨ v 54 ∨ v 62 ∨ v 1 ∨ v 7 ∨ v 9 ∨ v 11 := h.g20.c3188
theorem i3209 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 7 := h.g20.c3209
theorem i3210 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 9 := h.g20.c3210
theorem i3211 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 11 := h.g20.c3211
theorem i3212 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 9 := h.g21.c3212
theorem i3213 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 11 := h.g21.c3213
theorem i3214 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 2 ∨ v 9 ∨ v 11 := h.g21.c3214
theorem i3215 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 9 := h.g21.c3215
theorem i3216 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 11 := h.g21.c3216
theorem i3217 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 5 ∨ v 9 ∨ v 11 := h.g21.c3217
theorem i3218 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 1 ∨ v 7 ∨ v 9 ∨ v 11 := h.g21.c3218
theorem i3220 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 62 ∨ v 2 ∨ v 5 ∨ v 7 ∨ v 11 := h.g21.c3220
theorem i3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 7 := h.g21.c3224
theorem i3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 9 := h.g21.c3225
theorem i3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 5 ∨ v 11 := h.g21.c3226
theorem i3227 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 9 := h.g21.c3227
theorem i3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 7 ∨ v 11 := h.g21.c3228
theorem i3229 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 2 ∨ v 9 ∨ v 11 := h.g21.c3229
theorem i3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 9 := h.g21.c3230
theorem i3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 5 ∨ v 7 ∨ v 11 := h.g21.c3231
theorem i3232 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 5 ∨ v 9 ∨ v 11 := h.g21.c3232
theorem i3233 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 38 ∨ v 45 ∨ v 54 ∨ v 1 ∨ v 7 ∨ v 9 ∨ v 11 := h.g21.c3233
theorem i3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 8 := h.g21.c3239
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 10 := h.g21.c3240
theorem i3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 12 := h.g21.c3241
theorem i3242 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 10 := h.g21.c3242
theorem i3243 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 12 := h.g21.c3243
theorem i3244 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 10 ∨ v 12 := h.g21.c3244
theorem i3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 10 := h.g21.c3249
theorem i3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 12 := h.g21.c3250
theorem i3251 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 10 ∨ v 12 := h.g21.c3251
theorem i3252 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 78 ∨ v 83 ∨ v 88 ∨ v 4 ∨ v 8 ∨ v 10 ∨ v 12 := h.g21.c3252
theorem i3269 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 8 := h.g21.c3269
theorem i3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 10 := h.g21.c3270
theorem i3271 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 12 := h.g21.c3271
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 10 := h.g21.c3272
theorem i3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 12 := h.g21.c3273
theorem i3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 3 ∨ v 4 ∨ v 10 ∨ v 12 := h.g21.c3274
theorem i3279 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 10 := h.g21.c3279
theorem i3280 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 12 := h.g21.c3280
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 6 ∨ v 10 ∨ v 12 := h.g21.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 88 ∨ v 4 ∨ v 8 ∨ v 10 ∨ v 12 := h.g21.c3282
theorem i3284 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 8 := h.g21.c3284
theorem i3285 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 10 := h.g21.c3285
theorem i3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 6 ∨ v 12 := h.g21.c3286
theorem i3287 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 10 := h.g21.c3287
theorem i3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 8 ∨ v 12 := h.g21.c3288
theorem i3289 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 3 ∨ v 4 ∨ v 10 ∨ v 12 := h.g21.c3289
theorem i3294 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 10 := h.g21.c3294
theorem i3295 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 6 ∨ v 8 ∨ v 12 := h.g21.c3295
theorem i3296 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 6 ∨ v 10 ∨ v 12 := h.g21.c3296
theorem i3297 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 73 ∨ v 78 ∨ v 83 ∨ v 4 ∨ v 8 ∨ v 10 ∨ v 12 := h.g21.c3297
theorem i3299 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 16 := h.g21.c3299
theorem i3300 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 17 := h.g21.c3300
theorem i3301 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 18 := h.g21.c3301
theorem i3302 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 16 ∨ v 17 := h.g21.c3302
theorem i3303 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 16 ∨ v 18 := h.g21.c3303
theorem i3305 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 17 := h.g21.c3305
theorem i3306 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 18 := h.g21.c3306
theorem i3307 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 17 ∨ v 18 := h.g21.c3307
theorem i3309 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 17 := h.g21.c3309
theorem i3310 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 18 := h.g21.c3310
theorem i3311 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 17 ∨ v 18 := h.g21.c3311
theorem i3313 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 79 ∨ v 84 ∨ v 89 ∨ v 15 ∨ v 16 ∨ v 17 ∨ v 18 := h.g21.c3313
theorem i3329 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 16 := h.g21.c3329
theorem i3330 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 17 := h.g21.c3330
theorem i3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 18 := h.g21.c3331
theorem i3335 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 17 := h.g21.c3335
theorem i3336 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 18 := h.g21.c3336
theorem i3337 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 13 ∨ v 15 ∨ v 17 ∨ v 18 := h.g21.c3337
theorem i3339 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 17 := h.g21.c3339
theorem i3340 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 18 := h.g21.c3340
theorem i3341 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 14 ∨ v 15 ∨ v 17 ∨ v 18 := h.g21.c3341
theorem i3343 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 89 ∨ v 15 ∨ v 16 ∨ v 17 ∨ v 18 := h.g21.c3343
theorem i3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 16 := h.g21.c3344
theorem i3345 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 17 := h.g21.c3345
theorem i3346 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 14 ∨ v 15 ∨ v 18 := h.g21.c3346
theorem i3350 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 17 := h.g21.c3350
theorem i3351 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 15 ∨ v 16 ∨ v 18 := h.g21.c3351
theorem i3352 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 13 ∨ v 15 ∨ v 17 ∨ v 18 := h.g21.c3352
theorem i3354 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 17 := h.g21.c3354
theorem i3355 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 14 ∨ v 15 ∨ v 16 ∨ v 18 := h.g21.c3355
theorem i3356 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 14 ∨ v 15 ∨ v 17 ∨ v 18 := h.g21.c3356
theorem i3358 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 74 ∨ v 79 ∨ v 84 ∨ v 15 ∨ v 16 ∨ v 17 ∨ v 18 := h.g21.c3358
theorem i3359 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 21 ∨ v 22 := h.g22.c3359
theorem i3362 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 23 := h.g22.c3362
theorem i3363 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 24 := h.g22.c3363
theorem i3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 23 := h.g22.c3365
theorem i3366 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 24 := h.g22.c3366
theorem i3368 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 19 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3368
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 23 := h.g22.c3369
theorem i3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 24 := h.g22.c3370
theorem i3372 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 20 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3372
theorem i3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 80 ∨ v 85 ∨ v 90 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3373
theorem i3389 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 21 ∨ v 22 := h.g22.c3389
theorem i3392 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 23 := h.g22.c3392
theorem i3393 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 24 := h.g22.c3393
theorem i3395 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 23 := h.g22.c3395
theorem i3396 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 24 := h.g22.c3396
theorem i3398 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 19 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3398
theorem i3399 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 23 := h.g22.c3399
theorem i3400 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 24 := h.g22.c3400
theorem i3402 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 20 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3402
theorem i3403 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 90 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3403
theorem i3404 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 20 ∨ v 21 ∨ v 22 := h.g22.c3404
theorem i3407 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 23 := h.g22.c3407
theorem i3408 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 20 ∨ v 22 ∨ v 24 := h.g22.c3408
theorem i3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 19 ∨ v 21 ∨ v 22 ∨ v 23 := h.g22.c3410
theorem i3414 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 23 := h.g22.c3414
theorem i3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 20 ∨ v 21 ∨ v 22 ∨ v 24 := h.g22.c3415
theorem i3417 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 20 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3417
theorem i3418 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 75 ∨ v 80 ∨ v 85 ∨ v 21 ∨ v 22 ∨ v 23 ∨ v 24 := h.g22.c3418
theorem i3420 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 29 := h.g22.c3420
theorem i3422 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 28 ∨ v 29 := h.g22.c3422
theorem i3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 30 := h.g22.c3424
theorem i3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 29 := h.g22.c3425
theorem i3426 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 30 := h.g22.c3426
theorem i3427 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 29 ∨ v 30 := h.g22.c3427
theorem i3428 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 25 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3428
theorem i3429 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 28 ∨ v 29 := h.g22.c3429
theorem i3431 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 29 ∨ v 30 := h.g22.c3431
theorem i3432 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 26 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3432
theorem i3433 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 81 ∨ v 86 ∨ v 91 ∨ v 27 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3433
theorem i3450 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 29 := h.g22.c3450
theorem i3452 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 28 ∨ v 29 := h.g22.c3452
theorem i3454 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 30 := h.g22.c3454
theorem i3455 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 29 := h.g22.c3455
theorem i3457 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 27 ∨ v 29 ∨ v 30 := h.g22.c3457
theorem i3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 25 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3458
theorem i3459 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 28 ∨ v 29 := h.g22.c3459
theorem i3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 26 ∨ v 27 ∨ v 29 ∨ v 30 := h.g22.c3461
theorem i3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 26 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3462
theorem i3463 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 91 ∨ v 27 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3463
theorem i3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 29 := h.g22.c3465
theorem i3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 26 ∨ v 28 ∨ v 29 := h.g22.c3467
theorem i3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 26 ∨ v 29 ∨ v 30 := h.g22.c3469
theorem i3470 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 27 ∨ v 28 ∨ v 29 := h.g22.c3470
theorem i3472 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 27 ∨ v 29 ∨ v 30 := h.g22.c3472
theorem i3473 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 25 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3473
theorem i3474 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 26 ∨ v 27 ∨ v 28 ∨ v 29 := h.g22.c3474
theorem i3476 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 26 ∨ v 27 ∨ v 29 ∨ v 30 := h.g22.c3476
theorem i3477 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 26 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3477
theorem i3478 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 76 ∨ v 81 ∨ v 86 ∨ v 27 ∨ v 28 ∨ v 29 ∨ v 30 := h.g22.c3478
theorem i3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 33 ∨ v 36 := h.g22.c3481
theorem i3483 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 34 ∨ v 36 := h.g22.c3483
theorem i3484 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 35 ∨ v 36 := h.g22.c3484
theorem i3486 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 36 := h.g22.c3486
theorem i3487 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 33 ∨ v 35 ∨ v 36 := h.g22.c3487
theorem i3488 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 31 ∨ v 34 ∨ v 35 ∨ v 36 := h.g22.c3488
theorem i3490 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 36 := h.g22.c3490
theorem i3491 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 35 ∨ v 36 := h.g22.c3491
theorem i3492 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 32 ∨ v 34 ∨ v 35 ∨ v 36 := h.g22.c3492
theorem i3493 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 82 ∨ v 87 ∨ v 92 ∨ v 33 ∨ v 34 ∨ v 35 ∨ v 36 := h.g22.c3493
theorem i3511 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 33 ∨ v 36 := h.g22.c3511
theorem i3513 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 34 ∨ v 36 := h.g22.c3513
theorem i3514 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 32 ∨ v 35 ∨ v 36 := h.g22.c3514
theorem i3516 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 36 := h.g22.c3516
theorem i3518 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 31 ∨ v 34 ∨ v 35 ∨ v 36 := h.g22.c3518
theorem i3520 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 36 := h.g22.c3520
theorem i3521 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 32 ∨ v 33 ∨ v 35 ∨ v 36 := h.g22.c3521
theorem i3522 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 32 ∨ v 34 ∨ v 35 ∨ v 36 := h.g22.c3522
theorem i3523 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 92 ∨ v 33 ∨ v 34 ∨ v 35 ∨ v 36 := h.g22.c3523
theorem i3526 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 32 ∨ v 33 ∨ v 36 := h.g22.c3526
theorem i3528 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 32 ∨ v 34 ∨ v 36 := h.g22.c3528
theorem i3529 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 32 ∨ v 35 ∨ v 36 := h.g23.c3529
theorem i3531 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 36 := h.g23.c3531
theorem i3532 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 33 ∨ v 35 ∨ v 36 := h.g23.c3532
theorem i3533 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 31 ∨ v 34 ∨ v 35 ∨ v 36 := h.g23.c3533
theorem i3535 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 36 := h.g23.c3535
theorem i3537 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 32 ∨ v 34 ∨ v 35 ∨ v 36 := h.g23.c3537
theorem i3538 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ ¬ v 426 ∨ ¬ v 427 ∨ ¬ v 428 ∨ v 77 ∨ v 82 ∨ v 87 ∨ v 33 ∨ v 34 ∨ v 35 ∨ v 36 := h.g23.c3538
theorem i3539 (v : Nat → Prop) (h : Inputs v) : v 425 := h.g23.c3539
theorem i3613 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 286 ∨ ¬ v 50 ∨ v 426 := h.g23.c3613
theorem i3614 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 286 ∨ ¬ v 51 ∨ v 426 := h.g23.c3614
theorem i3615 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 286 ∨ ¬ v 52 ∨ v 426 := h.g23.c3615
theorem i3616 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 48 ∨ v 426 := h.g23.c3616
theorem i3617 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 50 ∨ v 426 := h.g23.c3617
theorem i3618 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 51 ∨ v 426 := h.g23.c3618
theorem i3619 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 314 ∨ ¬ v 52 ∨ v 426 := h.g23.c3619
theorem i3620 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 342 ∨ ¬ v 48 ∨ v 426 := h.g23.c3620
theorem i3622 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 342 ∨ ¬ v 51 ∨ v 426 := h.g23.c3622
theorem i3623 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 342 ∨ ¬ v 52 ∨ v 426 := h.g23.c3623
theorem i3624 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 370 ∨ ¬ v 48 ∨ v 426 := h.g23.c3624
theorem i3626 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 370 ∨ ¬ v 50 ∨ v 426 := h.g23.c3626
theorem i3628 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426 := h.g23.c3628
theorem i3629 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 49 ∨ v 426 := h.g23.c3629
theorem i3630 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426 := h.g23.c3630
theorem i3631 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426 := h.g23.c3631
theorem i3632 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 47 ∨ v 426 := h.g23.c3632
theorem i3633 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 50 ∨ v 426 := h.g23.c3633
theorem i3634 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 51 ∨ v 426 := h.g23.c3634
theorem i3635 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 314 ∨ ¬ v 52 ∨ v 426 := h.g23.c3635
theorem i3636 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 342 ∨ ¬ v 47 ∨ v 426 := h.g23.c3636
theorem i3638 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 342 ∨ ¬ v 51 ∨ v 426 := h.g23.c3638
theorem i3641 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 370 ∨ ¬ v 49 ∨ v 426 := h.g23.c3641
theorem i3642 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 370 ∨ ¬ v 50 ∨ v 426 := h.g23.c3642
theorem i3643 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 370 ∨ ¬ v 52 ∨ v 426 := h.g23.c3643
theorem i3644 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 47 ∨ v 426 := h.g23.c3644
theorem i3645 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 49 ∨ v 426 := h.g23.c3645
theorem i3646 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426 := h.g23.c3646
theorem i3647 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426 := h.g23.c3647
theorem i3648 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 342 ∨ ¬ v 47 ∨ v 426 := h.g23.c3648
theorem i3649 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 342 ∨ ¬ v 48 ∨ v 426 := h.g23.c3649
theorem i3651 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 342 ∨ ¬ v 52 ∨ v 426 := h.g23.c3651
theorem i3652 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 370 ∨ ¬ v 47 ∨ v 426 := h.g23.c3652
theorem i3653 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 370 ∨ ¬ v 48 ∨ v 426 := h.g23.c3653
theorem i3654 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 370 ∨ ¬ v 50 ∨ v 426 := h.g23.c3654
theorem i3656 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 47 ∨ v 426 := h.g23.c3656
theorem i3657 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426 := h.g23.c3657
theorem i3658 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426 := h.g23.c3658
theorem i3659 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426 := h.g23.c3659
theorem i3660 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 47 ∨ v 426 := h.g23.c3660
theorem i3661 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 48 ∨ v 426 := h.g23.c3661
theorem i3662 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 49 ∨ v 426 := h.g23.c3662
theorem i3663 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 370 ∨ ¬ v 52 ∨ v 426 := h.g23.c3663
theorem i3664 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 398 ∨ ¬ v 47 ∨ v 426 := h.g23.c3664
theorem i3665 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426 := h.g23.c3665
theorem i3667 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 398 ∨ ¬ v 51 ∨ v 426 := h.g23.c3667
theorem i3669 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 398 ∨ ¬ v 48 ∨ v 426 := h.g23.c3669
theorem i3671 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 398 ∨ ¬ v 50 ∨ v 426 := h.g23.c3671
theorem i3672 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 427 := h.g23.c3672
theorem i3673 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 427 := h.g23.c3673
theorem i3674 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 427 := h.g23.c3674
theorem i3675 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 427 := h.g23.c3675
theorem i3676 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 427 := h.g23.c3676
theorem i3677 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 427 := h.g23.c3677
theorem i3678 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 287 ∨ ¬ v 57 ∨ v 427 := h.g23.c3678
theorem i3680 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 287 ∨ ¬ v 59 ∨ v 427 := h.g23.c3680
theorem i3681 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 287 ∨ ¬ v 60 ∨ v 427 := h.g23.c3681
theorem i3685 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 315 ∨ ¬ v 60 ∨ v 427 := h.g23.c3685
theorem i3686 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 56 ∨ v 427 := h.g23.c3686
theorem i3687 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 57 ∨ v 427 := h.g23.c3687
theorem i3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 59 ∨ v 427 := h.g23.c3688
theorem i3689 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 343 ∨ ¬ v 60 ∨ v 427 := h.g23.c3689
theorem i3692 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 371 ∨ ¬ v 58 ∨ v 427 := h.g23.c3692
theorem i3693 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427 := h.g23.c3693
theorem i3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427 := h.g23.c3694
theorem i3695 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 57 ∨ v 427 := h.g23.c3695
theorem i3696 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 58 ∨ v 427 := h.g23.c3696
theorem i3697 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 399 ∨ ¬ v 59 ∨ v 427 := h.g23.c3697
theorem i3698 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 315 ∨ ¬ v 55 ∨ v 427 := h.g23.c3698
theorem i3700 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 315 ∨ ¬ v 59 ∨ v 427 := h.g23.c3700
theorem i3701 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 315 ∨ ¬ v 60 ∨ v 427 := h.g23.c3701
theorem i3702 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 55 ∨ v 427 := h.g23.c3702
theorem i3703 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 57 ∨ v 427 := h.g24.c3703
theorem i3704 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 59 ∨ v 427 := h.g24.c3704
theorem i3705 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 343 ∨ ¬ v 60 ∨ v 427 := h.g24.c3705
theorem i3706 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 55 ∨ v 427 := h.g24.c3706
theorem i3707 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 57 ∨ v 427 := h.g24.c3707
theorem i3708 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 58 ∨ v 427 := h.g24.c3708
theorem i3709 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427 := h.g24.c3709
theorem i3711 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 399 ∨ ¬ v 57 ∨ v 427 := h.g24.c3711
theorem i3712 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 399 ∨ ¬ v 58 ∨ v 427 := h.g24.c3712
theorem i3713 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 399 ∨ ¬ v 59 ∨ v 427 := h.g24.c3713
theorem i3714 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 55 ∨ v 427 := h.g24.c3714
theorem i3715 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 56 ∨ v 427 := h.g24.c3715
theorem i3716 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 59 ∨ v 427 := h.g24.c3716
theorem i3717 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 343 ∨ ¬ v 60 ∨ v 427 := h.g24.c3717
theorem i3718 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 55 ∨ v 427 := h.g24.c3718
theorem i3719 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 56 ∨ v 427 := h.g24.c3719
theorem i3720 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 58 ∨ v 427 := h.g24.c3720
theorem i3721 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427 := h.g24.c3721
theorem i3722 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 399 ∨ ¬ v 55 ∨ v 427 := h.g24.c3722
theorem i3723 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427 := h.g24.c3723
theorem i3725 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 399 ∨ ¬ v 59 ∨ v 427 := h.g24.c3725
theorem i3726 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 55 ∨ v 427 := h.g24.c3726
theorem i3727 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 56 ∨ v 427 := h.g24.c3727
theorem i3728 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 57 ∨ v 427 := h.g24.c3728
theorem i3729 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 371 ∨ ¬ v 60 ∨ v 427 := h.g24.c3729
theorem i3731 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427 := h.g24.c3731
theorem i3734 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 399 ∨ ¬ v 55 ∨ v 427 := h.g24.c3734
theorem i3735 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 399 ∨ ¬ v 56 ∨ v 427 := h.g24.c3735
theorem i3736 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 399 ∨ ¬ v 57 ∨ v 427 := h.g24.c3736
theorem i3738 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 428 := h.g24.c3738
theorem i3739 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 428 := h.g24.c3739
theorem i3740 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 428 := h.g24.c3740
theorem i3741 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 428 := h.g24.c3741
theorem i3742 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 428 := h.g24.c3742
theorem i3743 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 428 := h.g24.c3743
theorem i3744 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 288 ∨ ¬ v 65 ∨ v 428 := h.g24.c3744
theorem i3746 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 288 ∨ ¬ v 67 ∨ v 428 := h.g24.c3746
theorem i3747 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 288 ∨ ¬ v 68 ∨ v 428 := h.g24.c3747
theorem i3748 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 64 ∨ v 428 := h.g24.c3748
theorem i3749 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 66 ∨ v 428 := h.g24.c3749
theorem i3750 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 67 ∨ v 428 := h.g24.c3750
theorem i3751 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 316 ∨ ¬ v 68 ∨ v 428 := h.g24.c3751
theorem i3752 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 64 ∨ v 428 := h.g24.c3752
theorem i3753 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 65 ∨ v 428 := h.g24.c3753
theorem i3754 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 67 ∨ v 428 := h.g24.c3754
theorem i3755 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 344 ∨ ¬ v 68 ∨ v 428 := h.g24.c3755
theorem i3756 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 64 ∨ v 428 := h.g24.c3756
theorem i3757 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 65 ∨ v 428 := h.g24.c3757
theorem i3758 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 66 ∨ v 428 := h.g24.c3758
theorem i3759 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428 := h.g24.c3759
theorem i3760 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428 := h.g24.c3760
theorem i3761 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428 := h.g24.c3761
theorem i3762 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 66 ∨ v 428 := h.g24.c3762
theorem i3763 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428 := h.g24.c3763
theorem i3764 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 316 ∨ ¬ v 63 ∨ v 428 := h.g24.c3764
theorem i3766 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 316 ∨ ¬ v 67 ∨ v 428 := h.g24.c3766
theorem i3767 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 316 ∨ ¬ v 68 ∨ v 428 := h.g24.c3767
theorem i3770 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 344 ∨ ¬ v 67 ∨ v 428 := h.g24.c3770
theorem i3771 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 344 ∨ ¬ v 68 ∨ v 428 := h.g24.c3771
theorem i3775 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428 := h.g24.c3775
theorem i3776 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 63 ∨ v 428 := h.g24.c3776
theorem i3777 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428 := h.g24.c3777
theorem i3778 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 66 ∨ v 428 := h.g24.c3778
theorem i3779 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428 := h.g24.c3779
theorem i3780 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 63 ∨ v 428 := h.g24.c3780
theorem i3781 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 64 ∨ v 428 := h.g24.c3781
theorem i3782 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 67 ∨ v 428 := h.g24.c3782
theorem i3783 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 344 ∨ ¬ v 68 ∨ v 428 := h.g24.c3783
theorem i3784 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 372 ∨ ¬ v 63 ∨ v 428 := h.g24.c3784
theorem i3786 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 372 ∨ ¬ v 66 ∨ v 428 := h.g24.c3786
theorem i3787 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428 := h.g24.c3787
theorem i3789 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428 := h.g24.c3789
theorem i3791 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428 := h.g24.c3791
theorem i3793 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 372 ∨ ¬ v 64 ∨ v 428 := h.g24.c3793
theorem i3795 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 372 ∨ ¬ v 68 ∨ v 428 := h.g24.c3795
theorem i3797 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428 := h.g24.c3797
theorem i3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428 := h.g24.c3798
theorem i3799 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 400 ∨ ¬ v 67 ∨ v 428 := h.g24.c3799
theorem i3801 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 400 ∨ ¬ v 64 ∨ v 428 := h.g24.c3801
theorem i3802 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 400 ∨ ¬ v 65 ∨ v 428 := h.g24.c3802
theorem i3820 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 25 := h.g25.c3820
theorem i3821 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 31 := h.g25.c3821
theorem i3822 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 25 := h.g25.c3822
theorem i3823 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 31 := h.g25.c3823
theorem i3825 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 13 ∨ v 19 ∨ v 25 := h.g25.c3825
theorem i3826 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 13 ∨ v 19 ∨ v 31 := h.g25.c3826
theorem i3827 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 13 ∨ v 25 ∨ v 31 := h.g25.c3827
theorem i3828 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 55 ∨ v 63 ∨ v 1 ∨ v 19 ∨ v 25 ∨ v 31 := h.g25.c3828
theorem i3849 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 19 := h.g25.c3849
theorem i3850 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 13 ∨ v 25 := h.g25.c3850
theorem i3852 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 25 := h.g25.c3852
theorem i3853 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 19 ∨ v 31 := h.g25.c3853
theorem i3854 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 3 ∨ v 25 ∨ v 31 := h.g25.c3854
theorem i3855 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 13 ∨ v 19 ∨ v 25 := h.g25.c3855
theorem i3858 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 1 ∨ v 19 ∨ v 25 ∨ v 31 := h.g25.c3858
theorem i3862 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 39 ∨ v 47 ∨ v 55 ∨ v 3 ∨ v 19 ∨ v 25 ∨ v 31 := h.g25.c3862
theorem i3879 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 20 := h.g25.c3879
theorem i3880 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 26 := h.g25.c3880
theorem i3881 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 32 := h.g25.c3881
theorem i3883 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 20 ∨ v 32 := h.g25.c3883
theorem i3889 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 4 ∨ v 14 ∨ v 20 ∨ v 26 := h.g25.c3889
theorem i3891 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 56 ∨ v 64 ∨ v 4 ∨ v 14 ∨ v 26 ∨ v 32 := h.g25.c3891
theorem i3896 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 64 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 32 := h.g25.c3896
theorem i3905 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 64 ∨ v 4 ∨ v 14 ∨ v 20 ∨ v 32 := h.g25.c3905
theorem i3910 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 2 ∨ v 4 ∨ v 14 ∨ v 26 := h.g25.c3910
theorem i3912 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 2 ∨ v 4 ∨ v 20 ∨ v 26 := h.g25.c3912
theorem i3914 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 2 ∨ v 4 ∨ v 26 ∨ v 32 := h.g25.c3914
theorem i3919 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 40 ∨ v 48 ∨ v 56 ∨ v 4 ∨ v 14 ∨ v 20 ∨ v 26 := h.g25.c3919
theorem i3939 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 6 ∨ v 15 ∨ v 21 := h.g25.c3939
theorem i3941 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 6 ∨ v 15 ∨ v 33 := h.g25.c3941
theorem i3946 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 33 := h.g25.c3946
theorem i3947 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 27 ∨ v 33 := h.g25.c3947
theorem i3951 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 6 ∨ v 15 ∨ v 27 ∨ v 33 := h.g25.c3951
theorem i3953 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 57 ∨ v 65 ∨ v 15 ∨ v 21 ∨ v 27 ∨ v 33 := h.g25.c3953
theorem i3960 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 27 := h.g25.c3960
theorem i3962 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 65 ∨ v 5 ∨ v 15 ∨ v 27 ∨ v 33 := h.g25.c3962
theorem i3970 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 5 ∨ v 6 ∨ v 15 ∨ v 27 := h.g25.c3970
theorem i3975 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 27 := h.g25.c3975
theorem i3976 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 5 ∨ v 15 ∨ v 21 ∨ v 33 := h.g25.c3976
theorem i3979 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 6 ∨ v 15 ∨ v 21 ∨ v 27 := h.g25.c3979
theorem i3981 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 6 ∨ v 15 ∨ v 27 ∨ v 33 := h.g25.c3981
theorem i3983 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 41 ∨ v 49 ∨ v 57 ∨ v 15 ∨ v 21 ∨ v 27 ∨ v 33 := h.g25.c3983
theorem i4003 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 7 ∨ v 8 ∨ v 22 ∨ v 34 := h.g25.c4003
theorem i4005 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 28 := h.g25.c4005
theorem i4006 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 34 := h.g25.c4006
theorem i4009 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 8 ∨ v 16 ∨ v 22 ∨ v 28 := h.g25.c4009
theorem i4010 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 8 ∨ v 16 ∨ v 22 ∨ v 34 := h.g25.c4010
theorem i4012 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 58 ∨ v 66 ∨ v 8 ∨ v 22 ∨ v 28 ∨ v 34 := h.g25.c4012
theorem i4023 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 66 ∨ v 7 ∨ v 22 ∨ v 28 ∨ v 34 := h.g25.c4023
theorem i4028 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 66 ∨ v 16 ∨ v 22 ∨ v 28 ∨ v 34 := h.g25.c4028
theorem i4029 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 8 ∨ v 16 ∨ v 22 := h.g25.c4029
theorem i4031 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 8 ∨ v 16 ∨ v 34 := h.g25.c4031
theorem i4032 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 8 ∨ v 22 ∨ v 28 := h.g25.c4032
theorem i4035 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 28 := h.g25.c4035
theorem i4036 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 7 ∨ v 16 ∨ v 22 ∨ v 34 := h.g25.c4036
theorem i4039 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 8 ∨ v 16 ∨ v 22 ∨ v 28 := h.g25.c4039
theorem i4042 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 8 ∨ v 22 ∨ v 28 ∨ v 34 := h.g25.c4042
theorem i4043 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 42 ∨ v 50 ∨ v 58 ∨ v 16 ∨ v 22 ∨ v 28 ∨ v 34 := h.g25.c4043
theorem i4059 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 23 := h.g25.c4059
theorem i4060 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 29 := h.g25.c4060
theorem i4061 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 35 := h.g25.c4061
theorem i4062 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 23 ∨ v 29 := h.g25.c4062
theorem i4063 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 23 ∨ v 35 := h.g25.c4063
theorem i4064 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 10 ∨ v 29 ∨ v 35 := h.g25.c4064
theorem i4065 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 17 ∨ v 23 ∨ v 29 := h.g25.c4065
theorem i4066 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 17 ∨ v 23 ∨ v 35 := h.g25.c4066
theorem i4067 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 17 ∨ v 29 ∨ v 35 := h.g25.c4067
theorem i4068 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 9 ∨ v 23 ∨ v 29 ∨ v 35 := h.g25.c4068
theorem i4069 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 17 ∨ v 23 ∨ v 29 := h.g25.c4069
theorem i4070 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 17 ∨ v 23 ∨ v 35 := h.g25.c4070
theorem i4071 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 17 ∨ v 29 ∨ v 35 := h.g25.c4071
theorem i4072 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 10 ∨ v 23 ∨ v 29 ∨ v 35 := h.g25.c4072
theorem i4073 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 59 ∨ v 67 ∨ v 17 ∨ v 23 ∨ v 29 ∨ v 35 := h.g25.c4073
theorem i4089 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 23 := h.g25.c4089
theorem i4090 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 10 ∨ v 17 ∨ v 29 := h.g25.c4090
theorem i4094 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 10 ∨ v 29 ∨ v 35 := h.g25.c4094
theorem i4095 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 17 ∨ v 23 ∨ v 29 := h.g25.c4095
theorem i4098 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 9 ∨ v 23 ∨ v 29 ∨ v 35 := h.g25.c4098
theorem i4099 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 43 ∨ v 51 ∨ v 59 ∨ v 10 ∨ v 17 ∨ v 23 ∨ v 29 := h.g25.c4099
theorem i4121 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 12 ∨ v 18 ∨ v 36 := h.g25.c4121
theorem i4124 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 12 ∨ v 30 ∨ v 36 := h.g26.c4124
theorem i4126 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 18 ∨ v 24 ∨ v 36 := h.g26.c4126
theorem i4127 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 11 ∨ v 18 ∨ v 30 ∨ v 36 := h.g26.c4127
theorem i4131 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 12 ∨ v 18 ∨ v 30 ∨ v 36 := h.g26.c4131
theorem i4132 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 12 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4132
theorem i4133 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 60 ∨ v 68 ∨ v 18 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4133
theorem i4138 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 11 ∨ v 12 ∨ v 24 ∨ v 36 := h.g26.c4138
theorem i4143 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 11 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4143
theorem i4145 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 12 ∨ v 18 ∨ v 24 ∨ v 36 := h.g26.c4145
theorem i4146 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 12 ∨ v 18 ∨ v 30 ∨ v 36 := h.g26.c4146
theorem i4148 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 68 ∨ v 18 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4148
theorem i4151 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 18 ∨ v 36 := h.g26.c4151
theorem i4152 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 24 ∨ v 30 := h.g26.c4152
theorem i4153 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 24 ∨ v 36 := h.g26.c4153
theorem i4154 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 12 ∨ v 30 ∨ v 36 := h.g26.c4154
theorem i4156 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 18 ∨ v 24 ∨ v 36 := h.g26.c4156
theorem i4157 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 18 ∨ v 30 ∨ v 36 := h.g26.c4157
theorem i4158 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 11 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4158
theorem i4160 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 12 ∨ v 18 ∨ v 24 ∨ v 36 := h.g26.c4160
theorem i4161 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 12 ∨ v 18 ∨ v 30 ∨ v 36 := h.g26.c4161
theorem i4162 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 12 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4162
theorem i4163 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 422 ∨ ¬ v 423 ∨ ¬ v 424 ∨ v 44 ∨ v 52 ∨ v 60 ∨ v 18 ∨ v 24 ∨ v 30 ∨ v 36 := h.g26.c4163
end Cached8101.M6Trace
