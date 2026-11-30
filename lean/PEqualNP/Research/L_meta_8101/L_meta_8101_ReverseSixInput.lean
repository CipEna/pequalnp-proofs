import PEqualNP.Defs

namespace Cached8101.SixReverse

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

theorem u10x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u10x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (n9 rest)))))))))))))))))))

theorem u11x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

theorem u11x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => rest))))))))))))))))))))

theorem u11x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (n10 rest)))))))))))))))))))))

theorem u12x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (n11 rest)))))))))))))))))))))))

theorem u13x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => rest))))))))))))))))))))))))

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c4 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10
  c6 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6
  c7 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8
  c8 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10
  c10 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c11 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c13 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10
  c16 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 14
  c17 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 15
  c18 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 16
  c19 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17
  c21 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 14 ∨ ¬ v 15
  c22 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 14 ∨ ¬ v 16
  c23 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 17
  c25 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 16
  c26 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17
  c28 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 17
  c31 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 20
  c32 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 21
  c34 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 19 ∨ ¬ v 23
  c36 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21
  c38 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 23
  c41 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 23
  c46 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 25 ∨ ¬ v 26
  c47 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 25 ∨ ¬ v 27
  c48 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 25 ∨ ¬ v 28
  c51 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 27
  c52 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 26 ∨ ¬ v 28
  c55 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 27 ∨ ¬ v 28
  c61 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 31 ∨ ¬ v 32
  c62 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 31 ∨ ¬ v 33
  c63 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 34
  c64 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 35
  c66 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 32 ∨ ¬ v 33
  c67 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 32 ∨ ¬ v 34
  c68 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 35
  c70 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 33 ∨ ¬ v 34
  c71 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 35
  c73 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 34 ∨ ¬ v 35
  c76 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 38
  c77 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 39
  c78 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 40
  c81 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 39
  c82 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 40
  c83 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 41
  c85 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 39 ∨ ¬ v 40
  c86 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 41
  c88 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 41
  c91 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 44
  c92 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45
  c93 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 46
  c94 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 43 ∨ ¬ v 47
  c96 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45
  c97 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46
  c98 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 47
  c100 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 45 ∨ ¬ v 46
  c101 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 45 ∨ ¬ v 47
  c103 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 47
  c106 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 13 ∨ ¬ v 14
  c107 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 15
  c108 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 13 ∨ ¬ v 16
  c109 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 17
  c111 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 15
  c112 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 16
  c113 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 17
  c115 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 16
  c116 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 17
  c118 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 17
  c121 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20
  c122 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21
  c124 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23
  c126 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21
  c128 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23
  c131 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23
  c136 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26
  c137 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27
  c138 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28

structure Input1 (v : Nat → Prop) : Prop where
  c141 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27
  c142 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28
  c145 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28
  c151 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 31 ∨ ¬ v 32
  c152 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 31 ∨ ¬ v 33
  c153 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 34
  c154 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 35
  c156 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 32 ∨ ¬ v 33
  c157 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 32 ∨ ¬ v 34
  c158 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 35
  c160 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 34
  c161 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 35
  c163 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 35
  c166 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 37 ∨ ¬ v 38
  c167 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 39
  c168 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40
  c169 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 41
  c171 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 39
  c172 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 40
  c173 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 41
  c175 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 40
  c176 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 41
  c178 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 41
  c181 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ ¬ v 44
  c182 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45
  c183 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46
  c184 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 43 ∨ ¬ v 47
  c186 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 44 ∨ ¬ v 45
  c187 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 44 ∨ ¬ v 46
  c188 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 44 ∨ ¬ v 47
  c190 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46
  c191 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 47
  c193 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 47
  c196 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 20
  c197 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 21
  c199 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 23
  c201 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 21
  c203 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 23
  c206 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 23
  c211 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 26
  c212 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 27
  c213 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 28
  c216 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 26 ∨ ¬ v 27
  c217 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 28
  c220 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 28
  c226 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 32
  c227 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 33
  c228 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 34
  c229 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 35
  c231 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 33
  c232 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 34
  c233 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 35
  c235 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 34
  c236 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 35
  c238 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 35
  c241 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 38
  c242 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 37 ∨ ¬ v 39
  c243 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 40
  c244 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 37 ∨ ¬ v 41
  c246 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 39
  c247 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40
  c248 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 41
  c250 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 40
  c251 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 39 ∨ ¬ v 41
  c253 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 40 ∨ ¬ v 41
  c256 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 43 ∨ ¬ v 44
  c257 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 45
  c258 : ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 46
  c259 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 43 ∨ ¬ v 47
  c261 : ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 44 ∨ ¬ v 45
  c262 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 44 ∨ ¬ v 46
  c263 : ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 47
  c265 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 45 ∨ ¬ v 46
  c266 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 45 ∨ ¬ v 47
  c268 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 46 ∨ ¬ v 47
  c271 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 26
  c272 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 27
  c276 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 27
  c286 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 31 ∨ ¬ v 32
  c287 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 33

structure Input2 (v : Nat → Prop) : Prop where
  c289 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 35
  c291 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 33
  c293 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 32 ∨ ¬ v 35
  c296 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 35
  c301 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 38
  c302 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 39
  c304 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 41
  c316 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 44
  c317 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 45
  c319 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 47
  c321 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45
  c323 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 44 ∨ ¬ v 47
  c326 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 45 ∨ ¬ v 47
  c331 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 32
  c332 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 33
  c333 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 34
  c336 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 33
  c337 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 34
  c340 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 34
  c346 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 38
  c347 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 39
  c351 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 39
  c352 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 40
  c355 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 39 ∨ ¬ v 40
  c361 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 44
  c362 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 45
  c366 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 45
  c367 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 44 ∨ ¬ v 46
  c370 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 46
  c376 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 38
  c377 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 39
  c379 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 41
  c381 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 39
  c382 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 40
  c383 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 41
  c385 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 40
  c392 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 43 ∨ ¬ v 45
  c393 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 46
  c394 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 47
  c396 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 44 ∨ ¬ v 45
  c397 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 46
  c398 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 44 ∨ ¬ v 47
  c400 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 46
  c401 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 45 ∨ ¬ v 47
  c403 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 46 ∨ ¬ v 47
  c406 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 44
  c408 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 46
  c409 : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 47
  c412 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 46
  c413 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 47
  c415 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 46
  c416 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 47
  c418 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 47
  c421 : v 49 ∨ v 50
  c422 : v 51 ∨ v 52
  c423 : v 53 ∨ v 54
  c424 : v 55 ∨ v 56
  c425 : v 57 ∨ v 58
  c426 : v 59 ∨ v 60
  c427 : v 61 ∨ v 62
  c428 : v 63 ∨ v 64
  c429 : v 65 ∨ v 66 ∨ v 67
  c430 : v 68 ∨ v 69 ∨ v 70
  c431 : v 71 ∨ v 72 ∨ v 73
  c432 : v 74 ∨ v 75 ∨ v 76
  c433 : ¬ v 74 ∨ v 49
  c434 : ¬ v 74 ∨ ¬ v 51 ∨ v 3
  c435 : ¬ v 74 ∨ ¬ v 53 ∨ v 13
  c436 : ¬ v 74 ∨ ¬ v 55 ∨ v 19
  c437 : ¬ v 74 ∨ ¬ v 57 ∨ v 25
  c438 : ¬ v 74 ∨ ¬ v 59 ∨ v 31
  c439 : ¬ v 74 ∨ ¬ v 61 ∨ v 37
  c440 : ¬ v 74 ∨ ¬ v 63 ∨ v 43
  c441 : ¬ v 75 ∨ v 50
  c442 : ¬ v 75 ∨ ¬ v 52 ∨ v 3
  c443 : ¬ v 75 ∨ ¬ v 54 ∨ v 13
  c444 : ¬ v 75 ∨ ¬ v 56 ∨ v 19
  c445 : ¬ v 75 ∨ ¬ v 58 ∨ v 25
  c446 : ¬ v 75 ∨ ¬ v 60 ∨ v 31
  c447 : ¬ v 75 ∨ ¬ v 62 ∨ v 37

structure Input3 (v : Nat → Prop) : Prop where
  c448 : ¬ v 75 ∨ ¬ v 64 ∨ v 43
  c449 : ¬ v 76 ∨ v 77
  c450 : ¬ v 76 ∨ ¬ v 78 ∨ v 3
  c451 : ¬ v 76 ∨ ¬ v 79 ∨ v 13
  c452 : ¬ v 76 ∨ ¬ v 80 ∨ v 19
  c453 : ¬ v 76 ∨ ¬ v 81 ∨ v 25
  c454 : ¬ v 76 ∨ ¬ v 82 ∨ v 31
  c455 : ¬ v 76 ∨ ¬ v 83 ∨ v 37
  c456 : ¬ v 76 ∨ ¬ v 84 ∨ v 43
  c457 : v 85 ∨ v 86 ∨ v 87
  c458 : ¬ v 85 ∨ v 51
  c459 : ¬ v 85 ∨ ¬ v 49 ∨ v 2
  c460 : ¬ v 85 ∨ ¬ v 53 ∨ v 14
  c461 : ¬ v 85 ∨ ¬ v 55 ∨ v 20
  c462 : ¬ v 85 ∨ ¬ v 57 ∨ v 26
  c463 : ¬ v 85 ∨ ¬ v 59 ∨ v 32
  c464 : ¬ v 85 ∨ ¬ v 61 ∨ v 38
  c465 : ¬ v 85 ∨ ¬ v 63 ∨ v 44
  c466 : ¬ v 86 ∨ v 52
  c467 : ¬ v 86 ∨ ¬ v 50 ∨ v 2
  c468 : ¬ v 86 ∨ ¬ v 54 ∨ v 14
  c469 : ¬ v 86 ∨ ¬ v 56 ∨ v 20
  c470 : ¬ v 86 ∨ ¬ v 58 ∨ v 26
  c471 : ¬ v 86 ∨ ¬ v 60 ∨ v 32
  c472 : ¬ v 86 ∨ ¬ v 62 ∨ v 38
  c473 : ¬ v 86 ∨ ¬ v 64 ∨ v 44
  c474 : ¬ v 87 ∨ v 78
  c475 : ¬ v 87 ∨ ¬ v 77 ∨ v 2
  c476 : ¬ v 87 ∨ ¬ v 79 ∨ v 14
  c477 : ¬ v 87 ∨ ¬ v 80 ∨ v 20
  c478 : ¬ v 87 ∨ ¬ v 81 ∨ v 26
  c479 : ¬ v 87 ∨ ¬ v 82 ∨ v 32
  c480 : ¬ v 87 ∨ ¬ v 83 ∨ v 38
  c481 : ¬ v 87 ∨ ¬ v 84 ∨ v 44
  c482 : v 88 ∨ v 89 ∨ v 90
  c483 : ¬ v 88 ∨ v 53
  c484 : ¬ v 88 ∨ ¬ v 49 ∨ v 5
  c485 : ¬ v 88 ∨ ¬ v 51 ∨ v 6
  c486 : ¬ v 88 ∨ ¬ v 55 ∨ v 21
  c487 : ¬ v 88 ∨ ¬ v 57 ∨ v 27
  c488 : ¬ v 88 ∨ ¬ v 59 ∨ v 33
  c489 : ¬ v 88 ∨ ¬ v 61 ∨ v 39
  c490 : ¬ v 88 ∨ ¬ v 63 ∨ v 45
  c491 : ¬ v 89 ∨ v 54
  c492 : ¬ v 89 ∨ ¬ v 50 ∨ v 5
  c493 : ¬ v 89 ∨ ¬ v 52 ∨ v 6
  c494 : ¬ v 89 ∨ ¬ v 56 ∨ v 21
  c495 : ¬ v 89 ∨ ¬ v 58 ∨ v 27
  c496 : ¬ v 89 ∨ ¬ v 60 ∨ v 33
  c497 : ¬ v 89 ∨ ¬ v 62 ∨ v 39
  c498 : ¬ v 89 ∨ ¬ v 64 ∨ v 45
  c499 : ¬ v 90 ∨ v 79
  c500 : ¬ v 90 ∨ ¬ v 77 ∨ v 5
  c501 : ¬ v 90 ∨ ¬ v 78 ∨ v 6
  c502 : ¬ v 90 ∨ ¬ v 80 ∨ v 21
  c503 : ¬ v 90 ∨ ¬ v 81 ∨ v 27
  c504 : ¬ v 90 ∨ ¬ v 82 ∨ v 33
  c505 : ¬ v 90 ∨ ¬ v 83 ∨ v 39
  c506 : ¬ v 90 ∨ ¬ v 84 ∨ v 45
  c507 : v 91 ∨ v 92 ∨ v 93
  c508 : ¬ v 91 ∨ v 55
  c509 : ¬ v 91 ∨ ¬ v 49 ∨ v 7
  c510 : ¬ v 91 ∨ ¬ v 51 ∨ v 8
  c511 : ¬ v 91 ∨ ¬ v 53 ∨ v 16
  c512 : ¬ v 91 ∨ ¬ v 57 ∨ v 28
  c513 : ¬ v 91 ∨ ¬ v 59 ∨ v 34
  c514 : ¬ v 91 ∨ ¬ v 61 ∨ v 40
  c515 : ¬ v 91 ∨ ¬ v 63 ∨ v 46
  c516 : ¬ v 92 ∨ v 56
  c517 : ¬ v 92 ∨ ¬ v 50 ∨ v 7
  c518 : ¬ v 92 ∨ ¬ v 52 ∨ v 8
  c519 : ¬ v 92 ∨ ¬ v 54 ∨ v 16
  c520 : ¬ v 92 ∨ ¬ v 58 ∨ v 28
  c521 : ¬ v 92 ∨ ¬ v 60 ∨ v 34
  c522 : ¬ v 92 ∨ ¬ v 62 ∨ v 40
  c523 : ¬ v 92 ∨ ¬ v 64 ∨ v 46
  c524 : ¬ v 93 ∨ v 80
  c525 : ¬ v 93 ∨ ¬ v 77 ∨ v 7
  c526 : ¬ v 93 ∨ ¬ v 78 ∨ v 8
  c527 : ¬ v 93 ∨ ¬ v 79 ∨ v 16

structure Input4 (v : Nat → Prop) : Prop where
  c528 : ¬ v 93 ∨ ¬ v 81 ∨ v 28
  c529 : ¬ v 93 ∨ ¬ v 82 ∨ v 34
  c530 : ¬ v 93 ∨ ¬ v 83 ∨ v 40
  c531 : ¬ v 93 ∨ ¬ v 84 ∨ v 46
  c532 : v 94 ∨ v 95 ∨ v 96
  c533 : ¬ v 94 ∨ v 57
  c534 : ¬ v 94 ∨ ¬ v 49 ∨ v 9
  c535 : ¬ v 94 ∨ ¬ v 51 ∨ v 10
  c536 : ¬ v 94 ∨ ¬ v 53 ∨ v 17
  c537 : ¬ v 94 ∨ ¬ v 55 ∨ v 23
  c538 : ¬ v 94 ∨ ¬ v 59 ∨ v 35
  c539 : ¬ v 94 ∨ ¬ v 61 ∨ v 41
  c540 : ¬ v 94 ∨ ¬ v 63 ∨ v 47
  c541 : ¬ v 95 ∨ v 58
  c542 : ¬ v 95 ∨ ¬ v 50 ∨ v 9
  c543 : ¬ v 95 ∨ ¬ v 52 ∨ v 10
  c544 : ¬ v 95 ∨ ¬ v 54 ∨ v 17
  c545 : ¬ v 95 ∨ ¬ v 56 ∨ v 23
  c546 : ¬ v 95 ∨ ¬ v 60 ∨ v 35
  c547 : ¬ v 95 ∨ ¬ v 62 ∨ v 41
  c548 : ¬ v 95 ∨ ¬ v 64 ∨ v 47
  c549 : ¬ v 96 ∨ v 81
  c550 : ¬ v 96 ∨ ¬ v 77 ∨ v 9
  c551 : ¬ v 96 ∨ ¬ v 78 ∨ v 10
  c552 : ¬ v 96 ∨ ¬ v 79 ∨ v 17
  c553 : ¬ v 96 ∨ ¬ v 80 ∨ v 23
  c554 : ¬ v 96 ∨ ¬ v 82 ∨ v 35
  c555 : ¬ v 96 ∨ ¬ v 83 ∨ v 41
  c556 : ¬ v 96 ∨ ¬ v 84 ∨ v 47
  c557 : ¬ v 65 ∨ v 97 ∨ v 98 ∨ v 99
  c558 : ¬ v 97 ∨ v 59
  c559 : ¬ v 97 ∨ ¬ v 49 ∨ v 1
  c560 : ¬ v 97 ∨ ¬ v 51 ∨ v 3
  c561 : ¬ v 97 ∨ ¬ v 53 ∨ v 13
  c562 : ¬ v 97 ∨ ¬ v 55 ∨ v 19
  c563 : ¬ v 97 ∨ ¬ v 57 ∨ v 25
  c564 : ¬ v 97 ∨ ¬ v 61 ∨ v 37
  c565 : ¬ v 97 ∨ ¬ v 63 ∨ v 43
  c566 : ¬ v 98 ∨ v 60
  c567 : ¬ v 98 ∨ ¬ v 50 ∨ v 1
  c568 : ¬ v 98 ∨ ¬ v 52 ∨ v 3
  c569 : ¬ v 98 ∨ ¬ v 54 ∨ v 13
  c570 : ¬ v 98 ∨ ¬ v 56 ∨ v 19
  c571 : ¬ v 98 ∨ ¬ v 58 ∨ v 25
  c572 : ¬ v 98 ∨ ¬ v 62 ∨ v 37
  c573 : ¬ v 98 ∨ ¬ v 64 ∨ v 43
  c574 : ¬ v 99 ∨ v 82
  c575 : ¬ v 99 ∨ ¬ v 77 ∨ v 1
  c576 : ¬ v 99 ∨ ¬ v 78 ∨ v 3
  c577 : ¬ v 99 ∨ ¬ v 79 ∨ v 13
  c578 : ¬ v 99 ∨ ¬ v 80 ∨ v 19
  c579 : ¬ v 99 ∨ ¬ v 81 ∨ v 25
  c582 : ¬ v 68 ∨ v 100 ∨ v 101 ∨ v 102
  c583 : ¬ v 100 ∨ v 59
  c584 : ¬ v 100 ∨ ¬ v 49 ∨ v 2
  c585 : ¬ v 100 ∨ ¬ v 51 ∨ v 4
  c586 : ¬ v 100 ∨ ¬ v 53 ∨ v 14
  c587 : ¬ v 100 ∨ ¬ v 55 ∨ v 20
  c588 : ¬ v 100 ∨ ¬ v 57 ∨ v 26
  c589 : ¬ v 100 ∨ ¬ v 61 ∨ v 38
  c590 : ¬ v 100 ∨ ¬ v 63 ∨ v 44
  c591 : ¬ v 101 ∨ v 60
  c592 : ¬ v 101 ∨ ¬ v 50 ∨ v 2
  c593 : ¬ v 101 ∨ ¬ v 52 ∨ v 4
  c594 : ¬ v 101 ∨ ¬ v 54 ∨ v 14
  c595 : ¬ v 101 ∨ ¬ v 56 ∨ v 20
  c596 : ¬ v 101 ∨ ¬ v 58 ∨ v 26
  c597 : ¬ v 101 ∨ ¬ v 62 ∨ v 38
  c598 : ¬ v 101 ∨ ¬ v 64 ∨ v 44
  c599 : ¬ v 102 ∨ v 82
  c600 : ¬ v 102 ∨ ¬ v 77 ∨ v 2
  c601 : ¬ v 102 ∨ ¬ v 78 ∨ v 4
  c602 : ¬ v 102 ∨ ¬ v 79 ∨ v 14
  c603 : ¬ v 102 ∨ ¬ v 80 ∨ v 20
  c604 : ¬ v 102 ∨ ¬ v 81 ∨ v 26
  c607 : ¬ v 71 ∨ v 103 ∨ v 104 ∨ v 105
  c608 : ¬ v 103 ∨ v 59
  c609 : ¬ v 103 ∨ ¬ v 49 ∨ v 5
  c610 : ¬ v 103 ∨ ¬ v 51 ∨ v 6
  c611 : ¬ v 103 ∨ ¬ v 53 ∨ v 15

structure Input5 (v : Nat → Prop) : Prop where
  c612 : ¬ v 103 ∨ ¬ v 55 ∨ v 21
  c613 : ¬ v 103 ∨ ¬ v 57 ∨ v 27
  c614 : ¬ v 103 ∨ ¬ v 61 ∨ v 39
  c615 : ¬ v 103 ∨ ¬ v 63 ∨ v 45
  c616 : ¬ v 104 ∨ v 60
  c617 : ¬ v 104 ∨ ¬ v 50 ∨ v 5
  c618 : ¬ v 104 ∨ ¬ v 52 ∨ v 6
  c619 : ¬ v 104 ∨ ¬ v 54 ∨ v 15
  c620 : ¬ v 104 ∨ ¬ v 56 ∨ v 21
  c621 : ¬ v 104 ∨ ¬ v 58 ∨ v 27
  c622 : ¬ v 104 ∨ ¬ v 62 ∨ v 39
  c623 : ¬ v 104 ∨ ¬ v 64 ∨ v 45
  c624 : ¬ v 105 ∨ v 82
  c625 : ¬ v 105 ∨ ¬ v 77 ∨ v 5
  c626 : ¬ v 105 ∨ ¬ v 78 ∨ v 6
  c627 : ¬ v 105 ∨ ¬ v 79 ∨ v 15
  c628 : ¬ v 105 ∨ ¬ v 80 ∨ v 21
  c629 : ¬ v 105 ∨ ¬ v 81 ∨ v 27
  c682 : ¬ v 66 ∨ v 114 ∨ v 115 ∨ v 116
  c683 : ¬ v 114 ∨ v 61
  c684 : ¬ v 114 ∨ ¬ v 49 ∨ v 1
  c685 : ¬ v 114 ∨ ¬ v 51 ∨ v 3
  c686 : ¬ v 114 ∨ ¬ v 53 ∨ v 13
  c687 : ¬ v 114 ∨ ¬ v 55 ∨ v 19
  c688 : ¬ v 114 ∨ ¬ v 57 ∨ v 25
  c689 : ¬ v 114 ∨ ¬ v 59 ∨ v 31
  c690 : ¬ v 114 ∨ ¬ v 63 ∨ v 43
  c691 : ¬ v 115 ∨ v 62
  c692 : ¬ v 115 ∨ ¬ v 50 ∨ v 1
  c693 : ¬ v 115 ∨ ¬ v 52 ∨ v 3
  c694 : ¬ v 115 ∨ ¬ v 54 ∨ v 13
  c695 : ¬ v 115 ∨ ¬ v 56 ∨ v 19
  c696 : ¬ v 115 ∨ ¬ v 58 ∨ v 25
  c697 : ¬ v 115 ∨ ¬ v 60 ∨ v 31
  c698 : ¬ v 115 ∨ ¬ v 64 ∨ v 43
  c699 : ¬ v 116 ∨ v 83
  c700 : ¬ v 116 ∨ ¬ v 77 ∨ v 1
  c701 : ¬ v 116 ∨ ¬ v 78 ∨ v 3
  c702 : ¬ v 116 ∨ ¬ v 79 ∨ v 13
  c703 : ¬ v 116 ∨ ¬ v 80 ∨ v 19
  c704 : ¬ v 116 ∨ ¬ v 81 ∨ v 25
  c707 : ¬ v 69 ∨ v 117 ∨ v 118 ∨ v 119
  c708 : ¬ v 117 ∨ v 61
  c709 : ¬ v 117 ∨ ¬ v 49 ∨ v 2
  c710 : ¬ v 117 ∨ ¬ v 51 ∨ v 4
  c711 : ¬ v 117 ∨ ¬ v 53 ∨ v 14
  c712 : ¬ v 117 ∨ ¬ v 55 ∨ v 20
  c713 : ¬ v 117 ∨ ¬ v 57 ∨ v 26
  c714 : ¬ v 117 ∨ ¬ v 59 ∨ v 32
  c715 : ¬ v 117 ∨ ¬ v 63 ∨ v 44
  c716 : ¬ v 118 ∨ v 62
  c717 : ¬ v 118 ∨ ¬ v 50 ∨ v 2
  c718 : ¬ v 118 ∨ ¬ v 52 ∨ v 4
  c719 : ¬ v 118 ∨ ¬ v 54 ∨ v 14
  c720 : ¬ v 118 ∨ ¬ v 56 ∨ v 20
  c721 : ¬ v 118 ∨ ¬ v 58 ∨ v 26
  c722 : ¬ v 118 ∨ ¬ v 60 ∨ v 32
  c723 : ¬ v 118 ∨ ¬ v 64 ∨ v 44
  c724 : ¬ v 119 ∨ v 83
  c725 : ¬ v 119 ∨ ¬ v 77 ∨ v 2
  c726 : ¬ v 119 ∨ ¬ v 78 ∨ v 4
  c727 : ¬ v 119 ∨ ¬ v 79 ∨ v 14
  c728 : ¬ v 119 ∨ ¬ v 80 ∨ v 20
  c729 : ¬ v 119 ∨ ¬ v 81 ∨ v 26
  c732 : ¬ v 72 ∨ v 120 ∨ v 121 ∨ v 122
  c733 : ¬ v 120 ∨ v 61
  c734 : ¬ v 120 ∨ ¬ v 49 ∨ v 5
  c735 : ¬ v 120 ∨ ¬ v 51 ∨ v 6
  c736 : ¬ v 120 ∨ ¬ v 53 ∨ v 15
  c737 : ¬ v 120 ∨ ¬ v 55 ∨ v 21
  c738 : ¬ v 120 ∨ ¬ v 57 ∨ v 27
  c739 : ¬ v 120 ∨ ¬ v 59 ∨ v 33
  c740 : ¬ v 120 ∨ ¬ v 63 ∨ v 45
  c741 : ¬ v 121 ∨ v 62
  c742 : ¬ v 121 ∨ ¬ v 50 ∨ v 5
  c743 : ¬ v 121 ∨ ¬ v 52 ∨ v 6
  c744 : ¬ v 121 ∨ ¬ v 54 ∨ v 15
  c745 : ¬ v 121 ∨ ¬ v 56 ∨ v 21
  c746 : ¬ v 121 ∨ ¬ v 58 ∨ v 27
  c747 : ¬ v 121 ∨ ¬ v 60 ∨ v 33

structure Input6 (v : Nat → Prop) : Prop where
  c748 : ¬ v 121 ∨ ¬ v 64 ∨ v 45
  c749 : ¬ v 122 ∨ v 83
  c750 : ¬ v 122 ∨ ¬ v 77 ∨ v 5
  c751 : ¬ v 122 ∨ ¬ v 78 ∨ v 6
  c752 : ¬ v 122 ∨ ¬ v 79 ∨ v 15
  c753 : ¬ v 122 ∨ ¬ v 80 ∨ v 21
  c754 : ¬ v 122 ∨ ¬ v 81 ∨ v 27
  c807 : ¬ v 67 ∨ v 131 ∨ v 132 ∨ v 133
  c808 : ¬ v 131 ∨ v 63
  c809 : ¬ v 131 ∨ ¬ v 49 ∨ v 1
  c810 : ¬ v 131 ∨ ¬ v 51 ∨ v 3
  c811 : ¬ v 131 ∨ ¬ v 53 ∨ v 13
  c812 : ¬ v 131 ∨ ¬ v 55 ∨ v 19
  c813 : ¬ v 131 ∨ ¬ v 57 ∨ v 25
  c814 : ¬ v 131 ∨ ¬ v 59 ∨ v 31
  c815 : ¬ v 131 ∨ ¬ v 61 ∨ v 37
  c816 : ¬ v 132 ∨ v 64
  c817 : ¬ v 132 ∨ ¬ v 50 ∨ v 1
  c818 : ¬ v 132 ∨ ¬ v 52 ∨ v 3
  c819 : ¬ v 132 ∨ ¬ v 54 ∨ v 13
  c820 : ¬ v 132 ∨ ¬ v 56 ∨ v 19
  c821 : ¬ v 132 ∨ ¬ v 58 ∨ v 25
  c822 : ¬ v 132 ∨ ¬ v 60 ∨ v 31
  c824 : ¬ v 133 ∨ v 84
  c825 : ¬ v 133 ∨ ¬ v 77 ∨ v 1
  c826 : ¬ v 133 ∨ ¬ v 78 ∨ v 3
  c827 : ¬ v 133 ∨ ¬ v 79 ∨ v 13
  c828 : ¬ v 133 ∨ ¬ v 80 ∨ v 19
  c829 : ¬ v 133 ∨ ¬ v 81 ∨ v 25
  c832 : ¬ v 70 ∨ v 134 ∨ v 135 ∨ v 136
  c833 : ¬ v 134 ∨ v 63
  c834 : ¬ v 134 ∨ ¬ v 49 ∨ v 2
  c835 : ¬ v 134 ∨ ¬ v 51 ∨ v 4
  c836 : ¬ v 134 ∨ ¬ v 53 ∨ v 14
  c837 : ¬ v 134 ∨ ¬ v 55 ∨ v 20
  c838 : ¬ v 134 ∨ ¬ v 57 ∨ v 26
  c839 : ¬ v 134 ∨ ¬ v 59 ∨ v 32
  c840 : ¬ v 134 ∨ ¬ v 61 ∨ v 38
  c841 : ¬ v 135 ∨ v 64
  c842 : ¬ v 135 ∨ ¬ v 50 ∨ v 2
  c843 : ¬ v 135 ∨ ¬ v 52 ∨ v 4
  c844 : ¬ v 135 ∨ ¬ v 54 ∨ v 14
  c845 : ¬ v 135 ∨ ¬ v 56 ∨ v 20
  c846 : ¬ v 135 ∨ ¬ v 58 ∨ v 26
  c847 : ¬ v 135 ∨ ¬ v 60 ∨ v 32
  c848 : ¬ v 135 ∨ ¬ v 62 ∨ v 38
  c849 : ¬ v 136 ∨ v 84
  c850 : ¬ v 136 ∨ ¬ v 77 ∨ v 2
  c851 : ¬ v 136 ∨ ¬ v 78 ∨ v 4
  c852 : ¬ v 136 ∨ ¬ v 79 ∨ v 14
  c853 : ¬ v 136 ∨ ¬ v 80 ∨ v 20
  c854 : ¬ v 136 ∨ ¬ v 81 ∨ v 26
  c857 : ¬ v 73 ∨ v 137 ∨ v 138 ∨ v 139
  c858 : ¬ v 137 ∨ v 63
  c859 : ¬ v 137 ∨ ¬ v 49 ∨ v 5
  c860 : ¬ v 137 ∨ ¬ v 51 ∨ v 6
  c861 : ¬ v 137 ∨ ¬ v 53 ∨ v 15
  c862 : ¬ v 137 ∨ ¬ v 55 ∨ v 21
  c863 : ¬ v 137 ∨ ¬ v 57 ∨ v 27
  c864 : ¬ v 137 ∨ ¬ v 59 ∨ v 33
  c865 : ¬ v 137 ∨ ¬ v 61 ∨ v 39
  c866 : ¬ v 138 ∨ v 64
  c867 : ¬ v 138 ∨ ¬ v 50 ∨ v 5
  c868 : ¬ v 138 ∨ ¬ v 52 ∨ v 6
  c869 : ¬ v 138 ∨ ¬ v 54 ∨ v 15
  c870 : ¬ v 138 ∨ ¬ v 56 ∨ v 21
  c871 : ¬ v 138 ∨ ¬ v 58 ∨ v 27
  c872 : ¬ v 138 ∨ ¬ v 60 ∨ v 33
  c873 : ¬ v 138 ∨ ¬ v 62 ∨ v 39
  c874 : ¬ v 139 ∨ v 84
  c875 : ¬ v 139 ∨ ¬ v 77 ∨ v 5
  c876 : ¬ v 139 ∨ ¬ v 78 ∨ v 6
  c877 : ¬ v 139 ∨ ¬ v 79 ∨ v 15
  c878 : ¬ v 139 ∨ ¬ v 80 ∨ v 21
  c879 : ¬ v 139 ∨ ¬ v 81 ∨ v 27

structure Inputs (v : Nat → Prop) : Prop where
  g0 : Input0 v
  g1 : Input1 v
  g2 : Input2 v
  g3 : Input3 v
  g4 : Input4 v
  g5 : Input5 v
  g6 : Input6 v

end Cached8101.SixReverse
