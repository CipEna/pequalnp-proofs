import PEqualNP.Defs

namespace Cached8101.AsymSevenEight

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

theorem u14x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => rest))))))))))))))))))))))))))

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

theorem u15x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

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

theorem u17x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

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

theorem u18x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n17 : ¬ p17) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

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

theorem u19x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n17 : ¬ p17) (n18 : ¬ p18) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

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

theorem u20x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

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

theorem u21x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p17 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n19 : ¬ p19) (n20 : ¬ p20) : p18 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n20 : ¬ p20) : p19 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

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

theorem u22x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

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

theorem u23x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (n22 rest)))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (n23 rest)))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (n24 rest)))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p18 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p20 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (n25 rest)))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (n26 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p18 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (n27 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p20 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (n28 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (Or.elim rest n29 (fun rest => (n30 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (Or.elim rest n29 (fun rest => (Or.elim rest n30 (fun rest => (n31 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (Or.elim rest n29 (fun rest => (Or.elim rest n30 (fun rest => (Or.elim rest n31 (fun rest => (Or.elim rest n32 (fun rest => (n33 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u35x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (False.elim (n34 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u36x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (False.elim (n35 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u36x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (False.elim (n35 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u36x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (False.elim (n35 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u37x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (False.elim (n36 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u38x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (False.elim (n37 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u39x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (False.elim (n38 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u40x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (False.elim (n39 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u42x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) (n40 : ¬ p40) (n41 : ¬ p41) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (Or.elim rest (fun x => False.elim (n39 x)) (fun rest => (Or.elim rest (fun x => False.elim (n40 x)) (fun rest => (False.elim (n41 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u46x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43 ∨ p44 ∨ p45) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) (n40 : ¬ p40) (n41 : ¬ p41) (n42 : ¬ p42) (n43 : ¬ p43) (n44 : ¬ p44) (n45 : ¬ p45) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (Or.elim rest (fun x => False.elim (n39 x)) (fun rest => (Or.elim rest (fun x => False.elim (n40 x)) (fun rest => (Or.elim rest (fun x => False.elim (n41 x)) (fun rest => (Or.elim rest (fun x => False.elim (n42 x)) (fun rest => (Or.elim rest (fun x => False.elim (n43 x)) (fun rest => (Or.elim rest (fun x => False.elim (n44 x)) (fun rest => (False.elim (n45 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u47x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 p44 p45 p46 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43 ∨ p44 ∨ p45 ∨ p46) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) (n40 : ¬ p40) (n41 : ¬ p41) (n42 : ¬ p42) (n43 : ¬ p43) (n44 : ¬ p44) (n45 : ¬ p45) (n46 : ¬ p46) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (Or.elim rest (fun x => False.elim (n39 x)) (fun rest => (Or.elim rest (fun x => False.elim (n40 x)) (fun rest => (Or.elim rest (fun x => False.elim (n41 x)) (fun rest => (Or.elim rest (fun x => False.elim (n42 x)) (fun rest => (Or.elim rest (fun x => False.elim (n43 x)) (fun rest => (Or.elim rest (fun x => False.elim (n44 x)) (fun rest => (Or.elim rest (fun x => False.elim (n45 x)) (fun rest => (False.elim (n46 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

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
  c79 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 30
  c80 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 31
  c81 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 32

structure Input1 (v : Nat → Prop) : Prop where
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
  c112 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 39 ∨ ¬ v 40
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
  c162 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 52 ∨ ¬ v 56
  c163 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 53 ∨ ¬ v 54
  c164 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 55
  c167 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 54 ∨ ¬ v 56
  c168 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 56
  c169 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 17 ∨ ¬ v 18
  c170 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 17 ∨ ¬ v 19
  c171 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 20
  c172 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 21
  c173 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 22
  c174 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 23
  c175 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 24
  c176 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 19
  c177 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 20
  c178 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 21
  c179 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 22
  c180 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 23
  c181 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 24
  c182 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 20
  c183 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 21
  c184 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 22
  c185 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 23
  c186 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 24
  c187 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 21
  c188 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 22
  c189 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 23
  c190 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 24
  c191 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 22
  c192 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 21 ∨ ¬ v 23
  c193 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 24
  c194 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 23
  c195 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 24
  c196 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 23 ∨ ¬ v 24
  c197 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 26
  c198 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 25 ∨ ¬ v 27
  c199 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 25 ∨ ¬ v 28
  c200 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 29
  c201 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 25 ∨ ¬ v 30
  c202 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 31
  c203 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 32
  c204 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 26 ∨ ¬ v 27
  c205 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 26 ∨ ¬ v 28
  c206 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 26 ∨ ¬ v 29
  c207 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 30
  c208 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 26 ∨ ¬ v 31
  c209 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 26 ∨ ¬ v 32
  c210 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 27 ∨ ¬ v 28
  c211 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 27 ∨ ¬ v 29
  c212 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 27 ∨ ¬ v 30
  c213 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 31
  c214 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 27 ∨ ¬ v 32
  c215 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 29
  c216 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 30
  c217 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 28 ∨ ¬ v 31
  c218 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 28 ∨ ¬ v 32
  c219 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 30
  c220 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 31
  c221 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 32
  c222 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 31
  c223 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 30 ∨ ¬ v 32
  c224 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 32
  c225 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 33 ∨ ¬ v 34
  c226 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 33 ∨ ¬ v 35
  c227 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 33 ∨ ¬ v 36
  c228 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 37
  c229 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 38
  c230 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 39
  c231 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 40
  c232 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 35
  c233 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 34 ∨ ¬ v 36
  c234 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 34 ∨ ¬ v 37
  c235 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 34 ∨ ¬ v 38
  c236 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 39
  c237 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 34 ∨ ¬ v 40
  c238 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 35 ∨ ¬ v 36
  c239 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 35 ∨ ¬ v 37
  c240 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 38
  c241 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 35 ∨ ¬ v 39
  c242 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 35 ∨ ¬ v 40
  c243 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 37

structure Input3 (v : Nat → Prop) : Prop where
  c244 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 38
  c245 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 36 ∨ ¬ v 39
  c246 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 40
  c247 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 38
  c248 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 39
  c249 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 40
  c250 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 39
  c251 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 40
  c252 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 40
  c253 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 41 ∨ ¬ v 42
  c254 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 41 ∨ ¬ v 43
  c255 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 41 ∨ ¬ v 44
  c256 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 41 ∨ ¬ v 45
  c257 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 46
  c258 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 47
  c259 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 48
  c260 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 42 ∨ ¬ v 43
  c261 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 42 ∨ ¬ v 44
  c262 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 42 ∨ ¬ v 45
  c263 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 42 ∨ ¬ v 46
  c265 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 42 ∨ ¬ v 48
  c266 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 44
  c267 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 43 ∨ ¬ v 45
  c268 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 46
  c269 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 43 ∨ ¬ v 47
  c270 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 48
  c271 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 44 ∨ ¬ v 45
  c272 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 44 ∨ ¬ v 46
  c273 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 44 ∨ ¬ v 47
  c274 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 44 ∨ ¬ v 48
  c275 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 46
  c276 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 45 ∨ ¬ v 47
  c278 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 46 ∨ ¬ v 47
  c279 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 46 ∨ ¬ v 48
  c281 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 49 ∨ ¬ v 50
  c282 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 49 ∨ ¬ v 51
  c283 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 49 ∨ ¬ v 52
  c284 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 49 ∨ ¬ v 53
  c285 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 54
  c286 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 49 ∨ ¬ v 55
  c287 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 49 ∨ ¬ v 56
  c288 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 50 ∨ ¬ v 51
  c289 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 50 ∨ ¬ v 52
  c290 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 50 ∨ ¬ v 53
  c291 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 50 ∨ ¬ v 54
  c293 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 50 ∨ ¬ v 56
  c294 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 51 ∨ ¬ v 52
  c295 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 51 ∨ ¬ v 53
  c296 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 51 ∨ ¬ v 54
  c297 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 51 ∨ ¬ v 55
  c298 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 51 ∨ ¬ v 56
  c299 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 52 ∨ ¬ v 53
  c300 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 52 ∨ ¬ v 54
  c301 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 55
  c302 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 52 ∨ ¬ v 56
  c303 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 53 ∨ ¬ v 54
  c304 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 55
  c307 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 54 ∨ ¬ v 56
  c308 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 55 ∨ ¬ v 56
  c309 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 26
  c310 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 27
  c311 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 28
  c312 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 29
  c313 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 30
  c314 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 31
  c315 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 32
  c316 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 27
  c317 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 28
  c318 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 29
  c319 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 30
  c320 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 31
  c321 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 32
  c322 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 28
  c323 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 29
  c324 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 30
  c325 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 31
  c326 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 32
  c327 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 28 ∨ ¬ v 29
  c328 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 30
  c329 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 31

structure Input4 (v : Nat → Prop) : Prop where
  c330 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 32
  c331 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 30
  c332 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 31
  c333 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 32
  c334 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 31
  c335 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 32
  c336 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 32
  c337 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 34
  c338 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 35
  c339 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 36
  c340 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 33 ∨ ¬ v 37
  c341 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 33 ∨ ¬ v 38
  c342 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 33 ∨ ¬ v 39
  c343 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 33 ∨ ¬ v 40
  c344 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 34 ∨ ¬ v 35
  c345 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 36
  c346 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 37
  c347 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 34 ∨ ¬ v 38
  c348 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 34 ∨ ¬ v 39
  c349 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 34 ∨ ¬ v 40
  c350 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 35 ∨ ¬ v 36
  c351 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 35 ∨ ¬ v 37
  c352 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 35 ∨ ¬ v 38
  c353 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 35 ∨ ¬ v 39
  c354 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 35 ∨ ¬ v 40
  c355 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 37
  c356 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 38
  c357 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 39
  c358 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 40
  c359 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 37 ∨ ¬ v 38
  c360 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 39
  c361 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 40
  c362 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 39
  c363 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40
  c364 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 40
  c365 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42
  c366 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 41 ∨ ¬ v 43
  c367 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 44
  c368 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 45
  c369 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 41 ∨ ¬ v 46
  c371 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 48
  c372 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 42 ∨ ¬ v 43
  c373 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 42 ∨ ¬ v 44
  c374 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 42 ∨ ¬ v 45
  c375 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 42 ∨ ¬ v 46
  c376 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 42 ∨ ¬ v 47
  c377 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 42 ∨ ¬ v 48
  c378 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 44
  c379 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 45
  c380 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 46
  c381 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 47
  c382 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 48
  c383 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45
  c384 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 44 ∨ ¬ v 46
  c385 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 44 ∨ ¬ v 47
  c386 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 48
  c387 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 45 ∨ ¬ v 46
  c388 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 45 ∨ ¬ v 47
  c389 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 45 ∨ ¬ v 48
  c390 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 46 ∨ ¬ v 47
  c393 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 49 ∨ ¬ v 50
  c394 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 49 ∨ ¬ v 51
  c395 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 49 ∨ ¬ v 52
  c396 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 49 ∨ ¬ v 53
  c397 : ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 49 ∨ ¬ v 54
  c398 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 49 ∨ ¬ v 55
  c399 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 49 ∨ ¬ v 56
  c400 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 50 ∨ ¬ v 51
  c401 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 50 ∨ ¬ v 52
  c402 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 50 ∨ ¬ v 53
  c403 : ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 50 ∨ ¬ v 54
  c404 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 50 ∨ ¬ v 55
  c405 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 50 ∨ ¬ v 56
  c406 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 51 ∨ ¬ v 52
  c407 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 51 ∨ ¬ v 53
  c408 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 51 ∨ ¬ v 54
  c409 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 51 ∨ ¬ v 55
  c410 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 51 ∨ ¬ v 56
  c411 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 52 ∨ ¬ v 53
  c412 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 52 ∨ ¬ v 54

structure Input5 (v : Nat → Prop) : Prop where
  c413 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 52 ∨ ¬ v 55
  c414 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 52 ∨ ¬ v 56
  c415 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 53 ∨ ¬ v 54
  c416 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 53 ∨ ¬ v 55
  c418 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 54 ∨ ¬ v 55
  c419 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 54 ∨ ¬ v 56
  c420 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 55 ∨ ¬ v 56
  c421 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 34
  c422 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 35
  c423 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 36
  c424 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 37
  c425 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 38
  c426 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 39
  c427 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 40
  c428 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 35
  c429 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 36
  c430 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 37
  c431 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 38
  c432 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 39
  c433 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 40
  c434 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 36
  c435 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 37
  c436 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 38
  c437 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 39
  c438 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 40
  c439 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 37
  c440 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 38
  c441 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 39
  c442 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 40
  c443 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 38
  c444 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 39
  c445 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 40
  c446 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 39
  c447 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 40
  c448 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 40
  c449 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 42
  c450 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 43
  c451 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 41 ∨ ¬ v 44
  c452 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 45
  c453 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 41 ∨ ¬ v 46
  c454 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 41 ∨ ¬ v 47
  c456 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 43
  c457 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 42 ∨ ¬ v 44
  c458 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 45
  c459 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 42 ∨ ¬ v 46
  c460 : ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 42 ∨ ¬ v 47
  c461 : ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 42 ∨ ¬ v 48
  c462 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 43 ∨ ¬ v 44
  c463 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 45
  c464 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 46
  c465 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 47
  c466 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 48
  c467 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 44 ∨ ¬ v 45
  c468 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 46
  c469 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 47
  c470 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 48
  c471 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 45 ∨ ¬ v 46
  c472 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 47
  c473 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 48
  c474 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 46 ∨ ¬ v 47
  c475 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 48
  c476 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 48
  c477 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 49 ∨ ¬ v 50
  c478 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 49 ∨ ¬ v 51
  c479 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 49 ∨ ¬ v 52
  c480 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 49 ∨ ¬ v 53
  c481 : ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 49 ∨ ¬ v 54
  c482 : ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 49 ∨ ¬ v 55
  c484 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 51
  c485 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 50 ∨ ¬ v 52
  c486 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 50 ∨ ¬ v 53
  c487 : ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 50 ∨ ¬ v 54
  c490 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 51 ∨ ¬ v 52
  c491 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 51 ∨ ¬ v 53
  c492 : ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 51 ∨ ¬ v 54
  c493 : ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 55
  c494 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 51 ∨ ¬ v 56
  c495 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 52 ∨ ¬ v 53
  c496 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 52 ∨ ¬ v 54
  c497 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 52 ∨ ¬ v 55

structure Input6 (v : Nat → Prop) : Prop where
  c498 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 52 ∨ ¬ v 56
  c499 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 53 ∨ ¬ v 54
  c500 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 53 ∨ ¬ v 55
  c501 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 53 ∨ ¬ v 56
  c502 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55
  c503 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 54 ∨ ¬ v 56
  c504 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 56
  c505 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 42
  c506 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 43
  c507 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 44
  c508 : ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 45
  c509 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 46
  c510 : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 47
  c512 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 43
  c513 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 44
  c514 : ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 45
  c515 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 46
  c516 : ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 47
  c517 : ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 48
  c518 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 44
  c519 : ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 45
  c520 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 46
  c521 : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 47
  c522 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 48
  c523 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 45
  c524 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 46
  c525 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 44 ∨ ¬ v 47
  c526 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 48
  c527 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 46
  c528 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 47
  c529 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 48
  c530 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 47
  c531 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 48
  c533 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 50
  c534 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 51
  c535 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 49 ∨ ¬ v 52
  c536 : ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 49 ∨ ¬ v 53
  c537 : ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 49 ∨ ¬ v 54
  c538 : ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 49 ∨ ¬ v 55
  c539 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 49 ∨ ¬ v 56
  c540 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 50 ∨ ¬ v 51
  c541 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 50 ∨ ¬ v 52
  c542 : ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 50 ∨ ¬ v 53
  c543 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 50 ∨ ¬ v 54
  c544 : ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 50 ∨ ¬ v 55
  c546 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 51 ∨ ¬ v 52
  c547 : ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 51 ∨ ¬ v 53
  c548 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 51 ∨ ¬ v 54
  c549 : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 51 ∨ ¬ v 55
  c550 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 51 ∨ ¬ v 56
  c551 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 52 ∨ ¬ v 53
  c552 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 52 ∨ ¬ v 54
  c553 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 52 ∨ ¬ v 55
  c554 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 52 ∨ ¬ v 56
  c555 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 53 ∨ ¬ v 54
  c556 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 53 ∨ ¬ v 55
  c557 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 53 ∨ ¬ v 56
  c558 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 54 ∨ ¬ v 55
  c559 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 56
  c560 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 55 ∨ ¬ v 56
  c561 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 50
  c562 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 51
  c563 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 52
  c564 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 49 ∨ ¬ v 53
  c565 : ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 54
  c566 : ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 55
  c567 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 49 ∨ ¬ v 56
  c568 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 50 ∨ ¬ v 51
  c574 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 52
  c575 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 51 ∨ ¬ v 53
  c577 : ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 51 ∨ ¬ v 55
  c579 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 53
  c580 : ¬ v 44 ∨ ¬ v 46 ∨ ¬ v 52 ∨ ¬ v 54
  c581 : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 52 ∨ ¬ v 55
  c582 : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 56
  c583 : ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 53 ∨ ¬ v 54
  c584 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 55
  c587 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 56
  c589 : v 57 ∨ v 58
  c590 : v 57 ∨ ¬ v 59

structure Input7 (v : Nat → Prop) : Prop where
  c591 : v 57 ∨ ¬ v 60
  c592 : v 57 ∨ ¬ v 61
  c593 : v 57 ∨ ¬ v 62
  c594 : v 57 ∨ ¬ v 63
  c595 : v 57 ∨ ¬ v 64
  c596 : v 57 ∨ ¬ v 65
  c597 : v 57 ∨ ¬ v 66
  c598 : v 67 ∨ v 68 ∨ v 69 ∨ v 70 ∨ v 71
  c599 : ¬ v 67 ∨ v 57
  c600 : ¬ v 67 ∨ ¬ v 59
  c601 : ¬ v 67 ∨ ¬ v 60
  c602 : ¬ v 67 ∨ ¬ v 61
  c603 : ¬ v 67 ∨ ¬ v 62
  c604 : ¬ v 67 ∨ ¬ v 63
  c605 : ¬ v 67 ∨ ¬ v 64
  c606 : ¬ v 67 ∨ ¬ v 65
  c607 : ¬ v 67 ∨ ¬ v 66
  c608 : ¬ v 67 ∨ ¬ v 72 ∨ v 3
  c609 : ¬ v 67 ∨ ¬ v 73 ∨ v 17
  c610 : ¬ v 67 ∨ ¬ v 74 ∨ v 25
  c611 : ¬ v 67 ∨ ¬ v 75 ∨ v 33
  c612 : ¬ v 67 ∨ ¬ v 76 ∨ v 41
  c613 : ¬ v 67 ∨ ¬ v 77 ∨ v 49
  c614 : ¬ v 68 ∨ v 58
  c615 : ¬ v 68 ∨ ¬ v 59
  c616 : ¬ v 68 ∨ ¬ v 78 ∨ v 3
  c617 : ¬ v 68 ∨ ¬ v 79 ∨ v 17
  c618 : ¬ v 68 ∨ ¬ v 80 ∨ v 25
  c619 : ¬ v 68 ∨ ¬ v 81 ∨ v 33
  c620 : ¬ v 68 ∨ ¬ v 82 ∨ v 41
  c621 : ¬ v 68 ∨ ¬ v 83 ∨ v 49
  c622 : ¬ v 69 ∨ v 84
  c623 : ¬ v 69 ∨ ¬ v 85 ∨ v 3
  c624 : ¬ v 69 ∨ ¬ v 86 ∨ v 17
  c625 : ¬ v 69 ∨ ¬ v 87 ∨ v 25
  c626 : ¬ v 69 ∨ ¬ v 88 ∨ v 33
  c627 : ¬ v 69 ∨ ¬ v 89 ∨ v 41
  c628 : ¬ v 69 ∨ ¬ v 90 ∨ v 49
  c629 : ¬ v 70 ∨ v 91
  c630 : ¬ v 70 ∨ ¬ v 92 ∨ v 3
  c631 : ¬ v 70 ∨ ¬ v 93 ∨ v 17
  c632 : ¬ v 70 ∨ ¬ v 94 ∨ v 25
  c633 : ¬ v 70 ∨ ¬ v 95 ∨ v 33
  c636 : ¬ v 71 ∨ v 98
  c638 : ¬ v 71 ∨ ¬ v 100 ∨ v 17
  c639 : ¬ v 71 ∨ ¬ v 101 ∨ v 25
  c640 : ¬ v 71 ∨ ¬ v 102 ∨ v 33
  c644 : ¬ v 105 ∨ ¬ v 72
  c645 : ¬ v 106 ∨ v 58
  c646 : ¬ v 106 ∨ ¬ v 78
  c647 : ¬ v 107 ∨ v 84
  c648 : ¬ v 107 ∨ ¬ v 85
  c649 : ¬ v 107 ∨ v 12
  c650 : ¬ v 108 ∨ v 91
  c651 : ¬ v 108 ∨ ¬ v 92
  c652 : ¬ v 108 ∨ v 14
  c653 : ¬ v 109 ∨ v 98
  c654 : ¬ v 109 ∨ ¬ v 99
  c655 : ¬ v 109 ∨ v 16
  c656 : v 3 ∨ v 105 ∨ v 106 ∨ v 107 ∨ v 108 ∨ v 109
  c658 : ¬ v 110 ∨ ¬ v 73
  c659 : ¬ v 111 ∨ v 58
  c660 : ¬ v 111 ∨ ¬ v 79
  c661 : ¬ v 112 ∨ v 84
  c662 : ¬ v 112 ∨ ¬ v 86
  c663 : ¬ v 112 ∨ v 22
  c664 : ¬ v 113 ∨ v 91
  c665 : ¬ v 113 ∨ ¬ v 93
  c666 : ¬ v 113 ∨ v 23
  c667 : ¬ v 114 ∨ v 98
  c668 : ¬ v 114 ∨ ¬ v 100
  c669 : ¬ v 114 ∨ v 24
  c670 : v 17 ∨ v 110 ∨ v 111 ∨ v 112 ∨ v 113 ∨ v 114
  c672 : ¬ v 115 ∨ ¬ v 74
  c673 : ¬ v 116 ∨ v 58
  c674 : ¬ v 116 ∨ ¬ v 80
  c675 : ¬ v 117 ∨ v 84
  c676 : ¬ v 117 ∨ ¬ v 87
  c677 : ¬ v 117 ∨ v 30
  c678 : ¬ v 118 ∨ v 91

structure Input8 (v : Nat → Prop) : Prop where
  c679 : ¬ v 118 ∨ ¬ v 94
  c680 : ¬ v 118 ∨ v 31
  c681 : ¬ v 119 ∨ v 98
  c682 : ¬ v 119 ∨ ¬ v 101
  c683 : ¬ v 119 ∨ v 32
  c684 : v 25 ∨ v 115 ∨ v 116 ∨ v 117 ∨ v 118 ∨ v 119
  c685 : ¬ v 120 ∨ v 57
  c686 : ¬ v 120 ∨ ¬ v 75
  c687 : ¬ v 121 ∨ v 58
  c688 : ¬ v 121 ∨ ¬ v 81
  c689 : ¬ v 122 ∨ v 84
  c690 : ¬ v 122 ∨ ¬ v 88
  c691 : ¬ v 122 ∨ v 38
  c692 : ¬ v 123 ∨ v 91
  c693 : ¬ v 123 ∨ ¬ v 95
  c694 : ¬ v 123 ∨ v 39
  c695 : ¬ v 124 ∨ v 98
  c696 : ¬ v 124 ∨ ¬ v 102
  c697 : ¬ v 124 ∨ v 40
  c698 : v 33 ∨ v 120 ∨ v 121 ∨ v 122 ∨ v 123 ∨ v 124
  c700 : ¬ v 125 ∨ ¬ v 76
  c701 : ¬ v 126 ∨ v 58
  c705 : ¬ v 127 ∨ v 46
  c706 : ¬ v 128 ∨ v 91
  c707 : ¬ v 128 ∨ ¬ v 96
  c708 : ¬ v 128 ∨ v 47
  c709 : ¬ v 129 ∨ v 98
  c710 : ¬ v 129 ∨ ¬ v 103
  c712 : v 41 ∨ v 125 ∨ v 126 ∨ v 127 ∨ v 128 ∨ v 129
  c714 : ¬ v 130 ∨ ¬ v 77
  c715 : ¬ v 131 ∨ v 58
  c716 : ¬ v 131 ∨ ¬ v 83
  c719 : ¬ v 132 ∨ v 54
  c720 : ¬ v 133 ∨ v 91
  c721 : ¬ v 133 ∨ ¬ v 97
  c722 : ¬ v 133 ∨ v 55
  c723 : ¬ v 134 ∨ v 98
  c724 : ¬ v 134 ∨ ¬ v 104
  c725 : ¬ v 134 ∨ v 56
  c726 : v 49 ∨ v 130 ∨ v 131 ∨ v 132 ∨ v 133 ∨ v 134
  c727 : v 72 ∨ v 78
  c728 : v 72 ∨ ¬ v 59
  c729 : v 72 ∨ ¬ v 60
  c730 : v 72 ∨ ¬ v 61
  c731 : v 72 ∨ ¬ v 62
  c732 : v 72 ∨ ¬ v 63
  c733 : v 72 ∨ ¬ v 64
  c734 : v 72 ∨ ¬ v 65
  c735 : v 72 ∨ ¬ v 66
  c736 : v 135 ∨ v 136 ∨ v 137 ∨ v 138 ∨ v 139
  c737 : ¬ v 135 ∨ v 72
  c738 : ¬ v 135 ∨ ¬ v 59
  c739 : ¬ v 135 ∨ ¬ v 60
  c740 : ¬ v 135 ∨ ¬ v 61
  c741 : ¬ v 135 ∨ ¬ v 62
  c742 : ¬ v 135 ∨ ¬ v 63
  c743 : ¬ v 135 ∨ ¬ v 64
  c744 : ¬ v 135 ∨ ¬ v 65
  c745 : ¬ v 135 ∨ ¬ v 66
  c746 : ¬ v 135 ∨ ¬ v 57 ∨ v 2
  c747 : ¬ v 135 ∨ ¬ v 73 ∨ v 18
  c748 : ¬ v 135 ∨ ¬ v 74 ∨ v 26
  c749 : ¬ v 135 ∨ ¬ v 75 ∨ v 34
  c750 : ¬ v 135 ∨ ¬ v 76 ∨ v 42
  c751 : ¬ v 135 ∨ ¬ v 77 ∨ v 50
  c752 : ¬ v 136 ∨ v 78
  c753 : ¬ v 136 ∨ ¬ v 60
  c754 : ¬ v 136 ∨ ¬ v 58 ∨ v 2
  c755 : ¬ v 136 ∨ ¬ v 79 ∨ v 18
  c756 : ¬ v 136 ∨ ¬ v 80 ∨ v 26
  c757 : ¬ v 136 ∨ ¬ v 81 ∨ v 34
  c758 : ¬ v 136 ∨ ¬ v 82 ∨ v 42
  c759 : ¬ v 136 ∨ ¬ v 83 ∨ v 50
  c760 : ¬ v 137 ∨ v 85
  c761 : ¬ v 137 ∨ ¬ v 84 ∨ v 2
  c762 : ¬ v 137 ∨ ¬ v 86 ∨ v 18
  c763 : ¬ v 137 ∨ ¬ v 87 ∨ v 26
  c764 : ¬ v 137 ∨ ¬ v 88 ∨ v 34
  c765 : ¬ v 137 ∨ ¬ v 89 ∨ v 42
  c766 : ¬ v 137 ∨ ¬ v 90 ∨ v 50

structure Input9 (v : Nat → Prop) : Prop where
  c767 : ¬ v 138 ∨ v 92
  c768 : ¬ v 138 ∨ ¬ v 91 ∨ v 2
  c769 : ¬ v 138 ∨ ¬ v 93 ∨ v 18
  c770 : ¬ v 138 ∨ ¬ v 94 ∨ v 26
  c771 : ¬ v 138 ∨ ¬ v 95 ∨ v 34
  c772 : ¬ v 138 ∨ ¬ v 96 ∨ v 42
  c773 : ¬ v 138 ∨ ¬ v 97 ∨ v 50
  c774 : ¬ v 139 ∨ v 99
  c777 : ¬ v 139 ∨ ¬ v 101 ∨ v 26
  c781 : ¬ v 140 ∨ v 72
  c782 : ¬ v 140 ∨ ¬ v 57
  c783 : ¬ v 141 ∨ v 78
  c784 : ¬ v 141 ∨ ¬ v 58
  c785 : ¬ v 142 ∨ v 85
  c786 : ¬ v 142 ∨ ¬ v 84
  c787 : ¬ v 142 ∨ v 11
  c788 : ¬ v 143 ∨ v 92
  c789 : ¬ v 143 ∨ ¬ v 91
  c790 : ¬ v 143 ∨ v 13
  c791 : ¬ v 144 ∨ v 99
  c792 : ¬ v 144 ∨ ¬ v 98
  c793 : ¬ v 144 ∨ v 15
  c794 : v 2 ∨ v 140 ∨ v 141 ∨ v 142 ∨ v 143 ∨ v 144
  c796 : ¬ v 145 ∨ ¬ v 73
  c797 : ¬ v 146 ∨ v 78
  c798 : ¬ v 146 ∨ ¬ v 79
  c799 : ¬ v 147 ∨ v 85
  c800 : ¬ v 147 ∨ ¬ v 86
  c801 : ¬ v 147 ∨ v 22
  c802 : ¬ v 148 ∨ v 92
  c803 : ¬ v 148 ∨ ¬ v 93
  c804 : ¬ v 148 ∨ v 23
  c805 : ¬ v 149 ∨ v 99
  c806 : ¬ v 149 ∨ ¬ v 100
  c807 : ¬ v 149 ∨ v 24
  c808 : v 18 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149
  c810 : ¬ v 150 ∨ ¬ v 74
  c811 : ¬ v 151 ∨ v 78
  c812 : ¬ v 151 ∨ ¬ v 80
  c813 : ¬ v 152 ∨ v 85
  c814 : ¬ v 152 ∨ ¬ v 87
  c815 : ¬ v 152 ∨ v 30
  c816 : ¬ v 153 ∨ v 92
  c817 : ¬ v 153 ∨ ¬ v 94
  c818 : ¬ v 153 ∨ v 31
  c819 : ¬ v 154 ∨ v 99
  c820 : ¬ v 154 ∨ ¬ v 101
  c821 : ¬ v 154 ∨ v 32
  c822 : v 26 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154
  c823 : ¬ v 155 ∨ v 72
  c824 : ¬ v 155 ∨ ¬ v 75
  c825 : ¬ v 156 ∨ v 78
  c826 : ¬ v 156 ∨ ¬ v 81
  c827 : ¬ v 157 ∨ v 85
  c828 : ¬ v 157 ∨ ¬ v 88
  c829 : ¬ v 157 ∨ v 38
  c830 : ¬ v 158 ∨ v 92
  c831 : ¬ v 158 ∨ ¬ v 95
  c832 : ¬ v 158 ∨ v 39
  c833 : ¬ v 159 ∨ v 99
  c834 : ¬ v 159 ∨ ¬ v 102
  c835 : ¬ v 159 ∨ v 40
  c836 : v 34 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158 ∨ v 159
  c837 : ¬ v 160 ∨ v 72
  c838 : ¬ v 160 ∨ ¬ v 76
  c839 : ¬ v 161 ∨ v 78
  c840 : ¬ v 161 ∨ ¬ v 82
  c841 : ¬ v 162 ∨ v 85
  c842 : ¬ v 162 ∨ ¬ v 89
  c843 : ¬ v 162 ∨ v 46
  c844 : ¬ v 163 ∨ v 92
  c845 : ¬ v 163 ∨ ¬ v 96
  c846 : ¬ v 163 ∨ v 47
  c847 : ¬ v 164 ∨ v 99
  c848 : ¬ v 164 ∨ ¬ v 103
  c849 : ¬ v 164 ∨ v 48
  c850 : v 42 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164
  c852 : ¬ v 165 ∨ ¬ v 77
  c853 : ¬ v 166 ∨ v 78
  c855 : ¬ v 167 ∨ v 85

structure Input10 (v : Nat → Prop) : Prop where
  c856 : ¬ v 167 ∨ ¬ v 90
  c857 : ¬ v 167 ∨ v 54
  c858 : ¬ v 168 ∨ v 92
  c859 : ¬ v 168 ∨ ¬ v 97
  c860 : ¬ v 168 ∨ v 55
  c861 : ¬ v 169 ∨ v 99
  c862 : ¬ v 169 ∨ ¬ v 104
  c863 : ¬ v 169 ∨ v 56
  c864 : v 50 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169
  c865 : v 73 ∨ v 79
  c866 : v 73 ∨ ¬ v 59
  c867 : v 73 ∨ ¬ v 60
  c868 : v 73 ∨ ¬ v 61
  c869 : v 73 ∨ ¬ v 62
  c870 : v 73 ∨ ¬ v 63
  c871 : v 73 ∨ ¬ v 64
  c872 : v 73 ∨ ¬ v 65
  c873 : v 73 ∨ ¬ v 66
  c874 : v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174
  c875 : ¬ v 170 ∨ v 73
  c876 : ¬ v 170 ∨ ¬ v 59
  c877 : ¬ v 170 ∨ ¬ v 60
  c878 : ¬ v 170 ∨ ¬ v 61
  c879 : ¬ v 170 ∨ ¬ v 62
  c880 : ¬ v 170 ∨ ¬ v 63
  c881 : ¬ v 170 ∨ ¬ v 64
  c882 : ¬ v 170 ∨ ¬ v 65
  c884 : ¬ v 170 ∨ ¬ v 57 ∨ v 5
  c885 : ¬ v 170 ∨ ¬ v 72 ∨ v 6
  c886 : ¬ v 170 ∨ ¬ v 74 ∨ v 27
  c887 : ¬ v 170 ∨ ¬ v 75 ∨ v 35
  c890 : ¬ v 171 ∨ v 79
  c891 : ¬ v 171 ∨ ¬ v 61
  c892 : ¬ v 171 ∨ ¬ v 58 ∨ v 5
  c893 : ¬ v 171 ∨ ¬ v 78 ∨ v 6
  c894 : ¬ v 171 ∨ ¬ v 80 ∨ v 27
  c895 : ¬ v 171 ∨ ¬ v 81 ∨ v 35
  c896 : ¬ v 171 ∨ ¬ v 82 ∨ v 43
  c897 : ¬ v 171 ∨ ¬ v 83 ∨ v 51
  c898 : ¬ v 172 ∨ v 86
  c899 : ¬ v 172 ∨ ¬ v 84 ∨ v 5
  c900 : ¬ v 172 ∨ ¬ v 85 ∨ v 6
  c901 : ¬ v 172 ∨ ¬ v 87 ∨ v 27
  c902 : ¬ v 172 ∨ ¬ v 88 ∨ v 35
  c903 : ¬ v 172 ∨ ¬ v 89 ∨ v 43
  c904 : ¬ v 172 ∨ ¬ v 90 ∨ v 51
  c905 : ¬ v 173 ∨ v 93
  c906 : ¬ v 173 ∨ ¬ v 91 ∨ v 5
  c907 : ¬ v 173 ∨ ¬ v 92 ∨ v 6
  c908 : ¬ v 173 ∨ ¬ v 94 ∨ v 27
  c909 : ¬ v 173 ∨ ¬ v 95 ∨ v 35
  c910 : ¬ v 173 ∨ ¬ v 96 ∨ v 43
  c911 : ¬ v 173 ∨ ¬ v 97 ∨ v 51
  c912 : ¬ v 174 ∨ v 100
  c913 : ¬ v 174 ∨ ¬ v 98 ∨ v 5
  c914 : ¬ v 174 ∨ ¬ v 99 ∨ v 6
  c915 : ¬ v 174 ∨ ¬ v 101 ∨ v 27
  c916 : ¬ v 174 ∨ ¬ v 102 ∨ v 35
  c920 : ¬ v 175 ∨ ¬ v 57
  c921 : ¬ v 176 ∨ v 79
  c922 : ¬ v 176 ∨ ¬ v 58
  c923 : ¬ v 177 ∨ v 86
  c924 : ¬ v 177 ∨ ¬ v 84
  c925 : ¬ v 177 ∨ v 11
  c926 : ¬ v 178 ∨ v 93
  c927 : ¬ v 178 ∨ ¬ v 91
  c928 : ¬ v 178 ∨ v 13
  c929 : ¬ v 179 ∨ v 100
  c930 : ¬ v 179 ∨ ¬ v 98
  c931 : ¬ v 179 ∨ v 15
  c932 : v 5 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179
  c933 : ¬ v 180 ∨ v 73
  c934 : ¬ v 180 ∨ ¬ v 72
  c935 : ¬ v 181 ∨ v 79
  c936 : ¬ v 181 ∨ ¬ v 78
  c937 : ¬ v 182 ∨ v 86
  c938 : ¬ v 182 ∨ ¬ v 85
  c939 : ¬ v 182 ∨ v 12
  c940 : ¬ v 183 ∨ v 93
  c941 : ¬ v 183 ∨ ¬ v 92

structure Input11 (v : Nat → Prop) : Prop where
  c942 : ¬ v 183 ∨ v 14
  c943 : ¬ v 184 ∨ v 100
  c944 : ¬ v 184 ∨ ¬ v 99
  c945 : ¬ v 184 ∨ v 16
  c946 : v 6 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184
  c947 : ¬ v 185 ∨ v 73
  c948 : ¬ v 185 ∨ ¬ v 74
  c949 : ¬ v 186 ∨ v 79
  c950 : ¬ v 186 ∨ ¬ v 80
  c951 : ¬ v 187 ∨ v 86
  c952 : ¬ v 187 ∨ ¬ v 87
  c953 : ¬ v 187 ∨ v 30
  c954 : ¬ v 188 ∨ v 93
  c955 : ¬ v 188 ∨ ¬ v 94
  c956 : ¬ v 188 ∨ v 31
  c957 : ¬ v 189 ∨ v 100
  c958 : ¬ v 189 ∨ ¬ v 101
  c959 : ¬ v 189 ∨ v 32
  c960 : v 27 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189
  c961 : ¬ v 190 ∨ v 73
  c962 : ¬ v 190 ∨ ¬ v 75
  c963 : ¬ v 191 ∨ v 79
  c964 : ¬ v 191 ∨ ¬ v 81
  c965 : ¬ v 192 ∨ v 86
  c966 : ¬ v 192 ∨ ¬ v 88
  c967 : ¬ v 192 ∨ v 38
  c968 : ¬ v 193 ∨ v 93
  c969 : ¬ v 193 ∨ ¬ v 95
  c970 : ¬ v 193 ∨ v 39
  c971 : ¬ v 194 ∨ v 100
  c972 : ¬ v 194 ∨ ¬ v 102
  c973 : ¬ v 194 ∨ v 40
  c974 : v 35 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 ∨ v 194
  c976 : ¬ v 195 ∨ ¬ v 76
  c977 : ¬ v 196 ∨ v 79
  c979 : ¬ v 197 ∨ v 86
  c980 : ¬ v 197 ∨ ¬ v 89
  c981 : ¬ v 197 ∨ v 46
  c982 : ¬ v 198 ∨ v 93
  c984 : ¬ v 198 ∨ v 47
  c985 : ¬ v 199 ∨ v 100
  c986 : ¬ v 199 ∨ ¬ v 103
  c987 : ¬ v 199 ∨ v 48
  c988 : v 43 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199
  c990 : ¬ v 200 ∨ ¬ v 77
  c991 : ¬ v 201 ∨ v 79
  c993 : ¬ v 202 ∨ v 86
  c994 : ¬ v 202 ∨ ¬ v 90
  c995 : ¬ v 202 ∨ v 54
  c996 : ¬ v 203 ∨ v 93
  c997 : ¬ v 203 ∨ ¬ v 97
  c998 : ¬ v 203 ∨ v 55
  c999 : ¬ v 204 ∨ v 100
  c1000 : ¬ v 204 ∨ ¬ v 104
  c1001 : ¬ v 204 ∨ v 56
  c1002 : v 51 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204
  c1003 : v 74 ∨ v 80
  c1004 : v 74 ∨ ¬ v 59
  c1005 : v 74 ∨ ¬ v 60
  c1006 : v 74 ∨ ¬ v 61
  c1007 : v 74 ∨ ¬ v 62
  c1008 : v 74 ∨ ¬ v 63
  c1009 : v 74 ∨ ¬ v 64
  c1010 : v 74 ∨ ¬ v 65
  c1011 : v 74 ∨ ¬ v 66
  c1012 : v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209
  c1013 : ¬ v 205 ∨ v 74
  c1014 : ¬ v 205 ∨ ¬ v 59
  c1015 : ¬ v 205 ∨ ¬ v 60
  c1016 : ¬ v 205 ∨ ¬ v 61
  c1017 : ¬ v 205 ∨ ¬ v 62
  c1018 : ¬ v 205 ∨ ¬ v 63
  c1019 : ¬ v 205 ∨ ¬ v 64
  c1021 : ¬ v 205 ∨ ¬ v 66
  c1022 : ¬ v 205 ∨ ¬ v 57 ∨ v 7
  c1023 : ¬ v 205 ∨ ¬ v 72 ∨ v 8
  c1024 : ¬ v 205 ∨ ¬ v 73 ∨ v 20
  c1025 : ¬ v 205 ∨ ¬ v 75 ∨ v 36
  c1028 : ¬ v 206 ∨ v 80
  c1029 : ¬ v 206 ∨ ¬ v 62

structure Input12 (v : Nat → Prop) : Prop where
  c1030 : ¬ v 206 ∨ ¬ v 58 ∨ v 7
  c1031 : ¬ v 206 ∨ ¬ v 78 ∨ v 8
  c1032 : ¬ v 206 ∨ ¬ v 79 ∨ v 20
  c1033 : ¬ v 206 ∨ ¬ v 81 ∨ v 36
  c1034 : ¬ v 206 ∨ ¬ v 82 ∨ v 44
  c1035 : ¬ v 206 ∨ ¬ v 83 ∨ v 52
  c1036 : ¬ v 207 ∨ v 87
  c1037 : ¬ v 207 ∨ ¬ v 84 ∨ v 7
  c1038 : ¬ v 207 ∨ ¬ v 85 ∨ v 8
  c1039 : ¬ v 207 ∨ ¬ v 86 ∨ v 20
  c1040 : ¬ v 207 ∨ ¬ v 88 ∨ v 36
  c1043 : ¬ v 208 ∨ v 94
  c1044 : ¬ v 208 ∨ ¬ v 91 ∨ v 7
  c1045 : ¬ v 208 ∨ ¬ v 92 ∨ v 8
  c1046 : ¬ v 208 ∨ ¬ v 93 ∨ v 20
  c1047 : ¬ v 208 ∨ ¬ v 95 ∨ v 36
  c1048 : ¬ v 208 ∨ ¬ v 96 ∨ v 44
  c1049 : ¬ v 208 ∨ ¬ v 97 ∨ v 52
  c1050 : ¬ v 209 ∨ v 101
  c1051 : ¬ v 209 ∨ ¬ v 98 ∨ v 7
  c1052 : ¬ v 209 ∨ ¬ v 99 ∨ v 8
  c1053 : ¬ v 209 ∨ ¬ v 100 ∨ v 20
  c1054 : ¬ v 209 ∨ ¬ v 102 ∨ v 36
  c1055 : ¬ v 209 ∨ ¬ v 103 ∨ v 44
  c1056 : ¬ v 209 ∨ ¬ v 104 ∨ v 52
  c1057 : ¬ v 210 ∨ v 74
  c1058 : ¬ v 210 ∨ ¬ v 57
  c1059 : ¬ v 211 ∨ v 80
  c1060 : ¬ v 211 ∨ ¬ v 58
  c1061 : ¬ v 212 ∨ v 87
  c1062 : ¬ v 212 ∨ ¬ v 84
  c1063 : ¬ v 212 ∨ v 11
  c1064 : ¬ v 213 ∨ v 94
  c1065 : ¬ v 213 ∨ ¬ v 91
  c1066 : ¬ v 213 ∨ v 13
  c1067 : ¬ v 214 ∨ v 101
  c1068 : ¬ v 214 ∨ ¬ v 98
  c1069 : ¬ v 214 ∨ v 15
  c1070 : v 7 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214
  c1072 : ¬ v 215 ∨ ¬ v 72
  c1073 : ¬ v 216 ∨ v 80
  c1074 : ¬ v 216 ∨ ¬ v 78
  c1075 : ¬ v 217 ∨ v 87
  c1076 : ¬ v 217 ∨ ¬ v 85
  c1077 : ¬ v 217 ∨ v 12
  c1078 : ¬ v 218 ∨ v 94
  c1079 : ¬ v 218 ∨ ¬ v 92
  c1080 : ¬ v 218 ∨ v 14
  c1081 : ¬ v 219 ∨ v 101
  c1082 : ¬ v 219 ∨ ¬ v 99
  c1083 : ¬ v 219 ∨ v 16
  c1084 : v 8 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219
  c1085 : ¬ v 220 ∨ v 74
  c1086 : ¬ v 220 ∨ ¬ v 73
  c1087 : ¬ v 221 ∨ v 80
  c1088 : ¬ v 221 ∨ ¬ v 79
  c1089 : ¬ v 222 ∨ v 87
  c1090 : ¬ v 222 ∨ ¬ v 86
  c1091 : ¬ v 222 ∨ v 22
  c1092 : ¬ v 223 ∨ v 94
  c1093 : ¬ v 223 ∨ ¬ v 93
  c1094 : ¬ v 223 ∨ v 23
  c1095 : ¬ v 224 ∨ v 101
  c1096 : ¬ v 224 ∨ ¬ v 100
  c1097 : ¬ v 224 ∨ v 24
  c1098 : v 20 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224
  c1099 : ¬ v 225 ∨ v 74
  c1100 : ¬ v 225 ∨ ¬ v 75
  c1101 : ¬ v 226 ∨ v 80
  c1102 : ¬ v 226 ∨ ¬ v 81
  c1103 : ¬ v 227 ∨ v 87
  c1104 : ¬ v 227 ∨ ¬ v 88
  c1105 : ¬ v 227 ∨ v 38
  c1106 : ¬ v 228 ∨ v 94
  c1107 : ¬ v 228 ∨ ¬ v 95
  c1108 : ¬ v 228 ∨ v 39
  c1109 : ¬ v 229 ∨ v 101
  c1110 : ¬ v 229 ∨ ¬ v 102
  c1111 : ¬ v 229 ∨ v 40
  c1112 : v 36 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229

structure Input13 (v : Nat → Prop) : Prop where
  c1113 : ¬ v 230 ∨ v 74
  c1114 : ¬ v 230 ∨ ¬ v 76
  c1115 : ¬ v 231 ∨ v 80
  c1116 : ¬ v 231 ∨ ¬ v 82
  c1117 : ¬ v 232 ∨ v 87
  c1119 : ¬ v 232 ∨ v 46
  c1120 : ¬ v 233 ∨ v 94
  c1121 : ¬ v 233 ∨ ¬ v 96
  c1122 : ¬ v 233 ∨ v 47
  c1123 : ¬ v 234 ∨ v 101
  c1124 : ¬ v 234 ∨ ¬ v 103
  c1125 : ¬ v 234 ∨ v 48
  c1126 : v 44 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234
  c1128 : ¬ v 235 ∨ ¬ v 77
  c1129 : ¬ v 236 ∨ v 80
  c1131 : ¬ v 237 ∨ v 87
  c1133 : ¬ v 237 ∨ v 54
  c1134 : ¬ v 238 ∨ v 94
  c1135 : ¬ v 238 ∨ ¬ v 97
  c1136 : ¬ v 238 ∨ v 55
  c1137 : ¬ v 239 ∨ v 101
  c1138 : ¬ v 239 ∨ ¬ v 104
  c1139 : ¬ v 239 ∨ v 56
  c1140 : v 52 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239
  c1141 : v 75 ∨ v 81
  c1142 : v 75 ∨ ¬ v 59
  c1143 : v 75 ∨ ¬ v 60
  c1144 : v 75 ∨ ¬ v 61
  c1145 : v 75 ∨ ¬ v 62
  c1146 : v 75 ∨ ¬ v 63
  c1147 : v 75 ∨ ¬ v 64
  c1148 : v 75 ∨ ¬ v 65
  c1149 : v 75 ∨ ¬ v 66
  c1150 : v 240 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244
  c1151 : ¬ v 240 ∨ v 75
  c1152 : ¬ v 240 ∨ ¬ v 59
  c1153 : ¬ v 240 ∨ ¬ v 60
  c1154 : ¬ v 240 ∨ ¬ v 61
  c1155 : ¬ v 240 ∨ ¬ v 62
  c1157 : ¬ v 240 ∨ ¬ v 64
  c1161 : ¬ v 240 ∨ ¬ v 72 ∨ v 10
  c1162 : ¬ v 240 ∨ ¬ v 73 ∨ v 21
  c1163 : ¬ v 240 ∨ ¬ v 74 ∨ v 29
  c1166 : ¬ v 241 ∨ v 81
  c1167 : ¬ v 241 ∨ ¬ v 63
  c1168 : ¬ v 241 ∨ ¬ v 58 ∨ v 9
  c1169 : ¬ v 241 ∨ ¬ v 78 ∨ v 10
  c1170 : ¬ v 241 ∨ ¬ v 79 ∨ v 21
  c1171 : ¬ v 241 ∨ ¬ v 80 ∨ v 29
  c1174 : ¬ v 242 ∨ v 88
  c1175 : ¬ v 242 ∨ ¬ v 84 ∨ v 9
  c1176 : ¬ v 242 ∨ ¬ v 85 ∨ v 10
  c1177 : ¬ v 242 ∨ ¬ v 86 ∨ v 21
  c1178 : ¬ v 242 ∨ ¬ v 87 ∨ v 29
  c1181 : ¬ v 243 ∨ v 95
  c1182 : ¬ v 243 ∨ ¬ v 91 ∨ v 9
  c1183 : ¬ v 243 ∨ ¬ v 92 ∨ v 10
  c1184 : ¬ v 243 ∨ ¬ v 93 ∨ v 21
  c1185 : ¬ v 243 ∨ ¬ v 94 ∨ v 29
  c1186 : ¬ v 243 ∨ ¬ v 96 ∨ v 45
  c1187 : ¬ v 243 ∨ ¬ v 97 ∨ v 53
  c1188 : ¬ v 244 ∨ v 102
  c1189 : ¬ v 244 ∨ ¬ v 98 ∨ v 9
  c1190 : ¬ v 244 ∨ ¬ v 99 ∨ v 10
  c1191 : ¬ v 244 ∨ ¬ v 100 ∨ v 21
  c1192 : ¬ v 244 ∨ ¬ v 101 ∨ v 29
  c1193 : ¬ v 244 ∨ ¬ v 103 ∨ v 45
  c1194 : ¬ v 244 ∨ ¬ v 104 ∨ v 53
  c1196 : ¬ v 245 ∨ ¬ v 57
  c1197 : ¬ v 246 ∨ v 81
  c1198 : ¬ v 246 ∨ ¬ v 58
  c1199 : ¬ v 247 ∨ v 88
  c1200 : ¬ v 247 ∨ ¬ v 84
  c1201 : ¬ v 247 ∨ v 11
  c1202 : ¬ v 248 ∨ v 95
  c1203 : ¬ v 248 ∨ ¬ v 91
  c1204 : ¬ v 248 ∨ v 13
  c1205 : ¬ v 249 ∨ v 102
  c1206 : ¬ v 249 ∨ ¬ v 98
  c1207 : ¬ v 249 ∨ v 15

structure Input14 (v : Nat → Prop) : Prop where
  c1208 : v 9 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249
  c1209 : ¬ v 250 ∨ v 75
  c1210 : ¬ v 250 ∨ ¬ v 72
  c1211 : ¬ v 251 ∨ v 81
  c1212 : ¬ v 251 ∨ ¬ v 78
  c1213 : ¬ v 252 ∨ v 88
  c1214 : ¬ v 252 ∨ ¬ v 85
  c1215 : ¬ v 252 ∨ v 12
  c1216 : ¬ v 253 ∨ v 95
  c1217 : ¬ v 253 ∨ ¬ v 92
  c1218 : ¬ v 253 ∨ v 14
  c1219 : ¬ v 254 ∨ v 102
  c1220 : ¬ v 254 ∨ ¬ v 99
  c1221 : ¬ v 254 ∨ v 16
  c1222 : v 10 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254
  c1223 : ¬ v 255 ∨ v 75
  c1224 : ¬ v 255 ∨ ¬ v 73
  c1225 : ¬ v 256 ∨ v 81
  c1226 : ¬ v 256 ∨ ¬ v 79
  c1227 : ¬ v 257 ∨ v 88
  c1228 : ¬ v 257 ∨ ¬ v 86
  c1229 : ¬ v 257 ∨ v 22
  c1230 : ¬ v 258 ∨ v 95
  c1231 : ¬ v 258 ∨ ¬ v 93
  c1232 : ¬ v 258 ∨ v 23
  c1233 : ¬ v 259 ∨ v 102
  c1234 : ¬ v 259 ∨ ¬ v 100
  c1235 : ¬ v 259 ∨ v 24
  c1236 : v 21 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 ∨ v 259
  c1237 : ¬ v 260 ∨ v 75
  c1238 : ¬ v 260 ∨ ¬ v 74
  c1239 : ¬ v 261 ∨ v 81
  c1240 : ¬ v 261 ∨ ¬ v 80
  c1241 : ¬ v 262 ∨ v 88
  c1242 : ¬ v 262 ∨ ¬ v 87
  c1243 : ¬ v 262 ∨ v 30
  c1244 : ¬ v 263 ∨ v 95
  c1245 : ¬ v 263 ∨ ¬ v 94
  c1246 : ¬ v 263 ∨ v 31
  c1247 : ¬ v 264 ∨ v 102
  c1248 : ¬ v 264 ∨ ¬ v 101
  c1249 : ¬ v 264 ∨ v 32
  c1250 : v 29 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264
  c1252 : ¬ v 265 ∨ ¬ v 76
  c1253 : ¬ v 266 ∨ v 81
  c1255 : ¬ v 267 ∨ v 88
  c1256 : ¬ v 267 ∨ ¬ v 89
  c1257 : ¬ v 267 ∨ v 46
  c1258 : ¬ v 268 ∨ v 95
  c1259 : ¬ v 268 ∨ ¬ v 96
  c1260 : ¬ v 268 ∨ v 47
  c1261 : ¬ v 269 ∨ v 102
  c1263 : ¬ v 269 ∨ v 48
  c1264 : v 45 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269
  c1266 : ¬ v 270 ∨ ¬ v 77
  c1267 : ¬ v 271 ∨ v 81
  c1269 : ¬ v 272 ∨ v 88
  c1270 : ¬ v 272 ∨ ¬ v 90
  c1271 : ¬ v 272 ∨ v 54
  c1272 : ¬ v 273 ∨ v 95
  c1273 : ¬ v 273 ∨ ¬ v 97
  c1274 : ¬ v 273 ∨ v 55
  c1275 : ¬ v 274 ∨ v 102
  c1276 : ¬ v 274 ∨ ¬ v 104
  c1277 : ¬ v 274 ∨ v 56
  c1278 : v 53 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274
  c1279 : v 76 ∨ v 82
  c1280 : v 76 ∨ ¬ v 59
  c1281 : v 76 ∨ ¬ v 60
  c1282 : v 76 ∨ ¬ v 61
  c1283 : v 76 ∨ ¬ v 62
  c1284 : v 76 ∨ ¬ v 63
  c1286 : v 76 ∨ ¬ v 65
  c1287 : v 76 ∨ ¬ v 66
  c1288 : ¬ v 275 ∨ v 276 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280
  c1289 : ¬ v 276 ∨ v 76
  c1290 : ¬ v 276 ∨ ¬ v 59
  c1291 : ¬ v 276 ∨ ¬ v 60
  c1292 : ¬ v 276 ∨ ¬ v 61
  c1293 : ¬ v 276 ∨ ¬ v 62

structure Input15 (v : Nat → Prop) : Prop where
  c1294 : ¬ v 276 ∨ ¬ v 63
  c1295 : ¬ v 276 ∨ ¬ v 64
  c1296 : ¬ v 276 ∨ ¬ v 65
  c1297 : ¬ v 276 ∨ ¬ v 66
  c1298 : ¬ v 276 ∨ ¬ v 57 ∨ v 1
  c1299 : ¬ v 276 ∨ ¬ v 72 ∨ v 3
  c1300 : ¬ v 276 ∨ ¬ v 73 ∨ v 17
  c1301 : ¬ v 276 ∨ ¬ v 74 ∨ v 25
  c1302 : ¬ v 276 ∨ ¬ v 75 ∨ v 33
  c1303 : ¬ v 276 ∨ ¬ v 77 ∨ v 49
  c1304 : ¬ v 277 ∨ v 82
  c1305 : ¬ v 277 ∨ ¬ v 59
  c1306 : ¬ v 277 ∨ ¬ v 58 ∨ v 1
  c1307 : ¬ v 277 ∨ ¬ v 78 ∨ v 3
  c1308 : ¬ v 277 ∨ ¬ v 79 ∨ v 17
  c1309 : ¬ v 277 ∨ ¬ v 80 ∨ v 25
  c1310 : ¬ v 277 ∨ ¬ v 81 ∨ v 33
  c1311 : ¬ v 277 ∨ ¬ v 83 ∨ v 49
  c1312 : ¬ v 278 ∨ v 89
  c1313 : ¬ v 278 ∨ ¬ v 84 ∨ v 1
  c1314 : ¬ v 278 ∨ ¬ v 85 ∨ v 3
  c1315 : ¬ v 278 ∨ ¬ v 86 ∨ v 17
  c1316 : ¬ v 278 ∨ ¬ v 87 ∨ v 25
  c1317 : ¬ v 278 ∨ ¬ v 88 ∨ v 33
  c1319 : ¬ v 279 ∨ v 96
  c1320 : ¬ v 279 ∨ ¬ v 91 ∨ v 1
  c1321 : ¬ v 279 ∨ ¬ v 92 ∨ v 3
  c1322 : ¬ v 279 ∨ ¬ v 93 ∨ v 17
  c1323 : ¬ v 279 ∨ ¬ v 94 ∨ v 25
  c1324 : ¬ v 279 ∨ ¬ v 95 ∨ v 33
  c1325 : ¬ v 279 ∨ ¬ v 97 ∨ v 49
  c1326 : ¬ v 280 ∨ v 103
  c1327 : ¬ v 280 ∨ ¬ v 98 ∨ v 1
  c1328 : ¬ v 280 ∨ ¬ v 99 ∨ v 3
  c1329 : ¬ v 280 ∨ ¬ v 100 ∨ v 17
  c1330 : ¬ v 280 ∨ ¬ v 101 ∨ v 25
  c1331 : ¬ v 280 ∨ ¬ v 102 ∨ v 33
  c1332 : ¬ v 280 ∨ ¬ v 104 ∨ v 49
  c1333 : ¬ v 281 ∨ v 282 ∨ v 283 ∨ v 284 ∨ v 285 ∨ v 286
  c1335 : ¬ v 282 ∨ ¬ v 59
  c1336 : ¬ v 282 ∨ ¬ v 60
  c1337 : ¬ v 282 ∨ ¬ v 61
  c1338 : ¬ v 282 ∨ ¬ v 62
  c1339 : ¬ v 282 ∨ ¬ v 63
  c1340 : ¬ v 282 ∨ ¬ v 64
  c1341 : ¬ v 282 ∨ ¬ v 65
  c1342 : ¬ v 282 ∨ ¬ v 66
  c1343 : ¬ v 282 ∨ ¬ v 57 ∨ v 2
  c1344 : ¬ v 282 ∨ ¬ v 72 ∨ v 4
  c1345 : ¬ v 282 ∨ ¬ v 73 ∨ v 18
  c1346 : ¬ v 282 ∨ ¬ v 74 ∨ v 26
  c1347 : ¬ v 282 ∨ ¬ v 75 ∨ v 34
  c1349 : ¬ v 283 ∨ v 82
  c1350 : ¬ v 283 ∨ ¬ v 60
  c1351 : ¬ v 283 ∨ ¬ v 58 ∨ v 2
  c1352 : ¬ v 283 ∨ ¬ v 78 ∨ v 4
  c1353 : ¬ v 283 ∨ ¬ v 79 ∨ v 18
  c1354 : ¬ v 283 ∨ ¬ v 80 ∨ v 26
  c1355 : ¬ v 283 ∨ ¬ v 81 ∨ v 34
  c1357 : ¬ v 284 ∨ v 89
  c1358 : ¬ v 284 ∨ ¬ v 84 ∨ v 2
  c1359 : ¬ v 284 ∨ ¬ v 85 ∨ v 4
  c1360 : ¬ v 284 ∨ ¬ v 86 ∨ v 18
  c1361 : ¬ v 284 ∨ ¬ v 87 ∨ v 26
  c1362 : ¬ v 284 ∨ ¬ v 88 ∨ v 34
  c1363 : ¬ v 284 ∨ ¬ v 90 ∨ v 50
  c1364 : ¬ v 285 ∨ v 96
  c1366 : ¬ v 285 ∨ ¬ v 92 ∨ v 4
  c1367 : ¬ v 285 ∨ ¬ v 93 ∨ v 18
  c1368 : ¬ v 285 ∨ ¬ v 94 ∨ v 26
  c1369 : ¬ v 285 ∨ ¬ v 95 ∨ v 34
  c1370 : ¬ v 285 ∨ ¬ v 97 ∨ v 50
  c1371 : ¬ v 286 ∨ v 103
  c1372 : ¬ v 286 ∨ ¬ v 98 ∨ v 2
  c1373 : ¬ v 286 ∨ ¬ v 99 ∨ v 4
  c1374 : ¬ v 286 ∨ ¬ v 100 ∨ v 18
  c1375 : ¬ v 286 ∨ ¬ v 101 ∨ v 26
  c1376 : ¬ v 286 ∨ ¬ v 102 ∨ v 34
  c1377 : ¬ v 286 ∨ ¬ v 104 ∨ v 50
  c1378 : ¬ v 287 ∨ v 288 ∨ v 289 ∨ v 290 ∨ v 291 ∨ v 292

structure Input16 (v : Nat → Prop) : Prop where
  c1380 : ¬ v 288 ∨ ¬ v 59
  c1381 : ¬ v 288 ∨ ¬ v 60
  c1382 : ¬ v 288 ∨ ¬ v 61
  c1383 : ¬ v 288 ∨ ¬ v 62
  c1384 : ¬ v 288 ∨ ¬ v 63
  c1385 : ¬ v 288 ∨ ¬ v 64
  c1386 : ¬ v 288 ∨ ¬ v 65
  c1387 : ¬ v 288 ∨ ¬ v 66
  c1388 : ¬ v 288 ∨ ¬ v 57 ∨ v 5
  c1389 : ¬ v 288 ∨ ¬ v 72 ∨ v 6
  c1390 : ¬ v 288 ∨ ¬ v 73 ∨ v 19
  c1391 : ¬ v 288 ∨ ¬ v 74 ∨ v 27
  c1392 : ¬ v 288 ∨ ¬ v 75 ∨ v 35
  c1394 : ¬ v 289 ∨ v 82
  c1395 : ¬ v 289 ∨ ¬ v 61
  c1396 : ¬ v 289 ∨ ¬ v 58 ∨ v 5
  c1397 : ¬ v 289 ∨ ¬ v 78 ∨ v 6
  c1398 : ¬ v 289 ∨ ¬ v 79 ∨ v 19
  c1399 : ¬ v 289 ∨ ¬ v 80 ∨ v 27
  c1400 : ¬ v 289 ∨ ¬ v 81 ∨ v 35
  c1402 : ¬ v 290 ∨ v 89
  c1403 : ¬ v 290 ∨ ¬ v 84 ∨ v 5
  c1404 : ¬ v 290 ∨ ¬ v 85 ∨ v 6
  c1405 : ¬ v 290 ∨ ¬ v 86 ∨ v 19
  c1406 : ¬ v 290 ∨ ¬ v 87 ∨ v 27
  c1407 : ¬ v 290 ∨ ¬ v 88 ∨ v 35
  c1408 : ¬ v 290 ∨ ¬ v 90 ∨ v 51
  c1409 : ¬ v 291 ∨ v 96
  c1410 : ¬ v 291 ∨ ¬ v 91 ∨ v 5
  c1411 : ¬ v 291 ∨ ¬ v 92 ∨ v 6
  c1412 : ¬ v 291 ∨ ¬ v 93 ∨ v 19
  c1413 : ¬ v 291 ∨ ¬ v 94 ∨ v 27
  c1414 : ¬ v 291 ∨ ¬ v 95 ∨ v 35
  c1415 : ¬ v 291 ∨ ¬ v 97 ∨ v 51
  c1416 : ¬ v 292 ∨ v 103
  c1417 : ¬ v 292 ∨ ¬ v 98 ∨ v 5
  c1418 : ¬ v 292 ∨ ¬ v 99 ∨ v 6
  c1419 : ¬ v 292 ∨ ¬ v 100 ∨ v 19
  c1420 : ¬ v 292 ∨ ¬ v 101 ∨ v 27
  c1421 : ¬ v 292 ∨ ¬ v 102 ∨ v 35
  c1422 : ¬ v 292 ∨ ¬ v 104 ∨ v 51
  c1423 : ¬ v 293 ∨ v 294 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298
  c1425 : ¬ v 294 ∨ ¬ v 59
  c1426 : ¬ v 294 ∨ ¬ v 60
  c1427 : ¬ v 294 ∨ ¬ v 61
  c1428 : ¬ v 294 ∨ ¬ v 62
  c1429 : ¬ v 294 ∨ ¬ v 63
  c1430 : ¬ v 294 ∨ ¬ v 64
  c1431 : ¬ v 294 ∨ ¬ v 65
  c1432 : ¬ v 294 ∨ ¬ v 66
  c1433 : ¬ v 294 ∨ ¬ v 57 ∨ v 7
  c1434 : ¬ v 294 ∨ ¬ v 72 ∨ v 8
  c1435 : ¬ v 294 ∨ ¬ v 73 ∨ v 20
  c1436 : ¬ v 294 ∨ ¬ v 74 ∨ v 28
  c1437 : ¬ v 294 ∨ ¬ v 75 ∨ v 36
  c1439 : ¬ v 295 ∨ v 82
  c1440 : ¬ v 295 ∨ ¬ v 62
  c1441 : ¬ v 295 ∨ ¬ v 58 ∨ v 7
  c1442 : ¬ v 295 ∨ ¬ v 78 ∨ v 8
  c1443 : ¬ v 295 ∨ ¬ v 79 ∨ v 20
  c1444 : ¬ v 295 ∨ ¬ v 80 ∨ v 28
  c1445 : ¬ v 295 ∨ ¬ v 81 ∨ v 36
  c1446 : ¬ v 295 ∨ ¬ v 83 ∨ v 52
  c1447 : ¬ v 296 ∨ v 89
  c1448 : ¬ v 296 ∨ ¬ v 84 ∨ v 7
  c1449 : ¬ v 296 ∨ ¬ v 85 ∨ v 8
  c1450 : ¬ v 296 ∨ ¬ v 86 ∨ v 20
  c1451 : ¬ v 296 ∨ ¬ v 87 ∨ v 28
  c1452 : ¬ v 296 ∨ ¬ v 88 ∨ v 36
  c1453 : ¬ v 296 ∨ ¬ v 90 ∨ v 52
  c1454 : ¬ v 297 ∨ v 96
  c1455 : ¬ v 297 ∨ ¬ v 91 ∨ v 7
  c1456 : ¬ v 297 ∨ ¬ v 92 ∨ v 8
  c1457 : ¬ v 297 ∨ ¬ v 93 ∨ v 20
  c1458 : ¬ v 297 ∨ ¬ v 94 ∨ v 28
  c1459 : ¬ v 297 ∨ ¬ v 95 ∨ v 36
  c1461 : ¬ v 298 ∨ v 103
  c1462 : ¬ v 298 ∨ ¬ v 98 ∨ v 7
  c1463 : ¬ v 298 ∨ ¬ v 99 ∨ v 8
  c1464 : ¬ v 298 ∨ ¬ v 100 ∨ v 20

structure Input17 (v : Nat → Prop) : Prop where
  c1465 : ¬ v 298 ∨ ¬ v 101 ∨ v 28
  c1466 : ¬ v 298 ∨ ¬ v 102 ∨ v 36
  c1467 : ¬ v 298 ∨ ¬ v 104 ∨ v 52
  c1468 : ¬ v 299 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304
  c1470 : ¬ v 300 ∨ ¬ v 59
  c1471 : ¬ v 300 ∨ ¬ v 60
  c1472 : ¬ v 300 ∨ ¬ v 61
  c1473 : ¬ v 300 ∨ ¬ v 62
  c1474 : ¬ v 300 ∨ ¬ v 63
  c1475 : ¬ v 300 ∨ ¬ v 64
  c1476 : ¬ v 300 ∨ ¬ v 65
  c1477 : ¬ v 300 ∨ ¬ v 66
  c1478 : ¬ v 300 ∨ ¬ v 57 ∨ v 9
  c1479 : ¬ v 300 ∨ ¬ v 72 ∨ v 10
  c1480 : ¬ v 300 ∨ ¬ v 73 ∨ v 21
  c1481 : ¬ v 300 ∨ ¬ v 74 ∨ v 29
  c1482 : ¬ v 300 ∨ ¬ v 75 ∨ v 37
  c1484 : ¬ v 301 ∨ v 82
  c1485 : ¬ v 301 ∨ ¬ v 63
  c1486 : ¬ v 301 ∨ ¬ v 58 ∨ v 9
  c1487 : ¬ v 301 ∨ ¬ v 78 ∨ v 10
  c1488 : ¬ v 301 ∨ ¬ v 79 ∨ v 21
  c1489 : ¬ v 301 ∨ ¬ v 80 ∨ v 29
  c1490 : ¬ v 301 ∨ ¬ v 81 ∨ v 37
  c1492 : ¬ v 302 ∨ v 89
  c1493 : ¬ v 302 ∨ ¬ v 84 ∨ v 9
  c1494 : ¬ v 302 ∨ ¬ v 85 ∨ v 10
  c1495 : ¬ v 302 ∨ ¬ v 86 ∨ v 21
  c1496 : ¬ v 302 ∨ ¬ v 87 ∨ v 29
  c1497 : ¬ v 302 ∨ ¬ v 88 ∨ v 37
  c1498 : ¬ v 302 ∨ ¬ v 90 ∨ v 53
  c1499 : ¬ v 303 ∨ v 96
  c1500 : ¬ v 303 ∨ ¬ v 91 ∨ v 9
  c1501 : ¬ v 303 ∨ ¬ v 92 ∨ v 10
  c1502 : ¬ v 303 ∨ ¬ v 93 ∨ v 21
  c1503 : ¬ v 303 ∨ ¬ v 94 ∨ v 29
  c1504 : ¬ v 303 ∨ ¬ v 95 ∨ v 37
  c1505 : ¬ v 303 ∨ ¬ v 97 ∨ v 53
  c1506 : ¬ v 304 ∨ v 103
  c1507 : ¬ v 304 ∨ ¬ v 98 ∨ v 9
  c1508 : ¬ v 304 ∨ ¬ v 99 ∨ v 10
  c1509 : ¬ v 304 ∨ ¬ v 100 ∨ v 21
  c1510 : ¬ v 304 ∨ ¬ v 101 ∨ v 29
  c1511 : ¬ v 304 ∨ ¬ v 102 ∨ v 37
  c1513 : ¬ v 305 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309 ∨ v 310
  c1515 : ¬ v 306 ∨ ¬ v 59
  c1516 : ¬ v 306 ∨ ¬ v 60
  c1517 : ¬ v 306 ∨ ¬ v 61
  c1518 : ¬ v 306 ∨ ¬ v 62
  c1519 : ¬ v 306 ∨ ¬ v 63
  c1520 : ¬ v 306 ∨ ¬ v 64
  c1521 : ¬ v 306 ∨ ¬ v 65
  c1522 : ¬ v 306 ∨ ¬ v 66
  c1526 : ¬ v 306 ∨ ¬ v 74 ∨ v 30
  c1527 : ¬ v 306 ∨ ¬ v 75 ∨ v 38
  c1529 : ¬ v 307 ∨ v 82
  c1530 : ¬ v 307 ∨ ¬ v 64
  c1531 : ¬ v 307 ∨ ¬ v 58 ∨ v 11
  c1532 : ¬ v 307 ∨ ¬ v 78 ∨ v 12
  c1533 : ¬ v 307 ∨ ¬ v 79 ∨ v 22
  c1534 : ¬ v 307 ∨ ¬ v 80 ∨ v 30
  c1535 : ¬ v 307 ∨ ¬ v 81 ∨ v 38
  c1538 : ¬ v 308
  c1545 : ¬ v 309 ∨ v 96
  c1546 : ¬ v 309 ∨ ¬ v 91 ∨ v 11
  c1547 : ¬ v 309 ∨ ¬ v 92 ∨ v 12
  c1548 : ¬ v 309 ∨ ¬ v 93 ∨ v 22
  c1549 : ¬ v 309 ∨ ¬ v 94 ∨ v 30
  c1550 : ¬ v 309 ∨ ¬ v 95 ∨ v 38
  c1551 : ¬ v 309 ∨ ¬ v 97 ∨ v 54
  c1552 : ¬ v 310 ∨ v 103
  c1553 : ¬ v 310 ∨ ¬ v 98 ∨ v 11
  c1554 : ¬ v 310 ∨ ¬ v 99 ∨ v 12
  c1555 : ¬ v 310 ∨ ¬ v 100 ∨ v 22
  c1556 : ¬ v 310 ∨ ¬ v 101 ∨ v 30
  c1557 : ¬ v 310 ∨ ¬ v 102 ∨ v 38
  c1559 : ¬ v 311 ∨ v 312 ∨ v 313 ∨ v 314 ∨ v 315 ∨ v 316
  c1561 : ¬ v 312 ∨ ¬ v 59
  c1562 : ¬ v 312 ∨ ¬ v 60
  c1563 : ¬ v 312 ∨ ¬ v 61

structure Input18 (v : Nat → Prop) : Prop where
  c1564 : ¬ v 312 ∨ ¬ v 62
  c1565 : ¬ v 312 ∨ ¬ v 63
  c1566 : ¬ v 312 ∨ ¬ v 64
  c1567 : ¬ v 312 ∨ ¬ v 65
  c1568 : ¬ v 312 ∨ ¬ v 66
  c1569 : ¬ v 312 ∨ ¬ v 57 ∨ v 13
  c1570 : ¬ v 312 ∨ ¬ v 72 ∨ v 14
  c1571 : ¬ v 312 ∨ ¬ v 73 ∨ v 23
  c1572 : ¬ v 312 ∨ ¬ v 74 ∨ v 31
  c1573 : ¬ v 312 ∨ ¬ v 75 ∨ v 39
  c1575 : ¬ v 313 ∨ v 82
  c1576 : ¬ v 313 ∨ ¬ v 65
  c1577 : ¬ v 313 ∨ ¬ v 58 ∨ v 13
  c1578 : ¬ v 313 ∨ ¬ v 78 ∨ v 14
  c1579 : ¬ v 313 ∨ ¬ v 79 ∨ v 23
  c1580 : ¬ v 313 ∨ ¬ v 80 ∨ v 31
  c1581 : ¬ v 313 ∨ ¬ v 81 ∨ v 39
  c1583 : ¬ v 314 ∨ v 89
  c1584 : ¬ v 314 ∨ ¬ v 84 ∨ v 13
  c1585 : ¬ v 314 ∨ ¬ v 85 ∨ v 14
  c1586 : ¬ v 314 ∨ ¬ v 86 ∨ v 23
  c1587 : ¬ v 314 ∨ ¬ v 87 ∨ v 31
  c1588 : ¬ v 314 ∨ ¬ v 88 ∨ v 39
  c1589 : ¬ v 314 ∨ ¬ v 90 ∨ v 55
  c1591 : ¬ v 315
  c1598 : ¬ v 316 ∨ v 103
  c1599 : ¬ v 316 ∨ ¬ v 98 ∨ v 13
  c1600 : ¬ v 316 ∨ ¬ v 99 ∨ v 14
  c1601 : ¬ v 316 ∨ ¬ v 100 ∨ v 23
  c1602 : ¬ v 316 ∨ ¬ v 101 ∨ v 31
  c1603 : ¬ v 316 ∨ ¬ v 102 ∨ v 39
  c1604 : ¬ v 316 ∨ ¬ v 104 ∨ v 55
  c1605 : ¬ v 317 ∨ v 318 ∨ v 319 ∨ v 320 ∨ v 321 ∨ v 322
  c1607 : ¬ v 318 ∨ ¬ v 59
  c1608 : ¬ v 318 ∨ ¬ v 60
  c1609 : ¬ v 318 ∨ ¬ v 61
  c1610 : ¬ v 318 ∨ ¬ v 62
  c1611 : ¬ v 318 ∨ ¬ v 63
  c1612 : ¬ v 318 ∨ ¬ v 64
  c1613 : ¬ v 318 ∨ ¬ v 65
  c1614 : ¬ v 318 ∨ ¬ v 66
  c1616 : ¬ v 318 ∨ ¬ v 72 ∨ v 16
  c1617 : ¬ v 318 ∨ ¬ v 73 ∨ v 24
  c1618 : ¬ v 318 ∨ ¬ v 74 ∨ v 32
  c1619 : ¬ v 318 ∨ ¬ v 75 ∨ v 40
  c1621 : ¬ v 319 ∨ v 82
  c1622 : ¬ v 319 ∨ ¬ v 66
  c1623 : ¬ v 319 ∨ ¬ v 58 ∨ v 15
  c1624 : ¬ v 319 ∨ ¬ v 78 ∨ v 16
  c1625 : ¬ v 319 ∨ ¬ v 79 ∨ v 24
  c1626 : ¬ v 319 ∨ ¬ v 80 ∨ v 32
  c1627 : ¬ v 319 ∨ ¬ v 81 ∨ v 40
  c1629 : ¬ v 320 ∨ v 89
  c1630 : ¬ v 320 ∨ ¬ v 84 ∨ v 15
  c1631 : ¬ v 320 ∨ ¬ v 85 ∨ v 16
  c1632 : ¬ v 320 ∨ ¬ v 86 ∨ v 24
  c1633 : ¬ v 320 ∨ ¬ v 87 ∨ v 32
  c1634 : ¬ v 320 ∨ ¬ v 88 ∨ v 40
  c1635 : ¬ v 320 ∨ ¬ v 90 ∨ v 56
  c1636 : ¬ v 321 ∨ v 96
  c1637 : ¬ v 321 ∨ ¬ v 91 ∨ v 15
  c1638 : ¬ v 321 ∨ ¬ v 92 ∨ v 16
  c1639 : ¬ v 321 ∨ ¬ v 93 ∨ v 24
  c1640 : ¬ v 321 ∨ ¬ v 94 ∨ v 32
  c1641 : ¬ v 321 ∨ ¬ v 95 ∨ v 40
  c1642 : ¬ v 321 ∨ ¬ v 97 ∨ v 56
  c1644 : ¬ v 322
  c1651 : v 77 ∨ v 83
  c1652 : v 77 ∨ ¬ v 59
  c1653 : v 77 ∨ ¬ v 60
  c1654 : v 77 ∨ ¬ v 61
  c1655 : v 77 ∨ ¬ v 62
  c1656 : v 77 ∨ ¬ v 63
  c1657 : v 77 ∨ ¬ v 64
  c1658 : v 77 ∨ ¬ v 65
  c1659 : v 77 ∨ ¬ v 66
  c1660 : ¬ v 323 ∨ v 324 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328
  c1661 : ¬ v 324 ∨ v 77
  c1662 : ¬ v 324 ∨ ¬ v 59
  c1663 : ¬ v 324 ∨ ¬ v 60

structure Input19 (v : Nat → Prop) : Prop where
  c1664 : ¬ v 324 ∨ ¬ v 61
  c1665 : ¬ v 324 ∨ ¬ v 62
  c1666 : ¬ v 324 ∨ ¬ v 63
  c1667 : ¬ v 324 ∨ ¬ v 64
  c1668 : ¬ v 324 ∨ ¬ v 65
  c1670 : ¬ v 324 ∨ ¬ v 57 ∨ v 1
  c1671 : ¬ v 324 ∨ ¬ v 72 ∨ v 3
  c1672 : ¬ v 324 ∨ ¬ v 73 ∨ v 17
  c1673 : ¬ v 324 ∨ ¬ v 74 ∨ v 25
  c1674 : ¬ v 324 ∨ ¬ v 75 ∨ v 33
  c1675 : ¬ v 324 ∨ ¬ v 76 ∨ v 41
  c1676 : ¬ v 325 ∨ v 83
  c1677 : ¬ v 325 ∨ ¬ v 59
  c1678 : ¬ v 325 ∨ ¬ v 58 ∨ v 1
  c1679 : ¬ v 325 ∨ ¬ v 78 ∨ v 3
  c1680 : ¬ v 325 ∨ ¬ v 79 ∨ v 17
  c1681 : ¬ v 325 ∨ ¬ v 80 ∨ v 25
  c1682 : ¬ v 325 ∨ ¬ v 81 ∨ v 33
  c1684 : ¬ v 326 ∨ v 90
  c1685 : ¬ v 326 ∨ ¬ v 84 ∨ v 1
  c1686 : ¬ v 326 ∨ ¬ v 85 ∨ v 3
  c1687 : ¬ v 326 ∨ ¬ v 86 ∨ v 17
  c1688 : ¬ v 326 ∨ ¬ v 87 ∨ v 25
  c1689 : ¬ v 326 ∨ ¬ v 88 ∨ v 33
  c1690 : ¬ v 326 ∨ ¬ v 89 ∨ v 41
  c1691 : ¬ v 327 ∨ v 97
  c1692 : ¬ v 327 ∨ ¬ v 91 ∨ v 1
  c1693 : ¬ v 327 ∨ ¬ v 92 ∨ v 3
  c1694 : ¬ v 327 ∨ ¬ v 93 ∨ v 17
  c1695 : ¬ v 327 ∨ ¬ v 94 ∨ v 25
  c1696 : ¬ v 327 ∨ ¬ v 95 ∨ v 33
  c1697 : ¬ v 327 ∨ ¬ v 96 ∨ v 41
  c1698 : ¬ v 328 ∨ v 104
  c1699 : ¬ v 328 ∨ ¬ v 98 ∨ v 1
  c1700 : ¬ v 328 ∨ ¬ v 99 ∨ v 3
  c1701 : ¬ v 328 ∨ ¬ v 100 ∨ v 17
  c1702 : ¬ v 328 ∨ ¬ v 101 ∨ v 25
  c1703 : ¬ v 328 ∨ ¬ v 102 ∨ v 33
  c1704 : ¬ v 328 ∨ ¬ v 103 ∨ v 41
  c1705 : ¬ v 329 ∨ v 330 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334
  c1707 : ¬ v 330 ∨ ¬ v 59
  c1708 : ¬ v 330 ∨ ¬ v 60
  c1709 : ¬ v 330 ∨ ¬ v 61
  c1710 : ¬ v 330 ∨ ¬ v 62
  c1711 : ¬ v 330 ∨ ¬ v 63
  c1712 : ¬ v 330 ∨ ¬ v 64
  c1713 : ¬ v 330 ∨ ¬ v 65
  c1714 : ¬ v 330 ∨ ¬ v 66
  c1715 : ¬ v 330 ∨ ¬ v 57 ∨ v 2
  c1716 : ¬ v 330 ∨ ¬ v 72 ∨ v 4
  c1717 : ¬ v 330 ∨ ¬ v 73 ∨ v 18
  c1718 : ¬ v 330 ∨ ¬ v 74 ∨ v 26
  c1719 : ¬ v 330 ∨ ¬ v 75 ∨ v 34
  c1721 : ¬ v 331 ∨ v 83
  c1722 : ¬ v 331 ∨ ¬ v 60
  c1723 : ¬ v 331 ∨ ¬ v 58 ∨ v 2
  c1724 : ¬ v 331 ∨ ¬ v 78 ∨ v 4
  c1725 : ¬ v 331 ∨ ¬ v 79 ∨ v 18
  c1726 : ¬ v 331 ∨ ¬ v 80 ∨ v 26
  c1727 : ¬ v 331 ∨ ¬ v 81 ∨ v 34
  c1729 : ¬ v 332 ∨ v 90
  c1730 : ¬ v 332 ∨ ¬ v 84 ∨ v 2
  c1731 : ¬ v 332 ∨ ¬ v 85 ∨ v 4
  c1732 : ¬ v 332 ∨ ¬ v 86 ∨ v 18
  c1733 : ¬ v 332 ∨ ¬ v 87 ∨ v 26
  c1734 : ¬ v 332 ∨ ¬ v 88 ∨ v 34
  c1736 : ¬ v 333 ∨ v 97
  c1738 : ¬ v 333 ∨ ¬ v 92 ∨ v 4
  c1739 : ¬ v 333 ∨ ¬ v 93 ∨ v 18
  c1740 : ¬ v 333 ∨ ¬ v 94 ∨ v 26
  c1741 : ¬ v 333 ∨ ¬ v 95 ∨ v 34
  c1742 : ¬ v 333 ∨ ¬ v 96 ∨ v 42
  c1743 : ¬ v 334 ∨ v 104
  c1744 : ¬ v 334 ∨ ¬ v 98 ∨ v 2
  c1745 : ¬ v 334 ∨ ¬ v 99 ∨ v 4
  c1746 : ¬ v 334 ∨ ¬ v 100 ∨ v 18
  c1747 : ¬ v 334 ∨ ¬ v 101 ∨ v 26
  c1748 : ¬ v 334 ∨ ¬ v 102 ∨ v 34
  c1749 : ¬ v 334 ∨ ¬ v 103 ∨ v 42
  c1750 : ¬ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339 ∨ v 340

structure Input20 (v : Nat → Prop) : Prop where
  c1751 : ¬ v 336 ∨ v 77
  c1752 : ¬ v 336 ∨ ¬ v 59
  c1753 : ¬ v 336 ∨ ¬ v 60
  c1754 : ¬ v 336 ∨ ¬ v 61
  c1755 : ¬ v 336 ∨ ¬ v 62
  c1756 : ¬ v 336 ∨ ¬ v 63
  c1757 : ¬ v 336 ∨ ¬ v 64
  c1758 : ¬ v 336 ∨ ¬ v 65
  c1759 : ¬ v 336 ∨ ¬ v 66
  c1760 : ¬ v 336 ∨ ¬ v 57 ∨ v 5
  c1761 : ¬ v 336 ∨ ¬ v 72 ∨ v 6
  c1762 : ¬ v 336 ∨ ¬ v 73 ∨ v 19
  c1763 : ¬ v 336 ∨ ¬ v 74 ∨ v 27
  c1764 : ¬ v 336 ∨ ¬ v 75 ∨ v 35
  c1766 : ¬ v 337 ∨ v 83
  c1767 : ¬ v 337 ∨ ¬ v 61
  c1768 : ¬ v 337 ∨ ¬ v 58 ∨ v 5
  c1769 : ¬ v 337 ∨ ¬ v 78 ∨ v 6
  c1770 : ¬ v 337 ∨ ¬ v 79 ∨ v 19
  c1771 : ¬ v 337 ∨ ¬ v 80 ∨ v 27
  c1772 : ¬ v 337 ∨ ¬ v 81 ∨ v 35
  c1774 : ¬ v 338 ∨ v 90
  c1775 : ¬ v 338 ∨ ¬ v 84 ∨ v 5
  c1776 : ¬ v 338 ∨ ¬ v 85 ∨ v 6
  c1777 : ¬ v 338 ∨ ¬ v 86 ∨ v 19
  c1778 : ¬ v 338 ∨ ¬ v 87 ∨ v 27
  c1779 : ¬ v 338 ∨ ¬ v 88 ∨ v 35
  c1780 : ¬ v 338 ∨ ¬ v 89 ∨ v 43
  c1781 : ¬ v 339 ∨ v 97
  c1782 : ¬ v 339 ∨ ¬ v 91 ∨ v 5
  c1783 : ¬ v 339 ∨ ¬ v 92 ∨ v 6
  c1784 : ¬ v 339 ∨ ¬ v 93 ∨ v 19
  c1785 : ¬ v 339 ∨ ¬ v 94 ∨ v 27
  c1786 : ¬ v 339 ∨ ¬ v 95 ∨ v 35
  c1787 : ¬ v 339 ∨ ¬ v 96 ∨ v 43
  c1788 : ¬ v 340 ∨ v 104
  c1789 : ¬ v 340 ∨ ¬ v 98 ∨ v 5
  c1790 : ¬ v 340 ∨ ¬ v 99 ∨ v 6
  c1791 : ¬ v 340 ∨ ¬ v 100 ∨ v 19
  c1792 : ¬ v 340 ∨ ¬ v 101 ∨ v 27
  c1793 : ¬ v 340 ∨ ¬ v 102 ∨ v 35
  c1794 : ¬ v 340 ∨ ¬ v 103 ∨ v 43
  c1795 : ¬ v 341 ∨ v 342 ∨ v 343 ∨ v 344 ∨ v 345 ∨ v 346
  c1797 : ¬ v 342 ∨ ¬ v 59
  c1798 : ¬ v 342 ∨ ¬ v 60
  c1799 : ¬ v 342 ∨ ¬ v 61
  c1800 : ¬ v 342 ∨ ¬ v 62
  c1801 : ¬ v 342 ∨ ¬ v 63
  c1802 : ¬ v 342 ∨ ¬ v 64
  c1803 : ¬ v 342 ∨ ¬ v 65
  c1804 : ¬ v 342 ∨ ¬ v 66
  c1805 : ¬ v 342 ∨ ¬ v 57 ∨ v 7
  c1806 : ¬ v 342 ∨ ¬ v 72 ∨ v 8
  c1807 : ¬ v 342 ∨ ¬ v 73 ∨ v 20
  c1808 : ¬ v 342 ∨ ¬ v 74 ∨ v 28
  c1809 : ¬ v 342 ∨ ¬ v 75 ∨ v 36
  c1811 : ¬ v 343 ∨ v 83
  c1812 : ¬ v 343 ∨ ¬ v 62
  c1813 : ¬ v 343 ∨ ¬ v 58 ∨ v 7
  c1814 : ¬ v 343 ∨ ¬ v 78 ∨ v 8
  c1815 : ¬ v 343 ∨ ¬ v 79 ∨ v 20
  c1816 : ¬ v 343 ∨ ¬ v 80 ∨ v 28
  c1817 : ¬ v 343 ∨ ¬ v 81 ∨ v 36
  c1818 : ¬ v 343 ∨ ¬ v 82 ∨ v 44
  c1819 : ¬ v 344 ∨ v 90
  c1820 : ¬ v 344 ∨ ¬ v 84 ∨ v 7
  c1821 : ¬ v 344 ∨ ¬ v 85 ∨ v 8
  c1822 : ¬ v 344 ∨ ¬ v 86 ∨ v 20
  c1823 : ¬ v 344 ∨ ¬ v 87 ∨ v 28
  c1824 : ¬ v 344 ∨ ¬ v 88 ∨ v 36
  c1825 : ¬ v 344 ∨ ¬ v 89 ∨ v 44
  c1826 : ¬ v 345 ∨ v 97
  c1827 : ¬ v 345 ∨ ¬ v 91 ∨ v 7
  c1828 : ¬ v 345 ∨ ¬ v 92 ∨ v 8
  c1829 : ¬ v 345 ∨ ¬ v 93 ∨ v 20
  c1830 : ¬ v 345 ∨ ¬ v 94 ∨ v 28
  c1831 : ¬ v 345 ∨ ¬ v 95 ∨ v 36
  c1832 : ¬ v 345 ∨ ¬ v 96 ∨ v 44
  c1833 : ¬ v 346 ∨ v 104
  c1834 : ¬ v 346 ∨ ¬ v 98 ∨ v 7

structure Input21 (v : Nat → Prop) : Prop where
  c1835 : ¬ v 346 ∨ ¬ v 99 ∨ v 8
  c1836 : ¬ v 346 ∨ ¬ v 100 ∨ v 20
  c1837 : ¬ v 346 ∨ ¬ v 101 ∨ v 28
  c1838 : ¬ v 346 ∨ ¬ v 102 ∨ v 36
  c1840 : ¬ v 347 ∨ v 348 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352
  c1842 : ¬ v 348 ∨ ¬ v 59
  c1843 : ¬ v 348 ∨ ¬ v 60
  c1844 : ¬ v 348 ∨ ¬ v 61
  c1845 : ¬ v 348 ∨ ¬ v 62
  c1846 : ¬ v 348 ∨ ¬ v 63
  c1847 : ¬ v 348 ∨ ¬ v 64
  c1848 : ¬ v 348 ∨ ¬ v 65
  c1849 : ¬ v 348 ∨ ¬ v 66
  c1850 : ¬ v 348 ∨ ¬ v 57 ∨ v 9
  c1851 : ¬ v 348 ∨ ¬ v 72 ∨ v 10
  c1852 : ¬ v 348 ∨ ¬ v 73 ∨ v 21
  c1853 : ¬ v 348 ∨ ¬ v 74 ∨ v 29
  c1854 : ¬ v 348 ∨ ¬ v 75 ∨ v 37
  c1855 : ¬ v 348 ∨ ¬ v 76 ∨ v 45
  c1856 : ¬ v 349 ∨ v 83
  c1857 : ¬ v 349 ∨ ¬ v 63
  c1858 : ¬ v 349 ∨ ¬ v 58 ∨ v 9
  c1859 : ¬ v 349 ∨ ¬ v 78 ∨ v 10
  c1860 : ¬ v 349 ∨ ¬ v 79 ∨ v 21
  c1861 : ¬ v 349 ∨ ¬ v 80 ∨ v 29
  c1862 : ¬ v 349 ∨ ¬ v 81 ∨ v 37
  c1863 : ¬ v 349 ∨ ¬ v 82 ∨ v 45
  c1864 : ¬ v 350 ∨ v 90
  c1865 : ¬ v 350 ∨ ¬ v 84 ∨ v 9
  c1866 : ¬ v 350 ∨ ¬ v 85 ∨ v 10
  c1867 : ¬ v 350 ∨ ¬ v 86 ∨ v 21
  c1868 : ¬ v 350 ∨ ¬ v 87 ∨ v 29
  c1869 : ¬ v 350 ∨ ¬ v 88 ∨ v 37
  c1870 : ¬ v 350 ∨ ¬ v 89 ∨ v 45
  c1871 : ¬ v 351 ∨ v 97
  c1872 : ¬ v 351 ∨ ¬ v 91 ∨ v 9
  c1873 : ¬ v 351 ∨ ¬ v 92 ∨ v 10
  c1874 : ¬ v 351 ∨ ¬ v 93 ∨ v 21
  c1875 : ¬ v 351 ∨ ¬ v 94 ∨ v 29
  c1876 : ¬ v 351 ∨ ¬ v 95 ∨ v 37
  c1877 : ¬ v 351 ∨ ¬ v 96 ∨ v 45
  c1878 : ¬ v 352 ∨ v 104
  c1879 : ¬ v 352 ∨ ¬ v 98 ∨ v 9
  c1880 : ¬ v 352 ∨ ¬ v 99 ∨ v 10
  c1881 : ¬ v 352 ∨ ¬ v 100 ∨ v 21
  c1882 : ¬ v 352 ∨ ¬ v 101 ∨ v 29
  c1883 : ¬ v 352 ∨ ¬ v 102 ∨ v 37
  c1885 : ¬ v 353 ∨ v 354 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358
  c1887 : ¬ v 354 ∨ ¬ v 59
  c1888 : ¬ v 354 ∨ ¬ v 60
  c1889 : ¬ v 354 ∨ ¬ v 61
  c1890 : ¬ v 354 ∨ ¬ v 62
  c1891 : ¬ v 354 ∨ ¬ v 63
  c1892 : ¬ v 354 ∨ ¬ v 64
  c1893 : ¬ v 354 ∨ ¬ v 65
  c1894 : ¬ v 354 ∨ ¬ v 66
  c1895 : ¬ v 354 ∨ ¬ v 57 ∨ v 11
  c1896 : ¬ v 354 ∨ ¬ v 72 ∨ v 12
  c1897 : ¬ v 354 ∨ ¬ v 73 ∨ v 22
  c1898 : ¬ v 354 ∨ ¬ v 74 ∨ v 30
  c1899 : ¬ v 354 ∨ ¬ v 75 ∨ v 38
  c1901 : ¬ v 355 ∨ v 83
  c1902 : ¬ v 355 ∨ ¬ v 64
  c1903 : ¬ v 355 ∨ ¬ v 58 ∨ v 11
  c1904 : ¬ v 355 ∨ ¬ v 78 ∨ v 12
  c1905 : ¬ v 355 ∨ ¬ v 79 ∨ v 22
  c1906 : ¬ v 355 ∨ ¬ v 80 ∨ v 30
  c1907 : ¬ v 355 ∨ ¬ v 81 ∨ v 38
  c1910 : ¬ v 356
  c1917 : ¬ v 357 ∨ v 97
  c1918 : ¬ v 357 ∨ ¬ v 91 ∨ v 11
  c1919 : ¬ v 357 ∨ ¬ v 92 ∨ v 12
  c1920 : ¬ v 357 ∨ ¬ v 93 ∨ v 22
  c1921 : ¬ v 357 ∨ ¬ v 94 ∨ v 30
  c1922 : ¬ v 357 ∨ ¬ v 95 ∨ v 38
  c1924 : ¬ v 358 ∨ v 104
  c1925 : ¬ v 358 ∨ ¬ v 98 ∨ v 11
  c1926 : ¬ v 358 ∨ ¬ v 99 ∨ v 12
  c1927 : ¬ v 358 ∨ ¬ v 100 ∨ v 22
  c1928 : ¬ v 358 ∨ ¬ v 101 ∨ v 30

structure Input22 (v : Nat → Prop) : Prop where
  c1929 : ¬ v 358 ∨ ¬ v 102 ∨ v 38
  c1930 : ¬ v 358 ∨ ¬ v 103 ∨ v 46
  c1931 : ¬ v 359 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c1933 : ¬ v 360 ∨ ¬ v 59
  c1934 : ¬ v 360 ∨ ¬ v 60
  c1935 : ¬ v 360 ∨ ¬ v 61
  c1936 : ¬ v 360 ∨ ¬ v 62
  c1937 : ¬ v 360 ∨ ¬ v 63
  c1938 : ¬ v 360 ∨ ¬ v 64
  c1939 : ¬ v 360 ∨ ¬ v 65
  c1940 : ¬ v 360 ∨ ¬ v 66
  c1941 : ¬ v 360 ∨ ¬ v 57 ∨ v 13
  c1942 : ¬ v 360 ∨ ¬ v 72 ∨ v 14
  c1943 : ¬ v 360 ∨ ¬ v 73 ∨ v 23
  c1944 : ¬ v 360 ∨ ¬ v 74 ∨ v 31
  c1945 : ¬ v 360 ∨ ¬ v 75 ∨ v 39
  c1947 : ¬ v 361 ∨ v 83
  c1948 : ¬ v 361 ∨ ¬ v 65
  c1949 : ¬ v 361 ∨ ¬ v 58 ∨ v 13
  c1950 : ¬ v 361 ∨ ¬ v 78 ∨ v 14
  c1951 : ¬ v 361 ∨ ¬ v 79 ∨ v 23
  c1952 : ¬ v 361 ∨ ¬ v 80 ∨ v 31
  c1953 : ¬ v 361 ∨ ¬ v 81 ∨ v 39
  c1955 : ¬ v 362 ∨ v 90
  c1956 : ¬ v 362 ∨ ¬ v 84 ∨ v 13
  c1957 : ¬ v 362 ∨ ¬ v 85 ∨ v 14
  c1958 : ¬ v 362 ∨ ¬ v 86 ∨ v 23
  c1959 : ¬ v 362 ∨ ¬ v 87 ∨ v 31
  c1960 : ¬ v 362 ∨ ¬ v 88 ∨ v 39
  c1961 : ¬ v 362 ∨ ¬ v 89 ∨ v 47
  c1963 : ¬ v 363
  c1970 : ¬ v 364 ∨ v 104
  c1971 : ¬ v 364 ∨ ¬ v 98 ∨ v 13
  c1972 : ¬ v 364 ∨ ¬ v 99 ∨ v 14
  c1973 : ¬ v 364 ∨ ¬ v 100 ∨ v 23
  c1974 : ¬ v 364 ∨ ¬ v 101 ∨ v 31
  c1975 : ¬ v 364 ∨ ¬ v 102 ∨ v 39
  c1976 : ¬ v 364 ∨ ¬ v 103 ∨ v 47
  c1977 : ¬ v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369 ∨ v 370
  c1979 : ¬ v 366 ∨ ¬ v 59
  c1980 : ¬ v 366 ∨ ¬ v 60
  c1981 : ¬ v 366 ∨ ¬ v 61
  c1982 : ¬ v 366 ∨ ¬ v 62
  c1983 : ¬ v 366 ∨ ¬ v 63
  c1984 : ¬ v 366 ∨ ¬ v 64
  c1985 : ¬ v 366 ∨ ¬ v 65
  c1986 : ¬ v 366 ∨ ¬ v 66
  c1988 : ¬ v 366 ∨ ¬ v 72 ∨ v 16
  c1989 : ¬ v 366 ∨ ¬ v 73 ∨ v 24
  c1990 : ¬ v 366 ∨ ¬ v 74 ∨ v 32
  c1991 : ¬ v 366 ∨ ¬ v 75 ∨ v 40
  c1993 : ¬ v 367 ∨ v 83
  c1994 : ¬ v 367 ∨ ¬ v 66
  c1995 : ¬ v 367 ∨ ¬ v 58 ∨ v 15
  c1996 : ¬ v 367 ∨ ¬ v 78 ∨ v 16
  c1997 : ¬ v 367 ∨ ¬ v 79 ∨ v 24
  c1998 : ¬ v 367 ∨ ¬ v 80 ∨ v 32
  c1999 : ¬ v 367 ∨ ¬ v 81 ∨ v 40
  c2001 : ¬ v 368 ∨ v 90
  c2002 : ¬ v 368 ∨ ¬ v 84 ∨ v 15
  c2003 : ¬ v 368 ∨ ¬ v 85 ∨ v 16
  c2004 : ¬ v 368 ∨ ¬ v 86 ∨ v 24
  c2005 : ¬ v 368 ∨ ¬ v 87 ∨ v 32
  c2006 : ¬ v 368 ∨ ¬ v 88 ∨ v 40
  c2008 : ¬ v 369 ∨ v 97
  c2009 : ¬ v 369 ∨ ¬ v 91 ∨ v 15
  c2010 : ¬ v 369 ∨ ¬ v 92 ∨ v 16
  c2011 : ¬ v 369 ∨ ¬ v 93 ∨ v 24
  c2012 : ¬ v 369 ∨ ¬ v 94 ∨ v 32
  c2013 : ¬ v 369 ∨ ¬ v 95 ∨ v 40
  c2014 : ¬ v 369 ∨ ¬ v 96 ∨ v 48
  c2016 : ¬ v 370
  c2023 : v 371 ∨ v 59
  c2024 : v 371 ∨ ¬ v 58
  c2025 : v 371 ∨ ¬ v 78
  c2026 : v 371 ∨ ¬ v 79
  c2027 : v 371 ∨ ¬ v 80
  c2028 : v 371 ∨ ¬ v 81
  c2029 : v 371 ∨ ¬ v 82
  c2030 : v 371 ∨ ¬ v 83

structure Input23 (v : Nat → Prop) : Prop where
  c2031 : v 372 ∨ v 373 ∨ v 374 ∨ v 375
  c2032 : ¬ v 372 ∨ v 371
  c2033 : ¬ v 372 ∨ ¬ v 58
  c2034 : ¬ v 372 ∨ ¬ v 78
  c2035 : ¬ v 372 ∨ ¬ v 79
  c2036 : ¬ v 372 ∨ ¬ v 80
  c2037 : ¬ v 372 ∨ ¬ v 81
  c2038 : ¬ v 372 ∨ ¬ v 82
  c2039 : ¬ v 372 ∨ ¬ v 83
  c2040 : ¬ v 372 ∨ ¬ v 376 ∨ v 2
  c2041 : ¬ v 372 ∨ ¬ v 377 ∨ v 5
  c2042 : ¬ v 372 ∨ ¬ v 378 ∨ v 7
  c2043 : ¬ v 372 ∨ ¬ v 379 ∨ v 9
  c2044 : ¬ v 372 ∨ ¬ v 380 ∨ v 11
  c2045 : ¬ v 372 ∨ ¬ v 381 ∨ v 13
  c2046 : ¬ v 372 ∨ ¬ v 382 ∨ v 15
  c2047 : ¬ v 373 ∨ v 59
  c2048 : ¬ v 373 ∨ ¬ v 58
  c2049 : ¬ v 373 ∨ ¬ v 60 ∨ v 2
  c2050 : ¬ v 373 ∨ ¬ v 61 ∨ v 5
  c2051 : ¬ v 373 ∨ ¬ v 62 ∨ v 7
  c2052 : ¬ v 373 ∨ ¬ v 63 ∨ v 9
  c2053 : ¬ v 373 ∨ ¬ v 64 ∨ v 11
  c2054 : ¬ v 373 ∨ ¬ v 65 ∨ v 13
  c2055 : ¬ v 373 ∨ ¬ v 66 ∨ v 15
  c2056 : ¬ v 374 ∨ v 275
  c2057 : ¬ v 374 ∨ ¬ v 281 ∨ v 2
  c2058 : ¬ v 374 ∨ ¬ v 287 ∨ v 5
  c2059 : ¬ v 374 ∨ ¬ v 293 ∨ v 7
  c2060 : ¬ v 374 ∨ ¬ v 299 ∨ v 9
  c2061 : ¬ v 374 ∨ ¬ v 305 ∨ v 11
  c2062 : ¬ v 374 ∨ ¬ v 311 ∨ v 13
  c2063 : ¬ v 374 ∨ ¬ v 317 ∨ v 15
  c2064 : ¬ v 375 ∨ v 323
  c2065 : ¬ v 375 ∨ ¬ v 329 ∨ v 2
  c2066 : ¬ v 375 ∨ ¬ v 335 ∨ v 5
  c2067 : ¬ v 375 ∨ ¬ v 341 ∨ v 7
  c2068 : ¬ v 375 ∨ ¬ v 347 ∨ v 9
  c2069 : ¬ v 375 ∨ ¬ v 353 ∨ v 11
  c2070 : ¬ v 375 ∨ ¬ v 359 ∨ v 13
  c2071 : ¬ v 375 ∨ ¬ v 365 ∨ v 15
  c2072 : ¬ v 383 ∨ v 371
  c2073 : ¬ v 383 ∨ ¬ v 376
  c2074 : ¬ v 384 ∨ v 59
  c2075 : ¬ v 384 ∨ ¬ v 60
  c2076 : ¬ v 385 ∨ v 275
  c2077 : ¬ v 385 ∨ ¬ v 281
  c2078 : ¬ v 385 ∨ v 42
  c2079 : ¬ v 386 ∨ v 323
  c2080 : ¬ v 386 ∨ ¬ v 329
  c2081 : ¬ v 386 ∨ v 50
  c2082 : v 2 ∨ v 383 ∨ v 384 ∨ v 385 ∨ v 386
  c2083 : ¬ v 387 ∨ v 371
  c2084 : ¬ v 387 ∨ ¬ v 377
  c2085 : ¬ v 388 ∨ v 59
  c2086 : ¬ v 388 ∨ ¬ v 61
  c2087 : ¬ v 389 ∨ v 275
  c2088 : ¬ v 389 ∨ ¬ v 287
  c2089 : ¬ v 389 ∨ v 43
  c2090 : ¬ v 390 ∨ v 323
  c2091 : ¬ v 390 ∨ ¬ v 335
  c2092 : ¬ v 390 ∨ v 51
  c2093 : v 5 ∨ v 387 ∨ v 388 ∨ v 389 ∨ v 390
  c2094 : ¬ v 391 ∨ v 371
  c2095 : ¬ v 391 ∨ ¬ v 378
  c2096 : ¬ v 392 ∨ v 59
  c2097 : ¬ v 392 ∨ ¬ v 62
  c2098 : ¬ v 393 ∨ v 275
  c2099 : ¬ v 393 ∨ ¬ v 293
  c2100 : ¬ v 393 ∨ v 44
  c2101 : ¬ v 394 ∨ v 323
  c2102 : ¬ v 394 ∨ ¬ v 341
  c2103 : ¬ v 394 ∨ v 52
  c2104 : v 7 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394
  c2105 : ¬ v 395 ∨ v 371
  c2106 : ¬ v 395 ∨ ¬ v 379
  c2107 : ¬ v 396 ∨ v 59
  c2108 : ¬ v 396 ∨ ¬ v 63
  c2109 : ¬ v 397 ∨ v 275
  c2110 : ¬ v 397 ∨ ¬ v 299

structure Input24 (v : Nat → Prop) : Prop where
  c2111 : ¬ v 397 ∨ v 45
  c2112 : ¬ v 398 ∨ v 323
  c2113 : ¬ v 398 ∨ ¬ v 347
  c2114 : ¬ v 398 ∨ v 53
  c2115 : v 9 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398
  c2116 : ¬ v 399 ∨ v 371
  c2117 : ¬ v 399 ∨ ¬ v 380
  c2118 : ¬ v 400 ∨ v 59
  c2119 : ¬ v 400 ∨ ¬ v 64
  c2120 : ¬ v 401 ∨ v 275
  c2121 : ¬ v 401 ∨ ¬ v 305
  c2122 : ¬ v 401 ∨ v 46
  c2123 : ¬ v 402 ∨ v 323
  c2124 : ¬ v 402 ∨ ¬ v 353
  c2125 : ¬ v 402 ∨ v 54
  c2126 : v 11 ∨ v 399 ∨ v 400 ∨ v 401 ∨ v 402
  c2127 : ¬ v 403 ∨ v 371
  c2128 : ¬ v 403 ∨ ¬ v 381
  c2129 : ¬ v 404 ∨ v 59
  c2130 : ¬ v 404 ∨ ¬ v 65
  c2131 : ¬ v 405 ∨ v 275
  c2132 : ¬ v 405 ∨ ¬ v 311
  c2133 : ¬ v 405 ∨ v 47
  c2134 : ¬ v 406 ∨ v 323
  c2135 : ¬ v 406 ∨ ¬ v 359
  c2136 : ¬ v 406 ∨ v 55
  c2137 : v 13 ∨ v 403 ∨ v 404 ∨ v 405 ∨ v 406
  c2138 : ¬ v 407 ∨ v 371
  c2139 : ¬ v 407 ∨ ¬ v 382
  c2140 : ¬ v 408 ∨ v 59
  c2141 : ¬ v 408 ∨ ¬ v 66
  c2142 : ¬ v 409 ∨ v 275
  c2143 : ¬ v 409 ∨ ¬ v 317
  c2144 : ¬ v 409 ∨ v 48
  c2145 : ¬ v 410 ∨ v 323
  c2146 : ¬ v 410 ∨ ¬ v 365
  c2147 : ¬ v 410 ∨ v 56
  c2148 : v 15 ∨ v 407 ∨ v 408 ∨ v 409 ∨ v 410
  c2149 : v 376 ∨ v 60
  c2150 : v 376 ∨ ¬ v 58
  c2151 : v 376 ∨ ¬ v 78
  c2152 : v 376 ∨ ¬ v 79
  c2153 : v 376 ∨ ¬ v 80
  c2154 : v 376 ∨ ¬ v 81
  c2155 : v 376 ∨ ¬ v 82
  c2156 : v 376 ∨ ¬ v 83
  c2157 : v 411 ∨ v 412 ∨ v 413 ∨ v 414
  c2158 : ¬ v 411 ∨ v 376
  c2159 : ¬ v 411 ∨ ¬ v 58
  c2160 : ¬ v 411 ∨ ¬ v 78
  c2161 : ¬ v 411 ∨ ¬ v 79
  c2162 : ¬ v 411 ∨ ¬ v 80
  c2163 : ¬ v 411 ∨ ¬ v 81
  c2164 : ¬ v 411 ∨ ¬ v 82
  c2165 : ¬ v 411 ∨ ¬ v 83
  c2166 : ¬ v 411 ∨ ¬ v 371 ∨ v 3
  c2167 : ¬ v 411 ∨ ¬ v 377 ∨ v 6
  c2168 : ¬ v 411 ∨ ¬ v 378 ∨ v 8
  c2169 : ¬ v 411 ∨ ¬ v 379 ∨ v 10
  c2170 : ¬ v 411 ∨ ¬ v 380 ∨ v 12
  c2171 : ¬ v 411 ∨ ¬ v 381 ∨ v 14
  c2172 : ¬ v 411 ∨ ¬ v 382 ∨ v 16
  c2173 : ¬ v 412 ∨ v 60
  c2174 : ¬ v 412 ∨ ¬ v 78
  c2175 : ¬ v 412 ∨ ¬ v 59 ∨ v 3
  c2176 : ¬ v 412 ∨ ¬ v 61 ∨ v 6
  c2177 : ¬ v 412 ∨ ¬ v 62 ∨ v 8
  c2178 : ¬ v 412 ∨ ¬ v 63 ∨ v 10
  c2179 : ¬ v 412 ∨ ¬ v 64 ∨ v 12
  c2180 : ¬ v 412 ∨ ¬ v 65 ∨ v 14
  c2181 : ¬ v 412 ∨ ¬ v 66 ∨ v 16
  c2182 : ¬ v 413 ∨ v 281
  c2183 : ¬ v 413 ∨ ¬ v 275 ∨ v 3
  c2184 : ¬ v 413 ∨ ¬ v 287 ∨ v 6
  c2185 : ¬ v 413 ∨ ¬ v 293 ∨ v 8
  c2186 : ¬ v 413 ∨ ¬ v 299 ∨ v 10
  c2187 : ¬ v 413 ∨ ¬ v 305 ∨ v 12
  c2188 : ¬ v 413 ∨ ¬ v 311 ∨ v 14
  c2189 : ¬ v 413 ∨ ¬ v 317 ∨ v 16
  c2190 : ¬ v 414 ∨ v 329

structure Input25 (v : Nat → Prop) : Prop where
  c2191 : ¬ v 414 ∨ ¬ v 323 ∨ v 3
  c2192 : ¬ v 414 ∨ ¬ v 335 ∨ v 6
  c2193 : ¬ v 414 ∨ ¬ v 341 ∨ v 8
  c2194 : ¬ v 414 ∨ ¬ v 347 ∨ v 10
  c2195 : ¬ v 414 ∨ ¬ v 353 ∨ v 12
  c2196 : ¬ v 414 ∨ ¬ v 359 ∨ v 14
  c2197 : ¬ v 414 ∨ ¬ v 365 ∨ v 16
  c2198 : ¬ v 415 ∨ v 376
  c2199 : ¬ v 415 ∨ ¬ v 371
  c2200 : ¬ v 416 ∨ v 60
  c2201 : ¬ v 416 ∨ ¬ v 59
  c2202 : ¬ v 417 ∨ v 281
  c2203 : ¬ v 417 ∨ ¬ v 275
  c2204 : ¬ v 417 ∨ v 41
  c2205 : ¬ v 418 ∨ v 329
  c2206 : ¬ v 418 ∨ ¬ v 323
  c2207 : ¬ v 418 ∨ v 49
  c2208 : v 3 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418
  c2209 : ¬ v 419 ∨ v 376
  c2210 : ¬ v 419 ∨ ¬ v 377
  c2211 : ¬ v 420 ∨ v 60
  c2212 : ¬ v 420 ∨ ¬ v 61
  c2213 : ¬ v 421 ∨ v 281
  c2214 : ¬ v 421 ∨ ¬ v 287
  c2215 : ¬ v 421 ∨ v 43
  c2216 : ¬ v 422 ∨ v 329
  c2217 : ¬ v 422 ∨ ¬ v 335
  c2218 : ¬ v 422 ∨ v 51
  c2219 : v 6 ∨ v 419 ∨ v 420 ∨ v 421 ∨ v 422
  c2220 : ¬ v 423 ∨ v 376
  c2221 : ¬ v 423 ∨ ¬ v 378
  c2222 : ¬ v 424 ∨ v 60
  c2223 : ¬ v 424 ∨ ¬ v 62
  c2224 : ¬ v 425 ∨ v 281
  c2225 : ¬ v 425 ∨ ¬ v 293
  c2226 : ¬ v 425 ∨ v 44
  c2227 : ¬ v 426 ∨ v 329
  c2228 : ¬ v 426 ∨ ¬ v 341
  c2229 : ¬ v 426 ∨ v 52
  c2230 : v 8 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426
  c2231 : ¬ v 427 ∨ v 376
  c2232 : ¬ v 427 ∨ ¬ v 379
  c2233 : ¬ v 428 ∨ v 60
  c2234 : ¬ v 428 ∨ ¬ v 63
  c2235 : ¬ v 429 ∨ v 281
  c2236 : ¬ v 429 ∨ ¬ v 299
  c2237 : ¬ v 429 ∨ v 45
  c2238 : ¬ v 430 ∨ v 329
  c2239 : ¬ v 430 ∨ ¬ v 347
  c2240 : ¬ v 430 ∨ v 53
  c2241 : v 10 ∨ v 427 ∨ v 428 ∨ v 429 ∨ v 430
  c2242 : ¬ v 431 ∨ v 376
  c2243 : ¬ v 431 ∨ ¬ v 380
  c2244 : ¬ v 432 ∨ v 60
  c2245 : ¬ v 432 ∨ ¬ v 64
  c2246 : ¬ v 433 ∨ v 281
  c2247 : ¬ v 433 ∨ ¬ v 305
  c2248 : ¬ v 433 ∨ v 46
  c2249 : ¬ v 434 ∨ v 329
  c2250 : ¬ v 434 ∨ ¬ v 353
  c2251 : ¬ v 434 ∨ v 54
  c2252 : v 12 ∨ v 431 ∨ v 432 ∨ v 433 ∨ v 434
  c2253 : ¬ v 435 ∨ v 376
  c2254 : ¬ v 435 ∨ ¬ v 381
  c2255 : ¬ v 436 ∨ v 60
  c2256 : ¬ v 436 ∨ ¬ v 65
  c2257 : ¬ v 437 ∨ v 281
  c2258 : ¬ v 437 ∨ ¬ v 311
  c2259 : ¬ v 437 ∨ v 47
  c2260 : ¬ v 438 ∨ v 329
  c2261 : ¬ v 438 ∨ ¬ v 359
  c2262 : ¬ v 438 ∨ v 55
  c2263 : v 14 ∨ v 435 ∨ v 436 ∨ v 437 ∨ v 438
  c2264 : ¬ v 439 ∨ v 376
  c2265 : ¬ v 439 ∨ ¬ v 382
  c2266 : ¬ v 440 ∨ v 60
  c2267 : ¬ v 440 ∨ ¬ v 66
  c2268 : ¬ v 441 ∨ v 281
  c2269 : ¬ v 441 ∨ ¬ v 317
  c2270 : ¬ v 441 ∨ v 48

structure Input26 (v : Nat → Prop) : Prop where
  c2271 : ¬ v 442 ∨ v 329
  c2272 : ¬ v 442 ∨ ¬ v 365
  c2273 : ¬ v 442 ∨ v 56
  c2274 : v 16 ∨ v 439 ∨ v 440 ∨ v 441 ∨ v 442
  c2275 : v 377 ∨ v 61
  c2276 : v 377 ∨ ¬ v 58
  c2277 : v 377 ∨ ¬ v 78
  c2278 : v 377 ∨ ¬ v 79
  c2279 : v 377 ∨ ¬ v 80
  c2280 : v 377 ∨ ¬ v 81
  c2281 : v 377 ∨ ¬ v 82
  c2282 : v 377 ∨ ¬ v 83
  c2283 : v 443 ∨ v 444 ∨ v 445 ∨ v 446
  c2284 : ¬ v 443 ∨ v 377
  c2285 : ¬ v 443 ∨ ¬ v 58
  c2286 : ¬ v 443 ∨ ¬ v 78
  c2287 : ¬ v 443 ∨ ¬ v 79
  c2288 : ¬ v 443 ∨ ¬ v 80
  c2289 : ¬ v 443 ∨ ¬ v 81
  c2290 : ¬ v 443 ∨ ¬ v 82
  c2291 : ¬ v 443 ∨ ¬ v 83
  c2292 : ¬ v 443 ∨ ¬ v 371 ∨ v 17
  c2293 : ¬ v 443 ∨ ¬ v 376 ∨ v 18
  c2294 : ¬ v 443 ∨ ¬ v 378 ∨ v 20
  c2295 : ¬ v 443 ∨ ¬ v 379 ∨ v 21
  c2296 : ¬ v 443 ∨ ¬ v 380 ∨ v 22
  c2297 : ¬ v 443 ∨ ¬ v 381 ∨ v 23
  c2298 : ¬ v 443 ∨ ¬ v 382 ∨ v 24
  c2299 : ¬ v 444 ∨ v 61
  c2300 : ¬ v 444 ∨ ¬ v 79
  c2301 : ¬ v 444 ∨ ¬ v 59 ∨ v 17
  c2302 : ¬ v 444 ∨ ¬ v 60 ∨ v 18
  c2303 : ¬ v 444 ∨ ¬ v 62 ∨ v 20
  c2304 : ¬ v 444 ∨ ¬ v 63 ∨ v 21
  c2305 : ¬ v 444 ∨ ¬ v 64 ∨ v 22
  c2306 : ¬ v 444 ∨ ¬ v 65 ∨ v 23
  c2307 : ¬ v 444 ∨ ¬ v 66 ∨ v 24
  c2308 : ¬ v 445 ∨ v 287
  c2309 : ¬ v 445 ∨ ¬ v 275 ∨ v 17
  c2310 : ¬ v 445 ∨ ¬ v 281 ∨ v 18
  c2311 : ¬ v 445 ∨ ¬ v 293 ∨ v 20
  c2312 : ¬ v 445 ∨ ¬ v 299 ∨ v 21
  c2313 : ¬ v 445 ∨ ¬ v 305 ∨ v 22
  c2314 : ¬ v 445 ∨ ¬ v 311 ∨ v 23
  c2315 : ¬ v 445 ∨ ¬ v 317 ∨ v 24
  c2316 : ¬ v 446 ∨ v 335
  c2317 : ¬ v 446 ∨ ¬ v 323 ∨ v 17
  c2318 : ¬ v 446 ∨ ¬ v 329 ∨ v 18
  c2319 : ¬ v 446 ∨ ¬ v 341 ∨ v 20
  c2320 : ¬ v 446 ∨ ¬ v 347 ∨ v 21
  c2321 : ¬ v 446 ∨ ¬ v 353 ∨ v 22
  c2322 : ¬ v 446 ∨ ¬ v 359 ∨ v 23
  c2323 : ¬ v 446 ∨ ¬ v 365 ∨ v 24
  c2324 : ¬ v 447 ∨ v 377
  c2325 : ¬ v 447 ∨ ¬ v 371
  c2326 : ¬ v 448 ∨ v 61
  c2327 : ¬ v 448 ∨ ¬ v 59
  c2328 : ¬ v 449 ∨ v 287
  c2329 : ¬ v 449 ∨ ¬ v 275
  c2330 : ¬ v 449 ∨ v 41
  c2331 : ¬ v 450 ∨ v 335
  c2332 : ¬ v 450 ∨ ¬ v 323
  c2333 : ¬ v 450 ∨ v 49
  c2334 : v 17 ∨ v 447 ∨ v 448 ∨ v 449 ∨ v 450
  c2335 : ¬ v 451 ∨ v 377
  c2336 : ¬ v 451 ∨ ¬ v 376
  c2337 : ¬ v 452 ∨ v 61
  c2338 : ¬ v 452 ∨ ¬ v 60
  c2339 : ¬ v 453 ∨ v 287
  c2340 : ¬ v 453 ∨ ¬ v 281
  c2341 : ¬ v 453 ∨ v 42
  c2342 : ¬ v 454 ∨ v 335
  c2343 : ¬ v 454 ∨ ¬ v 329
  c2344 : ¬ v 454 ∨ v 50
  c2345 : v 18 ∨ v 451 ∨ v 452 ∨ v 453 ∨ v 454
  c2346 : ¬ v 455 ∨ v 377
  c2347 : ¬ v 455 ∨ ¬ v 378
  c2348 : ¬ v 456 ∨ v 61
  c2349 : ¬ v 456 ∨ ¬ v 62
  c2350 : ¬ v 457 ∨ v 287

structure Input27 (v : Nat → Prop) : Prop where
  c2351 : ¬ v 457 ∨ ¬ v 293
  c2352 : ¬ v 457 ∨ v 44
  c2353 : ¬ v 458 ∨ v 335
  c2354 : ¬ v 458 ∨ ¬ v 341
  c2355 : ¬ v 458 ∨ v 52
  c2356 : v 20 ∨ v 455 ∨ v 456 ∨ v 457 ∨ v 458
  c2357 : ¬ v 459 ∨ v 377
  c2358 : ¬ v 459 ∨ ¬ v 379
  c2359 : ¬ v 460 ∨ v 61
  c2360 : ¬ v 460 ∨ ¬ v 63
  c2361 : ¬ v 461 ∨ v 287
  c2362 : ¬ v 461 ∨ ¬ v 299
  c2363 : ¬ v 461 ∨ v 45
  c2364 : ¬ v 462 ∨ v 335
  c2365 : ¬ v 462 ∨ ¬ v 347
  c2366 : ¬ v 462 ∨ v 53
  c2367 : v 21 ∨ v 459 ∨ v 460 ∨ v 461 ∨ v 462
  c2368 : ¬ v 463 ∨ v 377
  c2369 : ¬ v 463 ∨ ¬ v 380
  c2370 : ¬ v 464 ∨ v 61
  c2371 : ¬ v 464 ∨ ¬ v 64
  c2372 : ¬ v 465 ∨ v 287
  c2373 : ¬ v 465 ∨ ¬ v 305
  c2374 : ¬ v 465 ∨ v 46
  c2375 : ¬ v 466 ∨ v 335
  c2376 : ¬ v 466 ∨ ¬ v 353
  c2377 : ¬ v 466 ∨ v 54
  c2378 : v 22 ∨ v 463 ∨ v 464 ∨ v 465 ∨ v 466
  c2379 : ¬ v 467 ∨ v 377
  c2380 : ¬ v 467 ∨ ¬ v 381
  c2381 : ¬ v 468 ∨ v 61
  c2382 : ¬ v 468 ∨ ¬ v 65
  c2383 : ¬ v 469 ∨ v 287
  c2384 : ¬ v 469 ∨ ¬ v 311
  c2385 : ¬ v 469 ∨ v 47
  c2386 : ¬ v 470 ∨ v 335
  c2387 : ¬ v 470 ∨ ¬ v 359
  c2388 : ¬ v 470 ∨ v 55
  c2389 : v 23 ∨ v 467 ∨ v 468 ∨ v 469 ∨ v 470
  c2390 : ¬ v 471 ∨ v 377
  c2391 : ¬ v 471 ∨ ¬ v 382
  c2392 : ¬ v 472 ∨ v 61
  c2393 : ¬ v 472 ∨ ¬ v 66
  c2394 : ¬ v 473 ∨ v 287
  c2395 : ¬ v 473 ∨ ¬ v 317
  c2396 : ¬ v 473 ∨ v 48
  c2397 : ¬ v 474 ∨ v 335
  c2398 : ¬ v 474 ∨ ¬ v 365
  c2399 : ¬ v 474 ∨ v 56
  c2400 : v 24 ∨ v 471 ∨ v 472 ∨ v 473 ∨ v 474
  c2401 : v 378 ∨ v 62
  c2402 : v 378 ∨ ¬ v 58
  c2403 : v 378 ∨ ¬ v 78
  c2404 : v 378 ∨ ¬ v 79
  c2405 : v 378 ∨ ¬ v 80
  c2406 : v 378 ∨ ¬ v 81
  c2407 : v 378 ∨ ¬ v 82
  c2408 : v 378 ∨ ¬ v 83
  c2409 : v 475 ∨ v 476 ∨ v 477 ∨ v 478
  c2410 : ¬ v 475 ∨ v 378
  c2411 : ¬ v 475 ∨ ¬ v 58
  c2412 : ¬ v 475 ∨ ¬ v 78
  c2413 : ¬ v 475 ∨ ¬ v 79
  c2414 : ¬ v 475 ∨ ¬ v 80
  c2415 : ¬ v 475 ∨ ¬ v 81
  c2416 : ¬ v 475 ∨ ¬ v 82
  c2417 : ¬ v 475 ∨ ¬ v 83
  c2418 : ¬ v 475 ∨ ¬ v 371 ∨ v 25
  c2419 : ¬ v 475 ∨ ¬ v 376 ∨ v 26
  c2420 : ¬ v 475 ∨ ¬ v 377 ∨ v 27
  c2421 : ¬ v 475 ∨ ¬ v 379 ∨ v 29
  c2422 : ¬ v 475 ∨ ¬ v 380 ∨ v 30
  c2423 : ¬ v 475 ∨ ¬ v 381 ∨ v 31
  c2424 : ¬ v 475 ∨ ¬ v 382 ∨ v 32
  c2425 : ¬ v 476 ∨ v 62
  c2426 : ¬ v 476 ∨ ¬ v 80
  c2427 : ¬ v 476 ∨ ¬ v 59 ∨ v 25
  c2428 : ¬ v 476 ∨ ¬ v 60 ∨ v 26
  c2429 : ¬ v 476 ∨ ¬ v 61 ∨ v 27
  c2430 : ¬ v 476 ∨ ¬ v 63 ∨ v 29

structure Input28 (v : Nat → Prop) : Prop where
  c2431 : ¬ v 476 ∨ ¬ v 64 ∨ v 30
  c2432 : ¬ v 476 ∨ ¬ v 65 ∨ v 31
  c2433 : ¬ v 476 ∨ ¬ v 66 ∨ v 32
  c2434 : ¬ v 477 ∨ v 293
  c2435 : ¬ v 477 ∨ ¬ v 275 ∨ v 25
  c2436 : ¬ v 477 ∨ ¬ v 281 ∨ v 26
  c2437 : ¬ v 477 ∨ ¬ v 287 ∨ v 27
  c2438 : ¬ v 477 ∨ ¬ v 299 ∨ v 29
  c2439 : ¬ v 477 ∨ ¬ v 305 ∨ v 30
  c2440 : ¬ v 477 ∨ ¬ v 311 ∨ v 31
  c2441 : ¬ v 477 ∨ ¬ v 317 ∨ v 32
  c2442 : ¬ v 478 ∨ v 341
  c2443 : ¬ v 478 ∨ ¬ v 323 ∨ v 25
  c2444 : ¬ v 478 ∨ ¬ v 329 ∨ v 26
  c2445 : ¬ v 478 ∨ ¬ v 335 ∨ v 27
  c2446 : ¬ v 478 ∨ ¬ v 347 ∨ v 29
  c2447 : ¬ v 478 ∨ ¬ v 353 ∨ v 30
  c2448 : ¬ v 478 ∨ ¬ v 359 ∨ v 31
  c2449 : ¬ v 478 ∨ ¬ v 365 ∨ v 32
  c2450 : ¬ v 479 ∨ v 378
  c2451 : ¬ v 479 ∨ ¬ v 371
  c2452 : ¬ v 480 ∨ v 62
  c2453 : ¬ v 480 ∨ ¬ v 59
  c2454 : ¬ v 481 ∨ v 293
  c2455 : ¬ v 481 ∨ ¬ v 275
  c2456 : ¬ v 481 ∨ v 41
  c2457 : ¬ v 482 ∨ v 341
  c2458 : ¬ v 482 ∨ ¬ v 323
  c2459 : ¬ v 482 ∨ v 49
  c2460 : v 25 ∨ v 479 ∨ v 480 ∨ v 481 ∨ v 482
  c2461 : ¬ v 483 ∨ v 378
  c2462 : ¬ v 483 ∨ ¬ v 376
  c2463 : ¬ v 484 ∨ v 62
  c2464 : ¬ v 484 ∨ ¬ v 60
  c2465 : ¬ v 485 ∨ v 293
  c2466 : ¬ v 485 ∨ ¬ v 281
  c2467 : ¬ v 485 ∨ v 42
  c2468 : ¬ v 486 ∨ v 341
  c2469 : ¬ v 486 ∨ ¬ v 329
  c2470 : ¬ v 486 ∨ v 50
  c2471 : v 26 ∨ v 483 ∨ v 484 ∨ v 485 ∨ v 486
  c2472 : ¬ v 487 ∨ v 378
  c2473 : ¬ v 487 ∨ ¬ v 377
  c2474 : ¬ v 488 ∨ v 62
  c2475 : ¬ v 488 ∨ ¬ v 61
  c2476 : ¬ v 489 ∨ v 293
  c2477 : ¬ v 489 ∨ ¬ v 287
  c2478 : ¬ v 489 ∨ v 43
  c2479 : ¬ v 490 ∨ v 341
  c2480 : ¬ v 490 ∨ ¬ v 335
  c2481 : ¬ v 490 ∨ v 51
  c2482 : v 27 ∨ v 487 ∨ v 488 ∨ v 489 ∨ v 490
  c2483 : ¬ v 491 ∨ v 378
  c2484 : ¬ v 491 ∨ ¬ v 379
  c2485 : ¬ v 492 ∨ v 62
  c2486 : ¬ v 492 ∨ ¬ v 63
  c2487 : ¬ v 493 ∨ v 293
  c2488 : ¬ v 493 ∨ ¬ v 299
  c2489 : ¬ v 493 ∨ v 45
  c2490 : ¬ v 494 ∨ v 341
  c2491 : ¬ v 494 ∨ ¬ v 347
  c2492 : ¬ v 494 ∨ v 53
  c2493 : v 29 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494
  c2494 : ¬ v 495 ∨ v 378
  c2495 : ¬ v 495 ∨ ¬ v 380
  c2496 : ¬ v 496 ∨ v 62
  c2497 : ¬ v 496 ∨ ¬ v 64
  c2498 : ¬ v 497 ∨ v 293
  c2499 : ¬ v 497 ∨ ¬ v 305
  c2500 : ¬ v 497 ∨ v 46
  c2501 : ¬ v 498 ∨ v 341
  c2503 : ¬ v 498 ∨ v 54
  c2504 : v 30 ∨ v 495 ∨ v 496 ∨ v 497 ∨ v 498
  c2505 : ¬ v 499 ∨ v 378
  c2506 : ¬ v 499 ∨ ¬ v 381
  c2507 : ¬ v 500 ∨ v 62
  c2508 : ¬ v 500 ∨ ¬ v 65
  c2509 : ¬ v 501 ∨ v 293
  c2510 : ¬ v 501 ∨ ¬ v 311
  c2511 : ¬ v 501 ∨ v 47

structure Input29 (v : Nat → Prop) : Prop where
  c2512 : ¬ v 502 ∨ v 341
  c2514 : ¬ v 502 ∨ v 55
  c2515 : v 31 ∨ v 499 ∨ v 500 ∨ v 501 ∨ v 502
  c2516 : ¬ v 503 ∨ v 378
  c2517 : ¬ v 503 ∨ ¬ v 382
  c2518 : ¬ v 504 ∨ v 62
  c2519 : ¬ v 504 ∨ ¬ v 66
  c2520 : ¬ v 505 ∨ v 293
  c2521 : ¬ v 505 ∨ ¬ v 317
  c2522 : ¬ v 505 ∨ v 48
  c2523 : ¬ v 506 ∨ v 341
  c2524 : ¬ v 506 ∨ ¬ v 365
  c2525 : ¬ v 506 ∨ v 56
  c2526 : v 32 ∨ v 503 ∨ v 504 ∨ v 505 ∨ v 506
  c2527 : v 379 ∨ v 63
  c2528 : v 379 ∨ ¬ v 58
  c2529 : v 379 ∨ ¬ v 78
  c2530 : v 379 ∨ ¬ v 79
  c2531 : v 379 ∨ ¬ v 80
  c2532 : v 379 ∨ ¬ v 81
  c2533 : v 379 ∨ ¬ v 82
  c2534 : v 379 ∨ ¬ v 83
  c2535 : v 507 ∨ v 508 ∨ v 509 ∨ v 510
  c2536 : ¬ v 507 ∨ v 379
  c2537 : ¬ v 507 ∨ ¬ v 58
  c2538 : ¬ v 507 ∨ ¬ v 78
  c2539 : ¬ v 507 ∨ ¬ v 79
  c2540 : ¬ v 507 ∨ ¬ v 80
  c2541 : ¬ v 507 ∨ ¬ v 81
  c2542 : ¬ v 507 ∨ ¬ v 82
  c2543 : ¬ v 507 ∨ ¬ v 83
  c2544 : ¬ v 507 ∨ ¬ v 371 ∨ v 33
  c2545 : ¬ v 507 ∨ ¬ v 376 ∨ v 34
  c2546 : ¬ v 507 ∨ ¬ v 377 ∨ v 35
  c2547 : ¬ v 507 ∨ ¬ v 378 ∨ v 36
  c2548 : ¬ v 507 ∨ ¬ v 380 ∨ v 38
  c2549 : ¬ v 507 ∨ ¬ v 381 ∨ v 39
  c2550 : ¬ v 507 ∨ ¬ v 382 ∨ v 40
  c2551 : ¬ v 508 ∨ v 63
  c2552 : ¬ v 508 ∨ ¬ v 81
  c2553 : ¬ v 508 ∨ ¬ v 59 ∨ v 33
  c2554 : ¬ v 508 ∨ ¬ v 60 ∨ v 34
  c2555 : ¬ v 508 ∨ ¬ v 61 ∨ v 35
  c2556 : ¬ v 508 ∨ ¬ v 62 ∨ v 36
  c2557 : ¬ v 508 ∨ ¬ v 64 ∨ v 38
  c2558 : ¬ v 508 ∨ ¬ v 65 ∨ v 39
  c2559 : ¬ v 508 ∨ ¬ v 66 ∨ v 40
  c2560 : ¬ v 509 ∨ v 299
  c2561 : ¬ v 509 ∨ ¬ v 275 ∨ v 33
  c2562 : ¬ v 509 ∨ ¬ v 281 ∨ v 34
  c2563 : ¬ v 509 ∨ ¬ v 287 ∨ v 35
  c2564 : ¬ v 509 ∨ ¬ v 293 ∨ v 36
  c2565 : ¬ v 509 ∨ ¬ v 305 ∨ v 38
  c2566 : ¬ v 509 ∨ ¬ v 311 ∨ v 39
  c2567 : ¬ v 509 ∨ ¬ v 317 ∨ v 40
  c2568 : ¬ v 510 ∨ v 347
  c2569 : ¬ v 510 ∨ ¬ v 323 ∨ v 33
  c2570 : ¬ v 510 ∨ ¬ v 329 ∨ v 34
  c2571 : ¬ v 510 ∨ ¬ v 335 ∨ v 35
  c2572 : ¬ v 510 ∨ ¬ v 341 ∨ v 36
  c2573 : ¬ v 510 ∨ ¬ v 353 ∨ v 38
  c2574 : ¬ v 510 ∨ ¬ v 359 ∨ v 39
  c2575 : ¬ v 510 ∨ ¬ v 365 ∨ v 40
  c2577 : ¬ v 511 ∨ ¬ v 371
  c2578 : ¬ v 512 ∨ v 63
  c2579 : ¬ v 512 ∨ ¬ v 59
  c2580 : ¬ v 513 ∨ v 299
  c2581 : ¬ v 513 ∨ ¬ v 275
  c2582 : ¬ v 513 ∨ v 41
  c2583 : ¬ v 514 ∨ v 347
  c2584 : ¬ v 514 ∨ ¬ v 323
  c2585 : ¬ v 514 ∨ v 49
  c2586 : v 33 ∨ v 511 ∨ v 512 ∨ v 513 ∨ v 514
  c2587 : ¬ v 515 ∨ v 379
  c2588 : ¬ v 515 ∨ ¬ v 376
  c2589 : ¬ v 516 ∨ v 63
  c2590 : ¬ v 516 ∨ ¬ v 60
  c2591 : ¬ v 517 ∨ v 299
  c2592 : ¬ v 517 ∨ ¬ v 281
  c2593 : ¬ v 517 ∨ v 42

structure Input30 (v : Nat → Prop) : Prop where
  c2594 : ¬ v 518 ∨ v 347
  c2595 : ¬ v 518 ∨ ¬ v 329
  c2596 : ¬ v 518 ∨ v 50
  c2597 : v 34 ∨ v 515 ∨ v 516 ∨ v 517 ∨ v 518
  c2598 : ¬ v 519 ∨ v 379
  c2599 : ¬ v 519 ∨ ¬ v 377
  c2600 : ¬ v 520 ∨ v 63
  c2601 : ¬ v 520 ∨ ¬ v 61
  c2602 : ¬ v 521 ∨ v 299
  c2603 : ¬ v 521 ∨ ¬ v 287
  c2604 : ¬ v 521 ∨ v 43
  c2605 : ¬ v 522 ∨ v 347
  c2606 : ¬ v 522 ∨ ¬ v 335
  c2607 : ¬ v 522 ∨ v 51
  c2608 : v 35 ∨ v 519 ∨ v 520 ∨ v 521 ∨ v 522
  c2609 : ¬ v 523 ∨ v 379
  c2610 : ¬ v 523 ∨ ¬ v 378
  c2611 : ¬ v 524 ∨ v 63
  c2612 : ¬ v 524 ∨ ¬ v 62
  c2613 : ¬ v 525 ∨ v 299
  c2614 : ¬ v 525 ∨ ¬ v 293
  c2615 : ¬ v 525 ∨ v 44
  c2616 : ¬ v 526 ∨ v 347
  c2617 : ¬ v 526 ∨ ¬ v 341
  c2618 : ¬ v 526 ∨ v 52
  c2619 : v 36 ∨ v 523 ∨ v 524 ∨ v 525 ∨ v 526
  c2620 : ¬ v 527 ∨ v 379
  c2621 : ¬ v 527 ∨ ¬ v 380
  c2622 : ¬ v 528 ∨ v 63
  c2623 : ¬ v 528 ∨ ¬ v 64
  c2624 : ¬ v 529 ∨ v 299
  c2626 : ¬ v 529 ∨ v 46
  c2627 : ¬ v 530 ∨ v 347
  c2628 : ¬ v 530 ∨ ¬ v 353
  c2629 : ¬ v 530 ∨ v 54
  c2630 : v 38 ∨ v 527 ∨ v 528 ∨ v 529 ∨ v 530
  c2631 : ¬ v 531 ∨ v 379
  c2632 : ¬ v 531 ∨ ¬ v 381
  c2633 : ¬ v 532 ∨ v 63
  c2634 : ¬ v 532 ∨ ¬ v 65
  c2635 : ¬ v 533 ∨ v 299
  c2636 : ¬ v 533 ∨ ¬ v 311
  c2637 : ¬ v 533 ∨ v 47
  c2638 : ¬ v 534 ∨ v 347
  c2639 : ¬ v 534 ∨ ¬ v 359
  c2640 : ¬ v 534 ∨ v 55
  c2641 : v 39 ∨ v 531 ∨ v 532 ∨ v 533 ∨ v 534
  c2642 : ¬ v 535 ∨ v 379
  c2643 : ¬ v 535 ∨ ¬ v 382
  c2644 : ¬ v 536 ∨ v 63
  c2645 : ¬ v 536 ∨ ¬ v 66
  c2646 : ¬ v 537 ∨ v 299
  c2647 : ¬ v 537 ∨ ¬ v 317
  c2648 : ¬ v 537 ∨ v 48
  c2649 : ¬ v 538 ∨ v 347
  c2650 : ¬ v 538 ∨ ¬ v 365
  c2651 : ¬ v 538 ∨ v 56
  c2652 : v 40 ∨ v 535 ∨ v 536 ∨ v 537 ∨ v 538
  c2653 : v 380 ∨ v 64
  c2654 : v 380 ∨ ¬ v 58
  c2655 : v 380 ∨ ¬ v 78
  c2656 : v 380 ∨ ¬ v 79
  c2657 : v 380 ∨ ¬ v 80
  c2658 : v 380 ∨ ¬ v 81
  c2659 : v 380 ∨ ¬ v 82
  c2660 : v 380 ∨ ¬ v 83
  c2661 : ¬ v 84 ∨ v 539 ∨ v 540 ∨ v 541 ∨ v 542
  c2662 : ¬ v 539 ∨ v 380
  c2663 : ¬ v 539 ∨ ¬ v 58
  c2664 : ¬ v 539 ∨ ¬ v 78
  c2665 : ¬ v 539 ∨ ¬ v 79
  c2666 : ¬ v 539 ∨ ¬ v 80
  c2667 : ¬ v 539 ∨ ¬ v 81
  c2668 : ¬ v 539 ∨ ¬ v 82
  c2669 : ¬ v 539 ∨ ¬ v 83
  c2670 : ¬ v 539 ∨ ¬ v 371 ∨ v 1
  c2671 : ¬ v 539 ∨ ¬ v 376 ∨ v 2
  c2672 : ¬ v 539 ∨ ¬ v 377 ∨ v 5
  c2673 : ¬ v 539 ∨ ¬ v 378 ∨ v 7
  c2674 : ¬ v 539 ∨ ¬ v 379 ∨ v 9

structure Input31 (v : Nat → Prop) : Prop where
  c2675 : ¬ v 539 ∨ ¬ v 381 ∨ v 13
  c2676 : ¬ v 539 ∨ ¬ v 382 ∨ v 15
  c2677 : ¬ v 540 ∨ v 64
  c2678 : ¬ v 540 ∨ ¬ v 58
  c2679 : ¬ v 540 ∨ ¬ v 59 ∨ v 1
  c2680 : ¬ v 540 ∨ ¬ v 60 ∨ v 2
  c2681 : ¬ v 540 ∨ ¬ v 61 ∨ v 5
  c2682 : ¬ v 540 ∨ ¬ v 62 ∨ v 7
  c2683 : ¬ v 540 ∨ ¬ v 63 ∨ v 9
  c2684 : ¬ v 540 ∨ ¬ v 65 ∨ v 13
  c2685 : ¬ v 540 ∨ ¬ v 66 ∨ v 15
  c2686 : ¬ v 541 ∨ v 305
  c2687 : ¬ v 541 ∨ ¬ v 275 ∨ v 1
  c2688 : ¬ v 541 ∨ ¬ v 281 ∨ v 2
  c2689 : ¬ v 541 ∨ ¬ v 287 ∨ v 5
  c2690 : ¬ v 541 ∨ ¬ v 293 ∨ v 7
  c2691 : ¬ v 541 ∨ ¬ v 299 ∨ v 9
  c2692 : ¬ v 541 ∨ ¬ v 311 ∨ v 13
  c2693 : ¬ v 541 ∨ ¬ v 317 ∨ v 15
  c2694 : ¬ v 542 ∨ v 353
  c2695 : ¬ v 542 ∨ ¬ v 323 ∨ v 1
  c2696 : ¬ v 542 ∨ ¬ v 329 ∨ v 2
  c2697 : ¬ v 542 ∨ ¬ v 335 ∨ v 5
  c2698 : ¬ v 542 ∨ ¬ v 341 ∨ v 7
  c2699 : ¬ v 542 ∨ ¬ v 347 ∨ v 9
  c2700 : ¬ v 542 ∨ ¬ v 359 ∨ v 13
  c2701 : ¬ v 542 ∨ ¬ v 365 ∨ v 15
  c2702 : ¬ v 85 ∨ v 543 ∨ v 544 ∨ v 545 ∨ v 546
  c2703 : ¬ v 543 ∨ v 380
  c2704 : ¬ v 543 ∨ ¬ v 58
  c2705 : ¬ v 543 ∨ ¬ v 78
  c2706 : ¬ v 543 ∨ ¬ v 79
  c2707 : ¬ v 543 ∨ ¬ v 80
  c2708 : ¬ v 543 ∨ ¬ v 81
  c2709 : ¬ v 543 ∨ ¬ v 82
  c2710 : ¬ v 543 ∨ ¬ v 83
  c2711 : ¬ v 543 ∨ ¬ v 371 ∨ v 3
  c2712 : ¬ v 543 ∨ ¬ v 376 ∨ v 4
  c2713 : ¬ v 543 ∨ ¬ v 377 ∨ v 6
  c2714 : ¬ v 543 ∨ ¬ v 378 ∨ v 8
  c2715 : ¬ v 543 ∨ ¬ v 379 ∨ v 10
  c2716 : ¬ v 543 ∨ ¬ v 381 ∨ v 14
  c2717 : ¬ v 543 ∨ ¬ v 382 ∨ v 16
  c2718 : ¬ v 544 ∨ v 64
  c2719 : ¬ v 544 ∨ ¬ v 78
  c2721 : ¬ v 544 ∨ ¬ v 60 ∨ v 4
  c2722 : ¬ v 544 ∨ ¬ v 61 ∨ v 6
  c2723 : ¬ v 544 ∨ ¬ v 62 ∨ v 8
  c2724 : ¬ v 544 ∨ ¬ v 63 ∨ v 10
  c2725 : ¬ v 544 ∨ ¬ v 65 ∨ v 14
  c2726 : ¬ v 544 ∨ ¬ v 66 ∨ v 16
  c2727 : ¬ v 545 ∨ v 305
  c2728 : ¬ v 545 ∨ ¬ v 275 ∨ v 3
  c2729 : ¬ v 545 ∨ ¬ v 281 ∨ v 4
  c2730 : ¬ v 545 ∨ ¬ v 287 ∨ v 6
  c2731 : ¬ v 545 ∨ ¬ v 293 ∨ v 8
  c2732 : ¬ v 545 ∨ ¬ v 299 ∨ v 10
  c2733 : ¬ v 545 ∨ ¬ v 311 ∨ v 14
  c2734 : ¬ v 545 ∨ ¬ v 317 ∨ v 16
  c2735 : ¬ v 546 ∨ v 353
  c2736 : ¬ v 546 ∨ ¬ v 323 ∨ v 3
  c2737 : ¬ v 546 ∨ ¬ v 329 ∨ v 4
  c2738 : ¬ v 546 ∨ ¬ v 335 ∨ v 6
  c2739 : ¬ v 546 ∨ ¬ v 341 ∨ v 8
  c2740 : ¬ v 546 ∨ ¬ v 347 ∨ v 10
  c2741 : ¬ v 546 ∨ ¬ v 359 ∨ v 14
  c2742 : ¬ v 546 ∨ ¬ v 365 ∨ v 16
  c2743 : ¬ v 86 ∨ v 547 ∨ v 548 ∨ v 549 ∨ v 550
  c2744 : ¬ v 547 ∨ v 380
  c2745 : ¬ v 547 ∨ ¬ v 58
  c2746 : ¬ v 547 ∨ ¬ v 78
  c2747 : ¬ v 547 ∨ ¬ v 79
  c2748 : ¬ v 547 ∨ ¬ v 80
  c2749 : ¬ v 547 ∨ ¬ v 81
  c2750 : ¬ v 547 ∨ ¬ v 82
  c2751 : ¬ v 547 ∨ ¬ v 83
  c2752 : ¬ v 547 ∨ ¬ v 371 ∨ v 17
  c2753 : ¬ v 547 ∨ ¬ v 376 ∨ v 18
  c2754 : ¬ v 547 ∨ ¬ v 377 ∨ v 19
  c2755 : ¬ v 547 ∨ ¬ v 378 ∨ v 20

structure Input32 (v : Nat → Prop) : Prop where
  c2756 : ¬ v 547 ∨ ¬ v 379 ∨ v 21
  c2757 : ¬ v 547 ∨ ¬ v 381 ∨ v 23
  c2758 : ¬ v 547 ∨ ¬ v 382 ∨ v 24
  c2759 : ¬ v 548 ∨ v 64
  c2760 : ¬ v 548 ∨ ¬ v 79
  c2761 : ¬ v 548 ∨ ¬ v 59 ∨ v 17
  c2762 : ¬ v 548 ∨ ¬ v 60 ∨ v 18
  c2763 : ¬ v 548 ∨ ¬ v 61 ∨ v 19
  c2764 : ¬ v 548 ∨ ¬ v 62 ∨ v 20
  c2765 : ¬ v 548 ∨ ¬ v 63 ∨ v 21
  c2766 : ¬ v 548 ∨ ¬ v 65 ∨ v 23
  c2767 : ¬ v 548 ∨ ¬ v 66 ∨ v 24
  c2768 : ¬ v 549 ∨ v 305
  c2769 : ¬ v 549 ∨ ¬ v 275 ∨ v 17
  c2770 : ¬ v 549 ∨ ¬ v 281 ∨ v 18
  c2771 : ¬ v 549 ∨ ¬ v 287 ∨ v 19
  c2772 : ¬ v 549 ∨ ¬ v 293 ∨ v 20
  c2773 : ¬ v 549 ∨ ¬ v 299 ∨ v 21
  c2774 : ¬ v 549 ∨ ¬ v 311 ∨ v 23
  c2775 : ¬ v 549 ∨ ¬ v 317 ∨ v 24
  c2776 : ¬ v 550 ∨ v 353
  c2777 : ¬ v 550 ∨ ¬ v 323 ∨ v 17
  c2778 : ¬ v 550 ∨ ¬ v 329 ∨ v 18
  c2779 : ¬ v 550 ∨ ¬ v 335 ∨ v 19
  c2780 : ¬ v 550 ∨ ¬ v 341 ∨ v 20
  c2781 : ¬ v 550 ∨ ¬ v 347 ∨ v 21
  c2782 : ¬ v 550 ∨ ¬ v 359 ∨ v 23
  c2783 : ¬ v 550 ∨ ¬ v 365 ∨ v 24
  c2784 : ¬ v 87 ∨ v 551 ∨ v 552 ∨ v 553 ∨ v 554
  c2785 : ¬ v 551 ∨ v 380
  c2786 : ¬ v 551 ∨ ¬ v 58
  c2787 : ¬ v 551 ∨ ¬ v 78
  c2788 : ¬ v 551 ∨ ¬ v 79
  c2793 : ¬ v 551 ∨ ¬ v 371 ∨ v 25
  c2794 : ¬ v 551 ∨ ¬ v 376 ∨ v 26
  c2795 : ¬ v 551 ∨ ¬ v 377 ∨ v 27
  c2796 : ¬ v 551 ∨ ¬ v 378 ∨ v 28
  c2797 : ¬ v 551 ∨ ¬ v 379 ∨ v 29
  c2798 : ¬ v 551 ∨ ¬ v 381 ∨ v 31
  c2799 : ¬ v 551 ∨ ¬ v 382 ∨ v 32
  c2800 : ¬ v 552 ∨ v 64
  c2801 : ¬ v 552 ∨ ¬ v 80
  c2802 : ¬ v 552 ∨ ¬ v 59 ∨ v 25
  c2803 : ¬ v 552 ∨ ¬ v 60 ∨ v 26
  c2804 : ¬ v 552 ∨ ¬ v 61 ∨ v 27
  c2805 : ¬ v 552 ∨ ¬ v 62 ∨ v 28
  c2806 : ¬ v 552 ∨ ¬ v 63 ∨ v 29
  c2809 : ¬ v 553 ∨ v 305
  c2810 : ¬ v 553 ∨ ¬ v 275 ∨ v 25
  c2811 : ¬ v 553 ∨ ¬ v 281 ∨ v 26
  c2812 : ¬ v 553 ∨ ¬ v 287 ∨ v 27
  c2813 : ¬ v 553 ∨ ¬ v 293 ∨ v 28
  c2814 : ¬ v 553 ∨ ¬ v 299 ∨ v 29
  c2815 : ¬ v 553 ∨ ¬ v 311 ∨ v 31
  c2816 : ¬ v 553 ∨ ¬ v 317 ∨ v 32
  c2817 : ¬ v 554 ∨ v 353
  c2818 : ¬ v 554 ∨ ¬ v 323 ∨ v 25
  c2819 : ¬ v 554 ∨ ¬ v 329 ∨ v 26
  c2820 : ¬ v 554 ∨ ¬ v 335 ∨ v 27
  c2821 : ¬ v 554 ∨ ¬ v 341 ∨ v 28
  c2822 : ¬ v 554 ∨ ¬ v 347 ∨ v 29
  c2823 : ¬ v 554 ∨ ¬ v 359 ∨ v 31
  c2824 : ¬ v 554 ∨ ¬ v 365 ∨ v 32
  c2825 : ¬ v 88 ∨ v 555 ∨ v 556 ∨ v 557 ∨ v 558
  c2826 : ¬ v 555 ∨ v 380
  c2827 : ¬ v 555 ∨ ¬ v 58
  c2828 : ¬ v 555 ∨ ¬ v 78
  c2829 : ¬ v 555 ∨ ¬ v 79
  c2834 : ¬ v 555 ∨ ¬ v 371 ∨ v 33
  c2835 : ¬ v 555 ∨ ¬ v 376 ∨ v 34
  c2836 : ¬ v 555 ∨ ¬ v 377 ∨ v 35
  c2837 : ¬ v 555 ∨ ¬ v 378 ∨ v 36
  c2838 : ¬ v 555 ∨ ¬ v 379 ∨ v 37
  c2840 : ¬ v 555 ∨ ¬ v 382 ∨ v 40
  c2841 : ¬ v 556 ∨ v 64
  c2843 : ¬ v 556 ∨ ¬ v 59 ∨ v 33
  c2844 : ¬ v 556 ∨ ¬ v 60 ∨ v 34
  c2845 : ¬ v 556 ∨ ¬ v 61 ∨ v 35
  c2846 : ¬ v 556 ∨ ¬ v 62 ∨ v 36
  c2847 : ¬ v 556 ∨ ¬ v 63 ∨ v 37

structure Input33 (v : Nat → Prop) : Prop where
  c2849 : ¬ v 556 ∨ ¬ v 66 ∨ v 40
  c2850 : ¬ v 557 ∨ v 305
  c2851 : ¬ v 557 ∨ ¬ v 275 ∨ v 33
  c2852 : ¬ v 557 ∨ ¬ v 281 ∨ v 34
  c2853 : ¬ v 557 ∨ ¬ v 287 ∨ v 35
  c2854 : ¬ v 557 ∨ ¬ v 293 ∨ v 36
  c2855 : ¬ v 557 ∨ ¬ v 299 ∨ v 37
  c2856 : ¬ v 557 ∨ ¬ v 311 ∨ v 39
  c2857 : ¬ v 557 ∨ ¬ v 317 ∨ v 40
  c2858 : ¬ v 558 ∨ v 353
  c2859 : ¬ v 558 ∨ ¬ v 323 ∨ v 33
  c2860 : ¬ v 558 ∨ ¬ v 329 ∨ v 34
  c2861 : ¬ v 558 ∨ ¬ v 335 ∨ v 35
  c2862 : ¬ v 558 ∨ ¬ v 341 ∨ v 36
  c2863 : ¬ v 558 ∨ ¬ v 347 ∨ v 37
  c2865 : ¬ v 558 ∨ ¬ v 365 ∨ v 40
  c2866 : ¬ v 89 ∨ v 559 ∨ v 560 ∨ v 561 ∨ v 562
  c2868 : ¬ v 559 ∨ ¬ v 58
  c2870 : ¬ v 559 ∨ ¬ v 79
  c2873 : ¬ v 559 ∨ ¬ v 82
  c2875 : ¬ v 559 ∨ ¬ v 371 ∨ v 41
  c2876 : ¬ v 559 ∨ ¬ v 376 ∨ v 42
  c2877 : ¬ v 559 ∨ ¬ v 377 ∨ v 43
  c2878 : ¬ v 559 ∨ ¬ v 378 ∨ v 44
  c2879 : ¬ v 559 ∨ ¬ v 379 ∨ v 45
  c2880 : ¬ v 559 ∨ ¬ v 381 ∨ v 47
  c2881 : ¬ v 559 ∨ ¬ v 382 ∨ v 48
  c2882 : ¬ v 560 ∨ v 64
  c2883 : ¬ v 560 ∨ ¬ v 82
  c2885 : ¬ v 560 ∨ ¬ v 60 ∨ v 42
  c2886 : ¬ v 560 ∨ ¬ v 61 ∨ v 43
  c2887 : ¬ v 560 ∨ ¬ v 62 ∨ v 44
  c2888 : ¬ v 560 ∨ ¬ v 63 ∨ v 45
  c2890 : ¬ v 560 ∨ ¬ v 66 ∨ v 48
  c2892 : ¬ v 561
  c2900 : ¬ v 562 ∨ v 353
  c2901 : ¬ v 562 ∨ ¬ v 323 ∨ v 41
  c2902 : ¬ v 562 ∨ ¬ v 329 ∨ v 42
  c2903 : ¬ v 562 ∨ ¬ v 335 ∨ v 43
  c2904 : ¬ v 562 ∨ ¬ v 341 ∨ v 44
  c2905 : ¬ v 562 ∨ ¬ v 347 ∨ v 45
  c2906 : ¬ v 562 ∨ ¬ v 359 ∨ v 47
  c2907 : ¬ v 562 ∨ ¬ v 365 ∨ v 48
  c2908 : ¬ v 90 ∨ v 563 ∨ v 564 ∨ v 565 ∨ v 566
  c2909 : ¬ v 563 ∨ v 380
  c2910 : ¬ v 563 ∨ ¬ v 58
  c2912 : ¬ v 563 ∨ ¬ v 79
  c2917 : ¬ v 563 ∨ ¬ v 371 ∨ v 49
  c2918 : ¬ v 563 ∨ ¬ v 376 ∨ v 50
  c2919 : ¬ v 563 ∨ ¬ v 377 ∨ v 51
  c2920 : ¬ v 563 ∨ ¬ v 378 ∨ v 52
  c2921 : ¬ v 563 ∨ ¬ v 379 ∨ v 53
  c2922 : ¬ v 563 ∨ ¬ v 381 ∨ v 55
  c2923 : ¬ v 563 ∨ ¬ v 382 ∨ v 56
  c2924 : ¬ v 564 ∨ v 64
  c2927 : ¬ v 564 ∨ ¬ v 60 ∨ v 50
  c2928 : ¬ v 564 ∨ ¬ v 61 ∨ v 51
  c2929 : ¬ v 564 ∨ ¬ v 62 ∨ v 52
  c2930 : ¬ v 564 ∨ ¬ v 63 ∨ v 53
  c2931 : ¬ v 564 ∨ ¬ v 65 ∨ v 55
  c2933 : ¬ v 565 ∨ v 305
  c2934 : ¬ v 565 ∨ ¬ v 275 ∨ v 49
  c2935 : ¬ v 565 ∨ ¬ v 281 ∨ v 50
  c2936 : ¬ v 565 ∨ ¬ v 287 ∨ v 51
  c2937 : ¬ v 565 ∨ ¬ v 293 ∨ v 52
  c2938 : ¬ v 565 ∨ ¬ v 299 ∨ v 53
  c2939 : ¬ v 565 ∨ ¬ v 311 ∨ v 55
  c2940 : ¬ v 565 ∨ ¬ v 317 ∨ v 56
  c2942 : ¬ v 566
  c2950 : v 381 ∨ v 65
  c2951 : v 381 ∨ ¬ v 58
  c2952 : v 381 ∨ ¬ v 78
  c2953 : v 381 ∨ ¬ v 79
  c2955 : v 381 ∨ ¬ v 81
  c2956 : v 381 ∨ ¬ v 82
  c2957 : v 381 ∨ ¬ v 83
  c2958 : ¬ v 91 ∨ v 567 ∨ v 568 ∨ v 569 ∨ v 570
  c2959 : ¬ v 567 ∨ v 381
  c2960 : ¬ v 567 ∨ ¬ v 58
  c2961 : ¬ v 567 ∨ ¬ v 78

structure Input34 (v : Nat → Prop) : Prop where
  c2963 : ¬ v 567 ∨ ¬ v 80
  c2964 : ¬ v 567 ∨ ¬ v 81
  c2965 : ¬ v 567 ∨ ¬ v 82
  c2966 : ¬ v 567 ∨ ¬ v 83
  c2967 : ¬ v 567 ∨ ¬ v 371 ∨ v 1
  c2969 : ¬ v 567 ∨ ¬ v 377 ∨ v 5
  c2970 : ¬ v 567 ∨ ¬ v 378 ∨ v 7
  c2971 : ¬ v 567 ∨ ¬ v 379 ∨ v 9
  c2972 : ¬ v 567 ∨ ¬ v 380 ∨ v 11
  c2974 : ¬ v 568 ∨ v 65
  c2975 : ¬ v 568 ∨ ¬ v 58
  c2976 : ¬ v 568 ∨ ¬ v 59 ∨ v 1
  c2978 : ¬ v 568 ∨ ¬ v 61 ∨ v 5
  c2979 : ¬ v 568 ∨ ¬ v 62 ∨ v 7
  c2980 : ¬ v 568 ∨ ¬ v 63 ∨ v 9
  c2981 : ¬ v 568 ∨ ¬ v 64 ∨ v 11
  c2982 : ¬ v 568 ∨ ¬ v 66 ∨ v 15
  c2983 : ¬ v 569 ∨ v 311
  c2984 : ¬ v 569 ∨ ¬ v 275 ∨ v 1
  c2986 : ¬ v 569 ∨ ¬ v 287 ∨ v 5
  c2987 : ¬ v 569 ∨ ¬ v 293 ∨ v 7
  c2988 : ¬ v 569 ∨ ¬ v 299 ∨ v 9
  c2989 : ¬ v 569 ∨ ¬ v 305 ∨ v 11
  c2990 : ¬ v 569 ∨ ¬ v 317 ∨ v 15
  c2991 : ¬ v 570 ∨ v 359
  c2992 : ¬ v 570 ∨ ¬ v 323 ∨ v 1
  c2995 : ¬ v 570 ∨ ¬ v 341 ∨ v 7
  c2996 : ¬ v 570 ∨ ¬ v 347 ∨ v 9
  c2997 : ¬ v 570 ∨ ¬ v 353 ∨ v 11
  c2998 : ¬ v 570 ∨ ¬ v 365 ∨ v 15
  c2999 : ¬ v 92 ∨ v 571 ∨ v 572 ∨ v 573 ∨ v 574
  c3000 : ¬ v 571 ∨ v 381
  c3001 : ¬ v 571 ∨ ¬ v 58
  c3003 : ¬ v 571 ∨ ¬ v 79
  c3005 : ¬ v 571 ∨ ¬ v 81
  c3006 : ¬ v 571 ∨ ¬ v 82
  c3007 : ¬ v 571 ∨ ¬ v 83
  c3008 : ¬ v 571 ∨ ¬ v 371 ∨ v 3
  c3009 : ¬ v 571 ∨ ¬ v 376 ∨ v 4
  c3011 : ¬ v 571 ∨ ¬ v 378 ∨ v 8
  c3012 : ¬ v 571 ∨ ¬ v 379 ∨ v 10
  c3013 : ¬ v 571 ∨ ¬ v 380 ∨ v 12
  c3014 : ¬ v 571 ∨ ¬ v 382 ∨ v 16
  c3015 : ¬ v 572 ∨ v 65
  c3016 : ¬ v 572 ∨ ¬ v 78
  c3017 : ¬ v 572 ∨ ¬ v 59 ∨ v 3
  c3018 : ¬ v 572 ∨ ¬ v 60 ∨ v 4
  c3019 : ¬ v 572 ∨ ¬ v 61 ∨ v 6
  c3020 : ¬ v 572 ∨ ¬ v 62 ∨ v 8
  c3021 : ¬ v 572 ∨ ¬ v 63 ∨ v 10
  c3022 : ¬ v 572 ∨ ¬ v 64 ∨ v 12
  c3023 : ¬ v 572 ∨ ¬ v 66 ∨ v 16
  c3024 : ¬ v 573 ∨ v 311
  c3025 : ¬ v 573 ∨ ¬ v 275 ∨ v 3
  c3026 : ¬ v 573 ∨ ¬ v 281 ∨ v 4
  c3027 : ¬ v 573 ∨ ¬ v 287 ∨ v 6
  c3028 : ¬ v 573 ∨ ¬ v 293 ∨ v 8
  c3029 : ¬ v 573 ∨ ¬ v 299 ∨ v 10
  c3030 : ¬ v 573 ∨ ¬ v 305 ∨ v 12
  c3031 : ¬ v 573 ∨ ¬ v 317 ∨ v 16
  c3032 : ¬ v 574 ∨ v 359
  c3033 : ¬ v 574 ∨ ¬ v 323 ∨ v 3
  c3034 : ¬ v 574 ∨ ¬ v 329 ∨ v 4
  c3036 : ¬ v 574 ∨ ¬ v 341 ∨ v 8
  c3037 : ¬ v 574 ∨ ¬ v 347 ∨ v 10
  c3038 : ¬ v 574 ∨ ¬ v 353 ∨ v 12
  c3039 : ¬ v 574 ∨ ¬ v 365 ∨ v 16
  c3040 : ¬ v 93 ∨ v 575 ∨ v 576 ∨ v 577 ∨ v 578
  c3041 : ¬ v 575 ∨ v 381
  c3042 : ¬ v 575 ∨ ¬ v 58
  c3043 : ¬ v 575 ∨ ¬ v 78
  c3044 : ¬ v 575 ∨ ¬ v 79
  c3045 : ¬ v 575 ∨ ¬ v 80
  c3046 : ¬ v 575 ∨ ¬ v 81
  c3047 : ¬ v 575 ∨ ¬ v 82
  c3048 : ¬ v 575 ∨ ¬ v 83
  c3049 : ¬ v 575 ∨ ¬ v 371 ∨ v 17
  c3050 : ¬ v 575 ∨ ¬ v 376 ∨ v 18
  c3051 : ¬ v 575 ∨ ¬ v 377 ∨ v 19
  c3052 : ¬ v 575 ∨ ¬ v 378 ∨ v 20

structure Input35 (v : Nat → Prop) : Prop where
  c3053 : ¬ v 575 ∨ ¬ v 379 ∨ v 21
  c3054 : ¬ v 575 ∨ ¬ v 380 ∨ v 22
  c3055 : ¬ v 575 ∨ ¬ v 382 ∨ v 24
  c3056 : ¬ v 576 ∨ v 65
  c3057 : ¬ v 576 ∨ ¬ v 79
  c3058 : ¬ v 576 ∨ ¬ v 59 ∨ v 17
  c3059 : ¬ v 576 ∨ ¬ v 60 ∨ v 18
  c3060 : ¬ v 576 ∨ ¬ v 61 ∨ v 19
  c3061 : ¬ v 576 ∨ ¬ v 62 ∨ v 20
  c3062 : ¬ v 576 ∨ ¬ v 63 ∨ v 21
  c3063 : ¬ v 576 ∨ ¬ v 64 ∨ v 22
  c3064 : ¬ v 576 ∨ ¬ v 66 ∨ v 24
  c3065 : ¬ v 577 ∨ v 311
  c3066 : ¬ v 577 ∨ ¬ v 275 ∨ v 17
  c3067 : ¬ v 577 ∨ ¬ v 281 ∨ v 18
  c3068 : ¬ v 577 ∨ ¬ v 287 ∨ v 19
  c3069 : ¬ v 577 ∨ ¬ v 293 ∨ v 20
  c3070 : ¬ v 577 ∨ ¬ v 299 ∨ v 21
  c3071 : ¬ v 577 ∨ ¬ v 305 ∨ v 22
  c3072 : ¬ v 577 ∨ ¬ v 317 ∨ v 24
  c3073 : ¬ v 578 ∨ v 359
  c3074 : ¬ v 578 ∨ ¬ v 323 ∨ v 17
  c3075 : ¬ v 578 ∨ ¬ v 329 ∨ v 18
  c3076 : ¬ v 578 ∨ ¬ v 335 ∨ v 19
  c3077 : ¬ v 578 ∨ ¬ v 341 ∨ v 20
  c3078 : ¬ v 578 ∨ ¬ v 347 ∨ v 21
  c3079 : ¬ v 578 ∨ ¬ v 353 ∨ v 22
  c3080 : ¬ v 578 ∨ ¬ v 365 ∨ v 24
  c3081 : ¬ v 94 ∨ v 579 ∨ v 580 ∨ v 581 ∨ v 582
  c3082 : ¬ v 579 ∨ v 381
  c3083 : ¬ v 579 ∨ ¬ v 58
  c3084 : ¬ v 579 ∨ ¬ v 78
  c3085 : ¬ v 579 ∨ ¬ v 79
  c3086 : ¬ v 579 ∨ ¬ v 80
  c3087 : ¬ v 579 ∨ ¬ v 81
  c3088 : ¬ v 579 ∨ ¬ v 82
  c3089 : ¬ v 579 ∨ ¬ v 83
  c3090 : ¬ v 579 ∨ ¬ v 371 ∨ v 25
  c3091 : ¬ v 579 ∨ ¬ v 376 ∨ v 26
  c3092 : ¬ v 579 ∨ ¬ v 377 ∨ v 27
  c3093 : ¬ v 579 ∨ ¬ v 378 ∨ v 28
  c3094 : ¬ v 579 ∨ ¬ v 379 ∨ v 29
  c3095 : ¬ v 579 ∨ ¬ v 380 ∨ v 30
  c3096 : ¬ v 579 ∨ ¬ v 382 ∨ v 32
  c3097 : ¬ v 580 ∨ v 65
  c3098 : ¬ v 580 ∨ ¬ v 80
  c3099 : ¬ v 580 ∨ ¬ v 59 ∨ v 25
  c3100 : ¬ v 580 ∨ ¬ v 60 ∨ v 26
  c3101 : ¬ v 580 ∨ ¬ v 61 ∨ v 27
  c3102 : ¬ v 580 ∨ ¬ v 62 ∨ v 28
  c3103 : ¬ v 580 ∨ ¬ v 63 ∨ v 29
  c3104 : ¬ v 580 ∨ ¬ v 64 ∨ v 30
  c3105 : ¬ v 580 ∨ ¬ v 66 ∨ v 32
  c3106 : ¬ v 581 ∨ v 311
  c3107 : ¬ v 581 ∨ ¬ v 275 ∨ v 25
  c3108 : ¬ v 581 ∨ ¬ v 281 ∨ v 26
  c3109 : ¬ v 581 ∨ ¬ v 287 ∨ v 27
  c3110 : ¬ v 581 ∨ ¬ v 293 ∨ v 28
  c3111 : ¬ v 581 ∨ ¬ v 299 ∨ v 29
  c3112 : ¬ v 581 ∨ ¬ v 305 ∨ v 30
  c3113 : ¬ v 581 ∨ ¬ v 317 ∨ v 32
  c3114 : ¬ v 582 ∨ v 359
  c3115 : ¬ v 582 ∨ ¬ v 323 ∨ v 25
  c3116 : ¬ v 582 ∨ ¬ v 329 ∨ v 26
  c3117 : ¬ v 582 ∨ ¬ v 335 ∨ v 27
  c3118 : ¬ v 582 ∨ ¬ v 341 ∨ v 28
  c3119 : ¬ v 582 ∨ ¬ v 347 ∨ v 29
  c3120 : ¬ v 582 ∨ ¬ v 353 ∨ v 30
  c3121 : ¬ v 582 ∨ ¬ v 365 ∨ v 32
  c3122 : ¬ v 95 ∨ v 583 ∨ v 584 ∨ v 585 ∨ v 586
  c3124 : ¬ v 583 ∨ ¬ v 58
  c3125 : ¬ v 583 ∨ ¬ v 78
  c3126 : ¬ v 583 ∨ ¬ v 79
  c3128 : ¬ v 583 ∨ ¬ v 81
  c3129 : ¬ v 583 ∨ ¬ v 82
  c3130 : ¬ v 583 ∨ ¬ v 83
  c3131 : ¬ v 583 ∨ ¬ v 371 ∨ v 33
  c3132 : ¬ v 583 ∨ ¬ v 376 ∨ v 34
  c3133 : ¬ v 583 ∨ ¬ v 377 ∨ v 35
  c3134 : ¬ v 583 ∨ ¬ v 378 ∨ v 36

structure Input36 (v : Nat → Prop) : Prop where
  c3135 : ¬ v 583 ∨ ¬ v 379 ∨ v 37
  c3136 : ¬ v 583 ∨ ¬ v 380 ∨ v 38
  c3137 : ¬ v 583 ∨ ¬ v 382 ∨ v 40
  c3138 : ¬ v 584 ∨ v 65
  c3139 : ¬ v 584 ∨ ¬ v 81
  c3140 : ¬ v 584 ∨ ¬ v 59 ∨ v 33
  c3141 : ¬ v 584 ∨ ¬ v 60 ∨ v 34
  c3142 : ¬ v 584 ∨ ¬ v 61 ∨ v 35
  c3143 : ¬ v 584 ∨ ¬ v 62 ∨ v 36
  c3144 : ¬ v 584 ∨ ¬ v 63 ∨ v 37
  c3145 : ¬ v 584 ∨ ¬ v 64 ∨ v 38
  c3146 : ¬ v 584 ∨ ¬ v 66 ∨ v 40
  c3147 : ¬ v 585 ∨ v 311
  c3148 : ¬ v 585 ∨ ¬ v 275 ∨ v 33
  c3149 : ¬ v 585 ∨ ¬ v 281 ∨ v 34
  c3150 : ¬ v 585 ∨ ¬ v 287 ∨ v 35
  c3151 : ¬ v 585 ∨ ¬ v 293 ∨ v 36
  c3152 : ¬ v 585 ∨ ¬ v 299 ∨ v 37
  c3153 : ¬ v 585 ∨ ¬ v 305 ∨ v 38
  c3154 : ¬ v 585 ∨ ¬ v 317 ∨ v 40
  c3155 : ¬ v 586 ∨ v 359
  c3156 : ¬ v 586 ∨ ¬ v 323 ∨ v 33
  c3157 : ¬ v 586 ∨ ¬ v 329 ∨ v 34
  c3158 : ¬ v 586 ∨ ¬ v 335 ∨ v 35
  c3159 : ¬ v 586 ∨ ¬ v 341 ∨ v 36
  c3160 : ¬ v 586 ∨ ¬ v 347 ∨ v 37
  c3161 : ¬ v 586 ∨ ¬ v 353 ∨ v 38
  c3162 : ¬ v 586 ∨ ¬ v 365 ∨ v 40
  c3163 : ¬ v 96 ∨ v 587 ∨ v 588 ∨ v 589 ∨ v 590
  c3164 : ¬ v 587 ∨ v 381
  c3165 : ¬ v 587 ∨ ¬ v 58
  c3166 : ¬ v 587 ∨ ¬ v 78
  c3167 : ¬ v 587 ∨ ¬ v 79
  c3169 : ¬ v 587 ∨ ¬ v 81
  c3171 : ¬ v 587 ∨ ¬ v 83
  c3172 : ¬ v 587 ∨ ¬ v 371 ∨ v 41
  c3173 : ¬ v 587 ∨ ¬ v 376 ∨ v 42
  c3174 : ¬ v 587 ∨ ¬ v 377 ∨ v 43
  c3175 : ¬ v 587 ∨ ¬ v 378 ∨ v 44
  c3176 : ¬ v 587 ∨ ¬ v 379 ∨ v 45
  c3177 : ¬ v 587 ∨ ¬ v 380 ∨ v 46
  c3179 : ¬ v 588 ∨ v 65
  c3180 : ¬ v 588 ∨ ¬ v 82
  c3181 : ¬ v 588 ∨ ¬ v 59 ∨ v 41
  c3182 : ¬ v 588 ∨ ¬ v 60 ∨ v 42
  c3183 : ¬ v 588 ∨ ¬ v 61 ∨ v 43
  c3184 : ¬ v 588 ∨ ¬ v 62 ∨ v 44
  c3185 : ¬ v 588 ∨ ¬ v 63 ∨ v 45
  c3186 : ¬ v 588 ∨ ¬ v 64 ∨ v 46
  c3187 : ¬ v 588 ∨ ¬ v 66 ∨ v 48
  c3189 : ¬ v 589
  c3197 : ¬ v 590 ∨ v 359
  c3198 : ¬ v 590 ∨ ¬ v 323 ∨ v 41
  c3199 : ¬ v 590 ∨ ¬ v 329 ∨ v 42
  c3200 : ¬ v 590 ∨ ¬ v 335 ∨ v 43
  c3201 : ¬ v 590 ∨ ¬ v 341 ∨ v 44
  c3202 : ¬ v 590 ∨ ¬ v 347 ∨ v 45
  c3203 : ¬ v 590 ∨ ¬ v 353 ∨ v 46
  c3204 : ¬ v 590 ∨ ¬ v 365 ∨ v 48
  c3205 : ¬ v 97 ∨ v 591 ∨ v 592 ∨ v 593 ∨ v 594
  c3206 : ¬ v 591 ∨ v 381
  c3207 : ¬ v 591 ∨ ¬ v 58
  c3208 : ¬ v 591 ∨ ¬ v 78
  c3209 : ¬ v 591 ∨ ¬ v 79
  c3211 : ¬ v 591 ∨ ¬ v 81
  c3214 : ¬ v 591 ∨ ¬ v 371 ∨ v 49
  c3215 : ¬ v 591 ∨ ¬ v 376 ∨ v 50
  c3216 : ¬ v 591 ∨ ¬ v 377 ∨ v 51
  c3217 : ¬ v 591 ∨ ¬ v 378 ∨ v 52
  c3218 : ¬ v 591 ∨ ¬ v 379 ∨ v 53
  c3219 : ¬ v 591 ∨ ¬ v 380 ∨ v 54
  c3220 : ¬ v 591 ∨ ¬ v 382 ∨ v 56
  c3221 : ¬ v 592 ∨ v 65
  c3222 : ¬ v 592 ∨ ¬ v 83
  c3223 : ¬ v 592 ∨ ¬ v 59 ∨ v 49
  c3224 : ¬ v 592 ∨ ¬ v 60 ∨ v 50
  c3225 : ¬ v 592 ∨ ¬ v 61 ∨ v 51
  c3226 : ¬ v 592 ∨ ¬ v 62 ∨ v 52
  c3227 : ¬ v 592 ∨ ¬ v 63 ∨ v 53
  c3228 : ¬ v 592 ∨ ¬ v 64 ∨ v 54

structure Input37 (v : Nat → Prop) : Prop where
  c3229 : ¬ v 592 ∨ ¬ v 66 ∨ v 56
  c3230 : ¬ v 593 ∨ v 311
  c3231 : ¬ v 593 ∨ ¬ v 275 ∨ v 49
  c3232 : ¬ v 593 ∨ ¬ v 281 ∨ v 50
  c3233 : ¬ v 593 ∨ ¬ v 287 ∨ v 51
  c3234 : ¬ v 593 ∨ ¬ v 293 ∨ v 52
  c3235 : ¬ v 593 ∨ ¬ v 299 ∨ v 53
  c3236 : ¬ v 593 ∨ ¬ v 305 ∨ v 54
  c3237 : ¬ v 593 ∨ ¬ v 317 ∨ v 56
  c3239 : ¬ v 594
  c3247 : v 382 ∨ v 66
  c3248 : v 382 ∨ ¬ v 58
  c3249 : v 382 ∨ ¬ v 78
  c3250 : v 382 ∨ ¬ v 79
  c3251 : v 382 ∨ ¬ v 80
  c3252 : v 382 ∨ ¬ v 81
  c3253 : v 382 ∨ ¬ v 82
  c3254 : v 382 ∨ ¬ v 83
  c3255 : ¬ v 98 ∨ v 595 ∨ v 596 ∨ v 597 ∨ v 598
  c3256 : ¬ v 595 ∨ v 382
  c3258 : ¬ v 595 ∨ ¬ v 78
  c3260 : ¬ v 595 ∨ ¬ v 80
  c3261 : ¬ v 595 ∨ ¬ v 81
  c3264 : ¬ v 595 ∨ ¬ v 371 ∨ v 1
  c3266 : ¬ v 595 ∨ ¬ v 377 ∨ v 5
  c3267 : ¬ v 595 ∨ ¬ v 378 ∨ v 7
  c3268 : ¬ v 595 ∨ ¬ v 379 ∨ v 9
  c3269 : ¬ v 595 ∨ ¬ v 380 ∨ v 11
  c3271 : ¬ v 596 ∨ v 66
  c3273 : ¬ v 596 ∨ ¬ v 59 ∨ v 1
  c3275 : ¬ v 596 ∨ ¬ v 61 ∨ v 5
  c3276 : ¬ v 596 ∨ ¬ v 62 ∨ v 7
  c3277 : ¬ v 596 ∨ ¬ v 63 ∨ v 9
  c3278 : ¬ v 596 ∨ ¬ v 64 ∨ v 11
  c3280 : ¬ v 597 ∨ v 317
  c3281 : ¬ v 597 ∨ ¬ v 275 ∨ v 1
  c3283 : ¬ v 597 ∨ ¬ v 287 ∨ v 5
  c3284 : ¬ v 597 ∨ ¬ v 293 ∨ v 7
  c3286 : ¬ v 597 ∨ ¬ v 305 ∨ v 11
  c3288 : ¬ v 598 ∨ v 365
  c3289 : ¬ v 598 ∨ ¬ v 323 ∨ v 1
  c3292 : ¬ v 598 ∨ ¬ v 341 ∨ v 7
  c3294 : ¬ v 598 ∨ ¬ v 353 ∨ v 11
  c3296 : ¬ v 99 ∨ v 599 ∨ v 600 ∨ v 601 ∨ v 602
  c3297 : ¬ v 599 ∨ v 382
  c3298 : ¬ v 599 ∨ ¬ v 58
  c3300 : ¬ v 599 ∨ ¬ v 79
  c3305 : ¬ v 599 ∨ ¬ v 371 ∨ v 3
  c3306 : ¬ v 599 ∨ ¬ v 376 ∨ v 4
  c3307 : ¬ v 599 ∨ ¬ v 377 ∨ v 6
  c3308 : ¬ v 599 ∨ ¬ v 378 ∨ v 8
  c3309 : ¬ v 599 ∨ ¬ v 379 ∨ v 10
  c3312 : ¬ v 600 ∨ v 66
  c3315 : ¬ v 600 ∨ ¬ v 60 ∨ v 4
  c3316 : ¬ v 600 ∨ ¬ v 61 ∨ v 6
  c3317 : ¬ v 600 ∨ ¬ v 62 ∨ v 8
  c3318 : ¬ v 600 ∨ ¬ v 63 ∨ v 10
  c3319 : ¬ v 600 ∨ ¬ v 64 ∨ v 12
  c3320 : ¬ v 600 ∨ ¬ v 65 ∨ v 14
  c3321 : ¬ v 601 ∨ v 317
  c3322 : ¬ v 601 ∨ ¬ v 275 ∨ v 3
  c3323 : ¬ v 601 ∨ ¬ v 281 ∨ v 4
  c3324 : ¬ v 601 ∨ ¬ v 287 ∨ v 6
  c3325 : ¬ v 601 ∨ ¬ v 293 ∨ v 8
  c3326 : ¬ v 601 ∨ ¬ v 299 ∨ v 10
  c3327 : ¬ v 601 ∨ ¬ v 305 ∨ v 12
  c3328 : ¬ v 601 ∨ ¬ v 311 ∨ v 14
  c3329 : ¬ v 602 ∨ v 365
  c3330 : ¬ v 602 ∨ ¬ v 323 ∨ v 3
  c3331 : ¬ v 602 ∨ ¬ v 329 ∨ v 4
  c3332 : ¬ v 602 ∨ ¬ v 335 ∨ v 6
  c3333 : ¬ v 602 ∨ ¬ v 341 ∨ v 8
  c3334 : ¬ v 602 ∨ ¬ v 347 ∨ v 10
  c3335 : ¬ v 602 ∨ ¬ v 353 ∨ v 12
  c3336 : ¬ v 602 ∨ ¬ v 359 ∨ v 14
  c3337 : ¬ v 100 ∨ v 603 ∨ v 604 ∨ v 605 ∨ v 606
  c3338 : ¬ v 603 ∨ v 382
  c3339 : ¬ v 603 ∨ ¬ v 58
  c3340 : ¬ v 603 ∨ ¬ v 78
  c3341 : ¬ v 603 ∨ ¬ v 79

structure Input38 (v : Nat → Prop) : Prop where
  c3344 : ¬ v 603 ∨ ¬ v 82
  c3346 : ¬ v 603 ∨ ¬ v 371 ∨ v 17
  c3347 : ¬ v 603 ∨ ¬ v 376 ∨ v 18
  c3348 : ¬ v 603 ∨ ¬ v 377 ∨ v 19
  c3349 : ¬ v 603 ∨ ¬ v 378 ∨ v 20
  c3350 : ¬ v 603 ∨ ¬ v 379 ∨ v 21
  c3351 : ¬ v 603 ∨ ¬ v 380 ∨ v 22
  c3352 : ¬ v 603 ∨ ¬ v 381 ∨ v 23
  c3353 : ¬ v 604 ∨ v 66
  c3354 : ¬ v 604 ∨ ¬ v 79
  c3355 : ¬ v 604 ∨ ¬ v 59 ∨ v 17
  c3356 : ¬ v 604 ∨ ¬ v 60 ∨ v 18
  c3357 : ¬ v 604 ∨ ¬ v 61 ∨ v 19
  c3358 : ¬ v 604 ∨ ¬ v 62 ∨ v 20
  c3359 : ¬ v 604 ∨ ¬ v 63 ∨ v 21
  c3360 : ¬ v 604 ∨ ¬ v 64 ∨ v 22
  c3361 : ¬ v 604 ∨ ¬ v 65 ∨ v 23
  c3362 : ¬ v 605 ∨ v 317
  c3363 : ¬ v 605 ∨ ¬ v 275 ∨ v 17
  c3364 : ¬ v 605 ∨ ¬ v 281 ∨ v 18
  c3365 : ¬ v 605 ∨ ¬ v 287 ∨ v 19
  c3366 : ¬ v 605 ∨ ¬ v 293 ∨ v 20
  c3367 : ¬ v 605 ∨ ¬ v 299 ∨ v 21
  c3368 : ¬ v 605 ∨ ¬ v 305 ∨ v 22
  c3369 : ¬ v 605 ∨ ¬ v 311 ∨ v 23
  c3370 : ¬ v 606 ∨ v 365
  c3371 : ¬ v 606 ∨ ¬ v 323 ∨ v 17
  c3372 : ¬ v 606 ∨ ¬ v 329 ∨ v 18
  c3373 : ¬ v 606 ∨ ¬ v 335 ∨ v 19
  c3374 : ¬ v 606 ∨ ¬ v 341 ∨ v 20
  c3375 : ¬ v 606 ∨ ¬ v 347 ∨ v 21
  c3376 : ¬ v 606 ∨ ¬ v 353 ∨ v 22
  c3377 : ¬ v 606 ∨ ¬ v 359 ∨ v 23
  c3378 : ¬ v 101 ∨ v 607 ∨ v 608 ∨ v 609 ∨ v 610
  c3379 : ¬ v 607 ∨ v 382
  c3380 : ¬ v 607 ∨ ¬ v 58
  c3381 : ¬ v 607 ∨ ¬ v 78
  c3382 : ¬ v 607 ∨ ¬ v 79
  c3383 : ¬ v 607 ∨ ¬ v 80
  c3384 : ¬ v 607 ∨ ¬ v 81
  c3385 : ¬ v 607 ∨ ¬ v 82
  c3386 : ¬ v 607 ∨ ¬ v 83
  c3387 : ¬ v 607 ∨ ¬ v 371 ∨ v 25
  c3388 : ¬ v 607 ∨ ¬ v 376 ∨ v 26
  c3389 : ¬ v 607 ∨ ¬ v 377 ∨ v 27
  c3390 : ¬ v 607 ∨ ¬ v 378 ∨ v 28
  c3392 : ¬ v 607 ∨ ¬ v 380 ∨ v 30
  c3393 : ¬ v 607 ∨ ¬ v 381 ∨ v 31
  c3394 : ¬ v 608 ∨ v 66
  c3395 : ¬ v 608 ∨ ¬ v 80
  c3396 : ¬ v 608 ∨ ¬ v 59 ∨ v 25
  c3397 : ¬ v 608 ∨ ¬ v 60 ∨ v 26
  c3398 : ¬ v 608 ∨ ¬ v 61 ∨ v 27
  c3399 : ¬ v 608 ∨ ¬ v 62 ∨ v 28
  c3400 : ¬ v 608 ∨ ¬ v 63 ∨ v 29
  c3401 : ¬ v 608 ∨ ¬ v 64 ∨ v 30
  c3402 : ¬ v 608 ∨ ¬ v 65 ∨ v 31
  c3403 : ¬ v 609 ∨ v 317
  c3404 : ¬ v 609 ∨ ¬ v 275 ∨ v 25
  c3405 : ¬ v 609 ∨ ¬ v 281 ∨ v 26
  c3406 : ¬ v 609 ∨ ¬ v 287 ∨ v 27
  c3407 : ¬ v 609 ∨ ¬ v 293 ∨ v 28
  c3408 : ¬ v 609 ∨ ¬ v 299 ∨ v 29
  c3409 : ¬ v 609 ∨ ¬ v 305 ∨ v 30
  c3410 : ¬ v 609 ∨ ¬ v 311 ∨ v 31
  c3411 : ¬ v 610 ∨ v 365
  c3412 : ¬ v 610 ∨ ¬ v 323 ∨ v 25
  c3413 : ¬ v 610 ∨ ¬ v 329 ∨ v 26
  c3414 : ¬ v 610 ∨ ¬ v 335 ∨ v 27
  c3415 : ¬ v 610 ∨ ¬ v 341 ∨ v 28
  c3416 : ¬ v 610 ∨ ¬ v 347 ∨ v 29
  c3417 : ¬ v 610 ∨ ¬ v 353 ∨ v 30
  c3418 : ¬ v 610 ∨ ¬ v 359 ∨ v 31
  c3419 : ¬ v 102 ∨ v 611 ∨ v 612 ∨ v 613 ∨ v 614
  c3420 : ¬ v 611 ∨ v 382
  c3421 : ¬ v 611 ∨ ¬ v 58
  c3422 : ¬ v 611 ∨ ¬ v 78
  c3423 : ¬ v 611 ∨ ¬ v 79
  c3424 : ¬ v 611 ∨ ¬ v 80
  c3425 : ¬ v 611 ∨ ¬ v 81

structure Input39 (v : Nat → Prop) : Prop where
  c3426 : ¬ v 611 ∨ ¬ v 82
  c3427 : ¬ v 611 ∨ ¬ v 83
  c3428 : ¬ v 611 ∨ ¬ v 371 ∨ v 33
  c3429 : ¬ v 611 ∨ ¬ v 376 ∨ v 34
  c3430 : ¬ v 611 ∨ ¬ v 377 ∨ v 35
  c3431 : ¬ v 611 ∨ ¬ v 378 ∨ v 36
  c3432 : ¬ v 611 ∨ ¬ v 379 ∨ v 37
  c3433 : ¬ v 611 ∨ ¬ v 380 ∨ v 38
  c3434 : ¬ v 611 ∨ ¬ v 381 ∨ v 39
  c3435 : ¬ v 612 ∨ v 66
  c3436 : ¬ v 612 ∨ ¬ v 81
  c3437 : ¬ v 612 ∨ ¬ v 59 ∨ v 33
  c3438 : ¬ v 612 ∨ ¬ v 60 ∨ v 34
  c3439 : ¬ v 612 ∨ ¬ v 61 ∨ v 35
  c3440 : ¬ v 612 ∨ ¬ v 62 ∨ v 36
  c3441 : ¬ v 612 ∨ ¬ v 63 ∨ v 37
  c3442 : ¬ v 612 ∨ ¬ v 64 ∨ v 38
  c3443 : ¬ v 612 ∨ ¬ v 65 ∨ v 39
  c3444 : ¬ v 613 ∨ v 317
  c3445 : ¬ v 613 ∨ ¬ v 275 ∨ v 33
  c3446 : ¬ v 613 ∨ ¬ v 281 ∨ v 34
  c3447 : ¬ v 613 ∨ ¬ v 287 ∨ v 35
  c3448 : ¬ v 613 ∨ ¬ v 293 ∨ v 36
  c3449 : ¬ v 613 ∨ ¬ v 299 ∨ v 37
  c3450 : ¬ v 613 ∨ ¬ v 305 ∨ v 38
  c3451 : ¬ v 613 ∨ ¬ v 311 ∨ v 39
  c3452 : ¬ v 614 ∨ v 365
  c3453 : ¬ v 614 ∨ ¬ v 323 ∨ v 33
  c3454 : ¬ v 614 ∨ ¬ v 329 ∨ v 34
  c3455 : ¬ v 614 ∨ ¬ v 335 ∨ v 35
  c3456 : ¬ v 614 ∨ ¬ v 341 ∨ v 36
  c3457 : ¬ v 614 ∨ ¬ v 347 ∨ v 37
  c3458 : ¬ v 614 ∨ ¬ v 353 ∨ v 38
  c3459 : ¬ v 614 ∨ ¬ v 359 ∨ v 39
  c3460 : ¬ v 103 ∨ v 615 ∨ v 616 ∨ v 617 ∨ v 618
  c3461 : ¬ v 615 ∨ v 382
  c3462 : ¬ v 615 ∨ ¬ v 58
  c3463 : ¬ v 615 ∨ ¬ v 78
  c3464 : ¬ v 615 ∨ ¬ v 79
  c3466 : ¬ v 615 ∨ ¬ v 81
  c3469 : ¬ v 615 ∨ ¬ v 371 ∨ v 41
  c3470 : ¬ v 615 ∨ ¬ v 376 ∨ v 42
  c3471 : ¬ v 615 ∨ ¬ v 377 ∨ v 43
  c3472 : ¬ v 615 ∨ ¬ v 378 ∨ v 44
  c3473 : ¬ v 615 ∨ ¬ v 379 ∨ v 45
  c3476 : ¬ v 616 ∨ v 66
  c3477 : ¬ v 616 ∨ ¬ v 82
  c3478 : ¬ v 616 ∨ ¬ v 59 ∨ v 41
  c3479 : ¬ v 616 ∨ ¬ v 60 ∨ v 42
  c3480 : ¬ v 616 ∨ ¬ v 61 ∨ v 43
  c3481 : ¬ v 616 ∨ ¬ v 62 ∨ v 44
  c3482 : ¬ v 616 ∨ ¬ v 63 ∨ v 45
  c3483 : ¬ v 616 ∨ ¬ v 64 ∨ v 46
  c3486 : ¬ v 617
  c3494 : ¬ v 618 ∨ v 365
  c3495 : ¬ v 618 ∨ ¬ v 323 ∨ v 41
  c3496 : ¬ v 618 ∨ ¬ v 329 ∨ v 42
  c3497 : ¬ v 618 ∨ ¬ v 335 ∨ v 43
  c3498 : ¬ v 618 ∨ ¬ v 341 ∨ v 44
  c3499 : ¬ v 618 ∨ ¬ v 347 ∨ v 45
  c3500 : ¬ v 618 ∨ ¬ v 353 ∨ v 46
  c3502 : ¬ v 104 ∨ v 619 ∨ v 620 ∨ v 621 ∨ v 622
  c3504 : ¬ v 619 ∨ ¬ v 58
  c3505 : ¬ v 619 ∨ ¬ v 78
  c3506 : ¬ v 619 ∨ ¬ v 79
  c3508 : ¬ v 619 ∨ ¬ v 81
  c3510 : ¬ v 619 ∨ ¬ v 83
  c3511 : ¬ v 619 ∨ ¬ v 371 ∨ v 49
  c3512 : ¬ v 619 ∨ ¬ v 376 ∨ v 50
  c3513 : ¬ v 619 ∨ ¬ v 377 ∨ v 51
  c3514 : ¬ v 619 ∨ ¬ v 378 ∨ v 52
  c3515 : ¬ v 619 ∨ ¬ v 379 ∨ v 53
  c3518 : ¬ v 620 ∨ v 66
  c3519 : ¬ v 620 ∨ ¬ v 83
  c3520 : ¬ v 620 ∨ ¬ v 59 ∨ v 49
  c3521 : ¬ v 620 ∨ ¬ v 60 ∨ v 50
  c3522 : ¬ v 620 ∨ ¬ v 61 ∨ v 51
  c3523 : ¬ v 620 ∨ ¬ v 62 ∨ v 52
  c3524 : ¬ v 620 ∨ ¬ v 63 ∨ v 53
  c3525 : ¬ v 620 ∨ ¬ v 64 ∨ v 54

structure Input40 (v : Nat → Prop) : Prop where
  c3526 : ¬ v 620 ∨ ¬ v 65 ∨ v 55
  c3527 : ¬ v 621 ∨ v 317
  c3528 : ¬ v 621 ∨ ¬ v 275 ∨ v 49
  c3529 : ¬ v 621 ∨ ¬ v 281 ∨ v 50
  c3530 : ¬ v 621 ∨ ¬ v 287 ∨ v 51
  c3531 : ¬ v 621 ∨ ¬ v 293 ∨ v 52
  c3532 : ¬ v 621 ∨ ¬ v 299 ∨ v 53
  c3533 : ¬ v 621 ∨ ¬ v 305 ∨ v 54
  c3534 : ¬ v 621 ∨ ¬ v 311 ∨ v 55
  c3536 : ¬ v 622
  c3549 : ¬ v 67 ∨ ¬ v 135 ∨ ¬ v 375 ∨ ¬ v 413
  c3550 : ¬ v 68 ∨ ¬ v 135
  c3552 : ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 374 ∨ ¬ v 411
  c3554 : ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 374 ∨ ¬ v 412
  c3555 : ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 375 ∨ ¬ v 412
  c3556 : ¬ v 68 ∨ ¬ v 136 ∨ ¬ v 375 ∨ ¬ v 413
  c3557 : ¬ v 69 ∨ ¬ v 135
  c3558 : ¬ v 69 ∨ ¬ v 136
  c3559 : ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 373 ∨ ¬ v 411
  c3560 : ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 374 ∨ ¬ v 411
  c3561 : ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 375 ∨ ¬ v 411
  c3562 : ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 374 ∨ ¬ v 412
  c3563 : ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 375 ∨ ¬ v 412
  c3564 : ¬ v 69 ∨ ¬ v 137 ∨ ¬ v 375 ∨ ¬ v 413
  c3565 : ¬ v 70 ∨ ¬ v 135
  c3566 : ¬ v 70 ∨ ¬ v 136
  c3567 : ¬ v 70 ∨ ¬ v 137
  c3568 : ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 373 ∨ ¬ v 411
  c3569 : ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 374 ∨ ¬ v 411
  c3570 : ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 375 ∨ ¬ v 411
  c3571 : ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 374 ∨ ¬ v 412
  c3572 : ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 375 ∨ ¬ v 412
  c3573 : ¬ v 70 ∨ ¬ v 138 ∨ ¬ v 375 ∨ ¬ v 413
  c3574 : ¬ v 71 ∨ ¬ v 135
  c3575 : ¬ v 71 ∨ ¬ v 136
  c3576 : ¬ v 71 ∨ ¬ v 137
  c3577 : ¬ v 71 ∨ ¬ v 138
  c3587 : ¬ v 67 ∨ ¬ v 170 ∨ ¬ v 374 ∨ ¬ v 444
  c3588 : ¬ v 67 ∨ ¬ v 170 ∨ ¬ v 375 ∨ ¬ v 444
  c3589 : ¬ v 67 ∨ ¬ v 170 ∨ ¬ v 375 ∨ ¬ v 445
  c3590 : ¬ v 68 ∨ ¬ v 170
  c3596 : ¬ v 68 ∨ ¬ v 171 ∨ ¬ v 375 ∨ ¬ v 445
  c3597 : ¬ v 69 ∨ ¬ v 170
  c3598 : ¬ v 69 ∨ ¬ v 171
  c3599 : ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 373 ∨ ¬ v 443
  c3600 : ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 374 ∨ ¬ v 443
  c3601 : ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 375 ∨ ¬ v 443
  c3602 : ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 374 ∨ ¬ v 444
  c3603 : ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 375 ∨ ¬ v 444
  c3604 : ¬ v 69 ∨ ¬ v 172 ∨ ¬ v 375 ∨ ¬ v 445
  c3605 : ¬ v 70 ∨ ¬ v 170
  c3606 : ¬ v 70 ∨ ¬ v 171
  c3607 : ¬ v 70 ∨ ¬ v 172
  c3608 : ¬ v 70 ∨ ¬ v 173 ∨ ¬ v 373 ∨ ¬ v 443
  c3609 : ¬ v 70 ∨ ¬ v 173 ∨ ¬ v 374 ∨ ¬ v 443
  c3610 : ¬ v 70 ∨ ¬ v 173 ∨ ¬ v 375 ∨ ¬ v 443
  c3611 : ¬ v 70 ∨ ¬ v 173 ∨ ¬ v 374 ∨ ¬ v 444
  c3612 : ¬ v 70 ∨ ¬ v 173 ∨ ¬ v 375 ∨ ¬ v 444
  c3614 : ¬ v 71 ∨ ¬ v 170
  c3615 : ¬ v 71 ∨ ¬ v 171
  c3616 : ¬ v 71 ∨ ¬ v 172
  c3617 : ¬ v 71 ∨ ¬ v 173
  c3636 : ¬ v 68 ∨ ¬ v 206 ∨ ¬ v 375 ∨ ¬ v 477
  c3637 : ¬ v 69 ∨ ¬ v 205
  c3638 : ¬ v 69 ∨ ¬ v 206
  c3643 : ¬ v 69 ∨ ¬ v 207 ∨ ¬ v 375 ∨ ¬ v 476
  c3646 : ¬ v 70 ∨ ¬ v 206
  c3647 : ¬ v 70 ∨ ¬ v 207
  c3651 : ¬ v 70 ∨ ¬ v 208 ∨ ¬ v 374 ∨ ¬ v 476
  c3652 : ¬ v 70 ∨ ¬ v 208 ∨ ¬ v 375 ∨ ¬ v 476
  c3656 : ¬ v 71 ∨ ¬ v 207
  c3657 : ¬ v 71 ∨ ¬ v 208
  c3677 : ¬ v 69 ∨ ¬ v 240
  c3678 : ¬ v 69 ∨ ¬ v 241
  c3686 : ¬ v 70 ∨ ¬ v 241
  c3687 : ¬ v 70 ∨ ¬ v 242
  c3691 : ¬ v 70 ∨ ¬ v 243 ∨ ¬ v 374 ∨ ¬ v 508
  c3697 : ¬ v 71 ∨ ¬ v 243
  c3709 : ¬ v 135 ∨ ¬ v 170 ∨ ¬ v 414 ∨ ¬ v 445
  c3710 : ¬ v 136 ∨ ¬ v 170

structure Input41 (v : Nat → Prop) : Prop where
  c3716 : ¬ v 136 ∨ ¬ v 171 ∨ ¬ v 414 ∨ ¬ v 445
  c3717 : ¬ v 137 ∨ ¬ v 170
  c3718 : ¬ v 137 ∨ ¬ v 171
  c3719 : ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 412 ∨ ¬ v 443
  c3720 : ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 413 ∨ ¬ v 443
  c3721 : ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 414 ∨ ¬ v 443
  c3722 : ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 413 ∨ ¬ v 444
  c3723 : ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 414 ∨ ¬ v 444
  c3724 : ¬ v 137 ∨ ¬ v 172 ∨ ¬ v 414 ∨ ¬ v 445
  c3725 : ¬ v 138 ∨ ¬ v 170
  c3726 : ¬ v 138 ∨ ¬ v 171
  c3727 : ¬ v 138 ∨ ¬ v 172
  c3728 : ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 412 ∨ ¬ v 443
  c3729 : ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 413 ∨ ¬ v 443
  c3730 : ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 414 ∨ ¬ v 443
  c3731 : ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 413 ∨ ¬ v 444
  c3732 : ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 414 ∨ ¬ v 444
  c3733 : ¬ v 138 ∨ ¬ v 173 ∨ ¬ v 414 ∨ ¬ v 445
  c3734 : ¬ v 139 ∨ ¬ v 170
  c3735 : ¬ v 139 ∨ ¬ v 171
  c3736 : ¬ v 139 ∨ ¬ v 172
  c3737 : ¬ v 139 ∨ ¬ v 173
  c3750 : ¬ v 136 ∨ ¬ v 205
  c3756 : ¬ v 136 ∨ ¬ v 206 ∨ ¬ v 414 ∨ ¬ v 477
  c3757 : ¬ v 137 ∨ ¬ v 205
  c3758 : ¬ v 137 ∨ ¬ v 206
  c3762 : ¬ v 137 ∨ ¬ v 207 ∨ ¬ v 413 ∨ ¬ v 476
  c3764 : ¬ v 137 ∨ ¬ v 207 ∨ ¬ v 414 ∨ ¬ v 477
  c3765 : ¬ v 138 ∨ ¬ v 205
  c3766 : ¬ v 138 ∨ ¬ v 206
  c3767 : ¬ v 138 ∨ ¬ v 207
  c3768 : ¬ v 138 ∨ ¬ v 208 ∨ ¬ v 412 ∨ ¬ v 475
  c3770 : ¬ v 138 ∨ ¬ v 208 ∨ ¬ v 414 ∨ ¬ v 475
  c3771 : ¬ v 138 ∨ ¬ v 208 ∨ ¬ v 413 ∨ ¬ v 476
  c3772 : ¬ v 138 ∨ ¬ v 208 ∨ ¬ v 414 ∨ ¬ v 476
  c3773 : ¬ v 138 ∨ ¬ v 208 ∨ ¬ v 414 ∨ ¬ v 477
  c3777 : ¬ v 139 ∨ ¬ v 208
  c3790 : ¬ v 136 ∨ ¬ v 240
  c3796 : ¬ v 136 ∨ ¬ v 241 ∨ ¬ v 414 ∨ ¬ v 509
  c3798 : ¬ v 137 ∨ ¬ v 241
  c3806 : ¬ v 138 ∨ ¬ v 241
  c3807 : ¬ v 138 ∨ ¬ v 242
  c3830 : ¬ v 171 ∨ ¬ v 205
  c3836 : ¬ v 171 ∨ ¬ v 206 ∨ ¬ v 446 ∨ ¬ v 477
  c3837 : ¬ v 172 ∨ ¬ v 205
  c3838 : ¬ v 172 ∨ ¬ v 206
  c3842 : ¬ v 172 ∨ ¬ v 207 ∨ ¬ v 445 ∨ ¬ v 476
  c3843 : ¬ v 172 ∨ ¬ v 207 ∨ ¬ v 446 ∨ ¬ v 476
  c3844 : ¬ v 172 ∨ ¬ v 207 ∨ ¬ v 446 ∨ ¬ v 477
  c3845 : ¬ v 173 ∨ ¬ v 205
  c3846 : ¬ v 173 ∨ ¬ v 206
  c3847 : ¬ v 173 ∨ ¬ v 207
  c3848 : ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 444 ∨ ¬ v 475
  c3849 : ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 445 ∨ ¬ v 475
  c3850 : ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 446 ∨ ¬ v 475
  c3851 : ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 445 ∨ ¬ v 476
  c3852 : ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 446 ∨ ¬ v 476
  c3853 : ¬ v 173 ∨ ¬ v 208 ∨ ¬ v 446 ∨ ¬ v 477
  c3854 : ¬ v 174 ∨ ¬ v 205
  c3855 : ¬ v 174 ∨ ¬ v 206
  c3856 : ¬ v 174 ∨ ¬ v 207
  c3857 : ¬ v 174 ∨ ¬ v 208
  c3858 : ¬ v 174 ∨ ¬ v 209 ∨ ¬ v 444 ∨ ¬ v 475
  c3859 : ¬ v 174 ∨ ¬ v 209 ∨ ¬ v 445 ∨ ¬ v 475
  c3860 : ¬ v 174 ∨ ¬ v 209 ∨ ¬ v 446 ∨ ¬ v 475
  c3861 : ¬ v 174 ∨ ¬ v 209 ∨ ¬ v 445 ∨ ¬ v 476
  c3862 : ¬ v 174 ∨ ¬ v 209 ∨ ¬ v 446 ∨ ¬ v 476
  c3863 : ¬ v 174 ∨ ¬ v 209 ∨ ¬ v 446 ∨ ¬ v 477
  c3870 : ¬ v 171 ∨ ¬ v 240
  c3877 : ¬ v 172 ∨ ¬ v 240
  c3878 : ¬ v 172 ∨ ¬ v 241
  c3885 : ¬ v 173 ∨ ¬ v 240
  c3886 : ¬ v 173 ∨ ¬ v 241
  c3887 : ¬ v 173 ∨ ¬ v 242
  c3888 : ¬ v 173 ∨ ¬ v 243 ∨ ¬ v 444 ∨ ¬ v 507
  c3890 : ¬ v 173 ∨ ¬ v 243 ∨ ¬ v 446 ∨ ¬ v 507
  c3891 : ¬ v 173 ∨ ¬ v 243 ∨ ¬ v 445 ∨ ¬ v 508
  c3892 : ¬ v 173 ∨ ¬ v 243 ∨ ¬ v 446 ∨ ¬ v 508
  c3893 : ¬ v 173 ∨ ¬ v 243 ∨ ¬ v 446 ∨ ¬ v 509
  c3894 : ¬ v 174 ∨ ¬ v 240

structure Input42 (v : Nat → Prop) : Prop where
  c3895 : ¬ v 174 ∨ ¬ v 241
  c3896 : ¬ v 174 ∨ ¬ v 242
  c3897 : ¬ v 174 ∨ ¬ v 243
  c3898 : ¬ v 174 ∨ ¬ v 244 ∨ ¬ v 444 ∨ ¬ v 507
  c3899 : ¬ v 174 ∨ ¬ v 244 ∨ ¬ v 445 ∨ ¬ v 507
  c3900 : ¬ v 174 ∨ ¬ v 244 ∨ ¬ v 446 ∨ ¬ v 507
  c3901 : ¬ v 174 ∨ ¬ v 244 ∨ ¬ v 445 ∨ ¬ v 508
  c3902 : ¬ v 174 ∨ ¬ v 244 ∨ ¬ v 446 ∨ ¬ v 508
  c3903 : ¬ v 174 ∨ ¬ v 244 ∨ ¬ v 446 ∨ ¬ v 509
  c3918 : ¬ v 207 ∨ ¬ v 241
  c3926 : ¬ v 208 ∨ ¬ v 241
  c3927 : ¬ v 208 ∨ ¬ v 242
  c3928 : ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 476 ∨ ¬ v 507
  c3929 : ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 477 ∨ ¬ v 507
  c3930 : ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 478 ∨ ¬ v 507
  c3931 : ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 477 ∨ ¬ v 508
  c3932 : ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 478 ∨ ¬ v 508
  c3933 : ¬ v 208 ∨ ¬ v 243 ∨ ¬ v 478 ∨ ¬ v 509
  c3934 : ¬ v 209 ∨ ¬ v 240
  c3935 : ¬ v 209 ∨ ¬ v 241
  c3936 : ¬ v 209 ∨ ¬ v 242
  c3937 : ¬ v 209 ∨ ¬ v 243
  c3938 : ¬ v 209 ∨ ¬ v 244 ∨ ¬ v 476 ∨ ¬ v 507
  c3939 : ¬ v 209 ∨ ¬ v 244 ∨ ¬ v 477 ∨ ¬ v 507
  c3940 : ¬ v 209 ∨ ¬ v 244 ∨ ¬ v 478 ∨ ¬ v 507
  c3941 : ¬ v 209 ∨ ¬ v 244 ∨ ¬ v 477 ∨ ¬ v 508
  c3942 : ¬ v 209 ∨ ¬ v 244 ∨ ¬ v 478 ∨ ¬ v 508
  c3943 : ¬ v 209 ∨ ¬ v 244 ∨ ¬ v 478 ∨ ¬ v 509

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

end Cached8101.AsymSevenEight
