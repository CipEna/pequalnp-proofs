import PEqualNP.Defs

namespace Cached8101.SevenCore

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

theorem u12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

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

theorem u13x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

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

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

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

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c3 : ¬ v 1 ∨ ¬ v 8 ∨ ¬ v 4 ∨ ¬ v 11
  c4 : ¬ v 1 ∨ ¬ v 8 ∨ ¬ v 5 ∨ ¬ v 12
  c6 : ¬ v 1 ∨ ¬ v 8 ∨ ¬ v 7 ∨ ¬ v 14
  c8 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 11
  c9 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 5 ∨ ¬ v 12
  c10 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 13
  c12 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 4 ∨ ¬ v 11
  c16 : ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 5 ∨ ¬ v 12
  c17 : ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 13
  c18 : ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 7 ∨ ¬ v 14
  c19 : ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 6 ∨ ¬ v 13
  c20 : ¬ v 5 ∨ ¬ v 12 ∨ ¬ v 7 ∨ ¬ v 14
  c21 : ¬ v 6 ∨ ¬ v 13 ∨ ¬ v 7 ∨ ¬ v 14
  c24 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 4 ∨ ¬ v 18
  c25 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 5 ∨ ¬ v 19
  c29 : ¬ v 2 ∨ ¬ v 16 ∨ ¬ v 4 ∨ ¬ v 18
  c33 : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 4 ∨ ¬ v 18
  c34 : ¬ v 3 ∨ ¬ v 17 ∨ ¬ v 5 ∨ ¬ v 19
  c37 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 5 ∨ ¬ v 19
  c38 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 6 ∨ ¬ v 20
  c39 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 7 ∨ ¬ v 21
  c40 : ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 6 ∨ ¬ v 20
  c41 : ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 7 ∨ ¬ v 21
  c42 : ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 7 ∨ ¬ v 21
  c44 : ¬ v 1 ∨ ¬ v 22 ∨ ¬ v 3 ∨ ¬ v 24
  c45 : ¬ v 1 ∨ ¬ v 22 ∨ ¬ v 4 ∨ ¬ v 25
  c46 : ¬ v 1 ∨ ¬ v 22 ∨ ¬ v 5 ∨ ¬ v 26
  c47 : ¬ v 1 ∨ ¬ v 22 ∨ ¬ v 6 ∨ ¬ v 27
  c48 : ¬ v 1 ∨ ¬ v 22 ∨ ¬ v 7 ∨ ¬ v 28
  c50 : ¬ v 2 ∨ ¬ v 23 ∨ ¬ v 4 ∨ ¬ v 25
  c53 : ¬ v 2 ∨ ¬ v 23 ∨ ¬ v 7 ∨ ¬ v 28
  c54 : ¬ v 3 ∨ ¬ v 24 ∨ ¬ v 4 ∨ ¬ v 25
  c55 : ¬ v 3 ∨ ¬ v 24 ∨ ¬ v 5 ∨ ¬ v 26
  c56 : ¬ v 3 ∨ ¬ v 24 ∨ ¬ v 6 ∨ ¬ v 27
  c57 : ¬ v 3 ∨ ¬ v 24 ∨ ¬ v 7 ∨ ¬ v 28
  c58 : ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 5 ∨ ¬ v 26
  c59 : ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 6 ∨ ¬ v 27
  c60 : ¬ v 4 ∨ ¬ v 25 ∨ ¬ v 7 ∨ ¬ v 28
  c61 : ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 6 ∨ ¬ v 27
  c62 : ¬ v 5 ∨ ¬ v 26 ∨ ¬ v 7 ∨ ¬ v 28
  c63 : ¬ v 6 ∨ ¬ v 27 ∨ ¬ v 7 ∨ ¬ v 28
  c65 : ¬ v 1 ∨ ¬ v 29 ∨ ¬ v 3 ∨ ¬ v 31
  c66 : ¬ v 1 ∨ ¬ v 29 ∨ ¬ v 4 ∨ ¬ v 32
  c67 : ¬ v 1 ∨ ¬ v 29 ∨ ¬ v 5 ∨ ¬ v 33
  c68 : ¬ v 1 ∨ ¬ v 29 ∨ ¬ v 6 ∨ ¬ v 34
  c69 : ¬ v 1 ∨ ¬ v 29 ∨ ¬ v 7 ∨ ¬ v 35
  c70 : ¬ v 2 ∨ ¬ v 30 ∨ ¬ v 3 ∨ ¬ v 31
  c71 : ¬ v 2 ∨ ¬ v 30 ∨ ¬ v 4 ∨ ¬ v 32
  c72 : ¬ v 2 ∨ ¬ v 30 ∨ ¬ v 5 ∨ ¬ v 33
  c73 : ¬ v 2 ∨ ¬ v 30 ∨ ¬ v 6 ∨ ¬ v 34
  c74 : ¬ v 2 ∨ ¬ v 30 ∨ ¬ v 7 ∨ ¬ v 35
  c75 : ¬ v 3 ∨ ¬ v 31 ∨ ¬ v 4 ∨ ¬ v 32
  c76 : ¬ v 3 ∨ ¬ v 31 ∨ ¬ v 5 ∨ ¬ v 33
  c77 : ¬ v 3 ∨ ¬ v 31 ∨ ¬ v 6 ∨ ¬ v 34
  c78 : ¬ v 3 ∨ ¬ v 31 ∨ ¬ v 7 ∨ ¬ v 35
  c79 : ¬ v 4 ∨ ¬ v 32 ∨ ¬ v 5 ∨ ¬ v 33
  c80 : ¬ v 4 ∨ ¬ v 32 ∨ ¬ v 6 ∨ ¬ v 34
  c81 : ¬ v 4 ∨ ¬ v 32 ∨ ¬ v 7 ∨ ¬ v 35
  c82 : ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 6 ∨ ¬ v 34
  c83 : ¬ v 5 ∨ ¬ v 33 ∨ ¬ v 7 ∨ ¬ v 35
  c84 : ¬ v 6 ∨ ¬ v 34 ∨ ¬ v 7 ∨ ¬ v 35
  c87 : ¬ v 1 ∨ ¬ v 36 ∨ ¬ v 4 ∨ ¬ v 39
  c88 : ¬ v 1 ∨ ¬ v 36 ∨ ¬ v 5 ∨ ¬ v 40
  c89 : ¬ v 1 ∨ ¬ v 36 ∨ ¬ v 6 ∨ ¬ v 41
  c90 : ¬ v 1 ∨ ¬ v 36 ∨ ¬ v 7 ∨ ¬ v 42
  c91 : ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 3 ∨ ¬ v 38
  c92 : ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 4 ∨ ¬ v 39
  c93 : ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 5 ∨ ¬ v 40
  c94 : ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 6 ∨ ¬ v 41
  c95 : ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 7 ∨ ¬ v 42
  c96 : ¬ v 3 ∨ ¬ v 38 ∨ ¬ v 4 ∨ ¬ v 39
  c97 : ¬ v 3 ∨ ¬ v 38 ∨ ¬ v 5 ∨ ¬ v 40
  c98 : ¬ v 3 ∨ ¬ v 38 ∨ ¬ v 6 ∨ ¬ v 41
  c99 : ¬ v 3 ∨ ¬ v 38 ∨ ¬ v 7 ∨ ¬ v 42
  c100 : ¬ v 4 ∨ ¬ v 39 ∨ ¬ v 5 ∨ ¬ v 40
  c101 : ¬ v 4 ∨ ¬ v 39 ∨ ¬ v 6 ∨ ¬ v 41
  c102 : ¬ v 4 ∨ ¬ v 39 ∨ ¬ v 7 ∨ ¬ v 42
  c103 : ¬ v 5 ∨ ¬ v 40 ∨ ¬ v 6 ∨ ¬ v 41
  c104 : ¬ v 5 ∨ ¬ v 40 ∨ ¬ v 7 ∨ ¬ v 42
  c105 : ¬ v 6 ∨ ¬ v 41 ∨ ¬ v 7 ∨ ¬ v 42

structure Input1 (v : Nat → Prop) : Prop where
  c107 : ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 3 ∨ ¬ v 45
  c108 : ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 4 ∨ ¬ v 46
  c109 : ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 5 ∨ ¬ v 47
  c110 : ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 6 ∨ ¬ v 48
  c111 : ¬ v 1 ∨ ¬ v 43 ∨ ¬ v 7 ∨ ¬ v 49
  c112 : ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 3 ∨ ¬ v 45
  c113 : ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 4 ∨ ¬ v 46
  c114 : ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 5 ∨ ¬ v 47
  c115 : ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 6 ∨ ¬ v 48
  c116 : ¬ v 2 ∨ ¬ v 44 ∨ ¬ v 7 ∨ ¬ v 49
  c117 : ¬ v 3 ∨ ¬ v 45 ∨ ¬ v 4 ∨ ¬ v 46
  c118 : ¬ v 3 ∨ ¬ v 45 ∨ ¬ v 5 ∨ ¬ v 47
  c119 : ¬ v 3 ∨ ¬ v 45 ∨ ¬ v 6 ∨ ¬ v 48
  c120 : ¬ v 3 ∨ ¬ v 45 ∨ ¬ v 7 ∨ ¬ v 49
  c121 : ¬ v 4 ∨ ¬ v 46 ∨ ¬ v 5 ∨ ¬ v 47
  c122 : ¬ v 4 ∨ ¬ v 46 ∨ ¬ v 6 ∨ ¬ v 48
  c123 : ¬ v 4 ∨ ¬ v 46 ∨ ¬ v 7 ∨ ¬ v 49
  c124 : ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 6 ∨ ¬ v 48
  c125 : ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 7 ∨ ¬ v 49
  c126 : ¬ v 6 ∨ ¬ v 48 ∨ ¬ v 7 ∨ ¬ v 49
  c129 : ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 11 ∨ ¬ v 18
  c130 : ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 19
  c131 : ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 13 ∨ ¬ v 20
  c132 : ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 21
  c134 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 11 ∨ ¬ v 18
  c138 : ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 11 ∨ ¬ v 18
  c142 : ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 12 ∨ ¬ v 19
  c145 : ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 13 ∨ ¬ v 20
  c146 : ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 14 ∨ ¬ v 21
  c147 : ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 14 ∨ ¬ v 21
  c148 : ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 9 ∨ ¬ v 23
  c149 : ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 24
  c151 : ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 12 ∨ ¬ v 26
  c152 : ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 13 ∨ ¬ v 27
  c153 : ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 14 ∨ ¬ v 28
  c160 : ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 12 ∨ ¬ v 26
  c162 : ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 14 ∨ ¬ v 28
  c166 : ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 13 ∨ ¬ v 27
  c167 : ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 14 ∨ ¬ v 28
  c168 : ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 14 ∨ ¬ v 28
  c169 : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 9 ∨ ¬ v 30
  c170 : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 10 ∨ ¬ v 31
  c171 : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 11 ∨ ¬ v 32
  c172 : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 12 ∨ ¬ v 33
  c173 : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 13 ∨ ¬ v 34
  c174 : ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 14 ∨ ¬ v 35
  c176 : ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 11 ∨ ¬ v 32
  c180 : ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 32
  c181 : ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 12 ∨ ¬ v 33
  c182 : ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 13 ∨ ¬ v 34
  c183 : ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 14 ∨ ¬ v 35
  c184 : ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 12 ∨ ¬ v 33
  c185 : ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 13 ∨ ¬ v 34
  c186 : ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 14 ∨ ¬ v 35
  c187 : ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 13 ∨ ¬ v 34
  c188 : ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 14 ∨ ¬ v 35
  c189 : ¬ v 13 ∨ ¬ v 34 ∨ ¬ v 14 ∨ ¬ v 35
  c190 : ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 9 ∨ ¬ v 37
  c193 : ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 12 ∨ ¬ v 40
  c194 : ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 13 ∨ ¬ v 41
  c195 : ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 14 ∨ ¬ v 42
  c198 : ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 12 ∨ ¬ v 40
  c200 : ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 14 ∨ ¬ v 42
  c202 : ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 12 ∨ ¬ v 40
  c203 : ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 13 ∨ ¬ v 41
  c204 : ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 14 ∨ ¬ v 42
  c205 : ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 40
  c206 : ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 13 ∨ ¬ v 41
  c207 : ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 14 ∨ ¬ v 42
  c208 : ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 13 ∨ ¬ v 41
  c209 : ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 14 ∨ ¬ v 42
  c210 : ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 14 ∨ ¬ v 42
  c214 : ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 12 ∨ ¬ v 47
  c215 : ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 13 ∨ ¬ v 48
  c216 : ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 14 ∨ ¬ v 49
  c217 : ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 10 ∨ ¬ v 45
  c218 : ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 11 ∨ ¬ v 46
  c221 : ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 14 ∨ ¬ v 49
  c223 : ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 12 ∨ ¬ v 47
  c224 : ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 13 ∨ ¬ v 48

structure Input2 (v : Nat → Prop) : Prop where
  c226 : ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 12 ∨ ¬ v 47
  c227 : ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 13 ∨ ¬ v 48
  c228 : ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 14 ∨ ¬ v 49
  c229 : ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 48
  c230 : ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 14 ∨ ¬ v 49
  c231 : ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 14 ∨ ¬ v 49
  c233 : ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 17 ∨ ¬ v 24
  c235 : ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 19 ∨ ¬ v 26
  c236 : ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 20 ∨ ¬ v 27
  c237 : ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 21 ∨ ¬ v 28
  c243 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 18 ∨ ¬ v 25
  c244 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 19 ∨ ¬ v 26
  c245 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 20 ∨ ¬ v 27
  c246 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 21 ∨ ¬ v 28
  c247 : ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 19 ∨ ¬ v 26
  c250 : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 20 ∨ ¬ v 27
  c251 : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 21 ∨ ¬ v 28
  c252 : ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 21 ∨ ¬ v 28
  c253 : ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 16 ∨ ¬ v 30
  c254 : ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 17 ∨ ¬ v 31
  c255 : ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 18 ∨ ¬ v 32
  c256 : ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 19 ∨ ¬ v 33
  c257 : ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 20 ∨ ¬ v 34
  c258 : ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 21 ∨ ¬ v 35
  c260 : ¬ v 16 ∨ ¬ v 30 ∨ ¬ v 18 ∨ ¬ v 32
  c261 : ¬ v 16 ∨ ¬ v 30 ∨ ¬ v 19 ∨ ¬ v 33
  c262 : ¬ v 16 ∨ ¬ v 30 ∨ ¬ v 20 ∨ ¬ v 34
  c265 : ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 19 ∨ ¬ v 33
  c266 : ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 20 ∨ ¬ v 34
  c267 : ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 21 ∨ ¬ v 35
  c268 : ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 19 ∨ ¬ v 33
  c269 : ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 20 ∨ ¬ v 34
  c270 : ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 21 ∨ ¬ v 35
  c271 : ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 20 ∨ ¬ v 34
  c272 : ¬ v 19 ∨ ¬ v 33 ∨ ¬ v 21 ∨ ¬ v 35
  c273 : ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 21 ∨ ¬ v 35
  c275 : ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 17 ∨ ¬ v 38
  c276 : ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 18 ∨ ¬ v 39
  c277 : ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 19 ∨ ¬ v 40
  c278 : ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 20 ∨ ¬ v 41
  c279 : ¬ v 15 ∨ ¬ v 36 ∨ ¬ v 21 ∨ ¬ v 42
  c282 : ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 19 ∨ ¬ v 40
  c283 : ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 20 ∨ ¬ v 41
  c284 : ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 21 ∨ ¬ v 42
  c286 : ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 19 ∨ ¬ v 40
  c287 : ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 20 ∨ ¬ v 41
  c288 : ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 21 ∨ ¬ v 42
  c289 : ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 19 ∨ ¬ v 40
  c290 : ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 20 ∨ ¬ v 41
  c291 : ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 21 ∨ ¬ v 42
  c292 : ¬ v 19 ∨ ¬ v 40 ∨ ¬ v 20 ∨ ¬ v 41
  c293 : ¬ v 19 ∨ ¬ v 40 ∨ ¬ v 21 ∨ ¬ v 42
  c294 : ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 21 ∨ ¬ v 42
  c297 : ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 18 ∨ ¬ v 46
  c298 : ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 19 ∨ ¬ v 47
  c299 : ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 20 ∨ ¬ v 48
  c300 : ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 21 ∨ ¬ v 49
  c303 : ¬ v 16 ∨ ¬ v 44 ∨ ¬ v 19 ∨ ¬ v 47
  c307 : ¬ v 17 ∨ ¬ v 45 ∨ ¬ v 19 ∨ ¬ v 47
  c308 : ¬ v 17 ∨ ¬ v 45 ∨ ¬ v 20 ∨ ¬ v 48
  c309 : ¬ v 17 ∨ ¬ v 45 ∨ ¬ v 21 ∨ ¬ v 49
  c310 : ¬ v 18 ∨ ¬ v 46 ∨ ¬ v 19 ∨ ¬ v 47
  c311 : ¬ v 18 ∨ ¬ v 46 ∨ ¬ v 20 ∨ ¬ v 48
  c312 : ¬ v 18 ∨ ¬ v 46 ∨ ¬ v 21 ∨ ¬ v 49
  c313 : ¬ v 19 ∨ ¬ v 47 ∨ ¬ v 20 ∨ ¬ v 48
  c314 : ¬ v 19 ∨ ¬ v 47 ∨ ¬ v 21 ∨ ¬ v 49
  c315 : ¬ v 20 ∨ ¬ v 48 ∨ ¬ v 21 ∨ ¬ v 49
  c316 : ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 23 ∨ ¬ v 30
  c317 : ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 24 ∨ ¬ v 31
  c318 : ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 25 ∨ ¬ v 32
  c319 : ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 26 ∨ ¬ v 33
  c320 : ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 27 ∨ ¬ v 34
  c321 : ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 28 ∨ ¬ v 35
  c324 : ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 26 ∨ ¬ v 33
  c325 : ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 27 ∨ ¬ v 34
  c327 : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 25 ∨ ¬ v 32
  c328 : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 26 ∨ ¬ v 33
  c329 : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 27 ∨ ¬ v 34
  c330 : ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 28 ∨ ¬ v 35
  c331 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 26 ∨ ¬ v 33

structure Input3 (v : Nat → Prop) : Prop where
  c332 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 27 ∨ ¬ v 34
  c333 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 28 ∨ ¬ v 35
  c334 : ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 27 ∨ ¬ v 34
  c335 : ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 28 ∨ ¬ v 35
  c336 : ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 28 ∨ ¬ v 35
  c338 : ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 24 ∨ ¬ v 38
  c339 : ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 25 ∨ ¬ v 39
  c340 : ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 26 ∨ ¬ v 40
  c341 : ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 27 ∨ ¬ v 41
  c342 : ¬ v 22 ∨ ¬ v 36 ∨ ¬ v 28 ∨ ¬ v 42
  c343 : ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 24 ∨ ¬ v 38
  c345 : ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 26 ∨ ¬ v 40
  c346 : ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 27 ∨ ¬ v 41
  c347 : ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 28 ∨ ¬ v 42
  c349 : ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 26 ∨ ¬ v 40
  c350 : ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 27 ∨ ¬ v 41
  c351 : ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 28 ∨ ¬ v 42
  c352 : ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 26 ∨ ¬ v 40
  c353 : ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 27 ∨ ¬ v 41
  c354 : ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 28 ∨ ¬ v 42
  c355 : ¬ v 26 ∨ ¬ v 40 ∨ ¬ v 27 ∨ ¬ v 41
  c356 : ¬ v 26 ∨ ¬ v 40 ∨ ¬ v 28 ∨ ¬ v 42
  c357 : ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 28 ∨ ¬ v 42
  c358 : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 23 ∨ ¬ v 44
  c359 : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 24 ∨ ¬ v 45
  c360 : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 25 ∨ ¬ v 46
  c361 : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 26 ∨ ¬ v 47
  c362 : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 27 ∨ ¬ v 48
  c363 : ¬ v 22 ∨ ¬ v 43 ∨ ¬ v 28 ∨ ¬ v 49
  c364 : ¬ v 23 ∨ ¬ v 44 ∨ ¬ v 24 ∨ ¬ v 45
  c368 : ¬ v 23 ∨ ¬ v 44 ∨ ¬ v 28 ∨ ¬ v 49
  c371 : ¬ v 24 ∨ ¬ v 45 ∨ ¬ v 27 ∨ ¬ v 48
  c372 : ¬ v 24 ∨ ¬ v 45 ∨ ¬ v 28 ∨ ¬ v 49
  c373 : ¬ v 25 ∨ ¬ v 46 ∨ ¬ v 26 ∨ ¬ v 47
  c374 : ¬ v 25 ∨ ¬ v 46 ∨ ¬ v 27 ∨ ¬ v 48
  c375 : ¬ v 25 ∨ ¬ v 46 ∨ ¬ v 28 ∨ ¬ v 49
  c376 : ¬ v 26 ∨ ¬ v 47 ∨ ¬ v 27 ∨ ¬ v 48
  c377 : ¬ v 26 ∨ ¬ v 47 ∨ ¬ v 28 ∨ ¬ v 49
  c378 : ¬ v 27 ∨ ¬ v 48 ∨ ¬ v 28 ∨ ¬ v 49
  c379 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 30 ∨ ¬ v 37
  c380 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 31 ∨ ¬ v 38
  c381 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 32 ∨ ¬ v 39
  c382 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 33 ∨ ¬ v 40
  c383 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 34 ∨ ¬ v 41
  c384 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 35 ∨ ¬ v 42
  c385 : ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 31 ∨ ¬ v 38
  c386 : ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 32 ∨ ¬ v 39
  c387 : ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 33 ∨ ¬ v 40
  c388 : ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 34 ∨ ¬ v 41
  c389 : ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 35 ∨ ¬ v 42
  c390 : ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 32 ∨ ¬ v 39
  c391 : ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 33 ∨ ¬ v 40
  c392 : ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 34 ∨ ¬ v 41
  c393 : ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 35 ∨ ¬ v 42
  c394 : ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 33 ∨ ¬ v 40
  c395 : ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 34 ∨ ¬ v 41
  c396 : ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 35 ∨ ¬ v 42
  c397 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 34 ∨ ¬ v 41
  c398 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 35 ∨ ¬ v 42
  c399 : ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 35 ∨ ¬ v 42
  c400 : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 30 ∨ ¬ v 44
  c401 : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 31 ∨ ¬ v 45
  c402 : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 32 ∨ ¬ v 46
  c403 : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 33 ∨ ¬ v 47
  c404 : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 34 ∨ ¬ v 48
  c405 : ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 35 ∨ ¬ v 49
  c406 : ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 31 ∨ ¬ v 45
  c407 : ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 32 ∨ ¬ v 46
  c408 : ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 33 ∨ ¬ v 47
  c409 : ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 34 ∨ ¬ v 48
  c410 : ¬ v 30 ∨ ¬ v 44 ∨ ¬ v 35 ∨ ¬ v 49
  c411 : ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 32 ∨ ¬ v 46
  c412 : ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 33 ∨ ¬ v 47
  c413 : ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 34 ∨ ¬ v 48
  c414 : ¬ v 31 ∨ ¬ v 45 ∨ ¬ v 35 ∨ ¬ v 49
  c415 : ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 33 ∨ ¬ v 47
  c416 : ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 34 ∨ ¬ v 48
  c417 : ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 35 ∨ ¬ v 49
  c418 : ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 34 ∨ ¬ v 48
  c419 : ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 35 ∨ ¬ v 49

structure Input4 (v : Nat → Prop) : Prop where
  c420 : ¬ v 34 ∨ ¬ v 48 ∨ ¬ v 35 ∨ ¬ v 49
  c421 : ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 37 ∨ ¬ v 44
  c422 : ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 38 ∨ ¬ v 45
  c423 : ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 39 ∨ ¬ v 46
  c424 : ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 40 ∨ ¬ v 47
  c425 : ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 41 ∨ ¬ v 48
  c426 : ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 42 ∨ ¬ v 49
  c427 : ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 38 ∨ ¬ v 45
  c428 : ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 39 ∨ ¬ v 46
  c429 : ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 40 ∨ ¬ v 47
  c430 : ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 41 ∨ ¬ v 48
  c431 : ¬ v 37 ∨ ¬ v 44 ∨ ¬ v 42 ∨ ¬ v 49
  c432 : ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 39 ∨ ¬ v 46
  c433 : ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 40 ∨ ¬ v 47
  c434 : ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 41 ∨ ¬ v 48
  c435 : ¬ v 38 ∨ ¬ v 45 ∨ ¬ v 42 ∨ ¬ v 49
  c436 : ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 40 ∨ ¬ v 47
  c437 : ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 41 ∨ ¬ v 48
  c438 : ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 42 ∨ ¬ v 49
  c439 : ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 41 ∨ ¬ v 48
  c440 : ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 42 ∨ ¬ v 49
  c441 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 42 ∨ ¬ v 49
  c443 : v 2 ∨ v 51 ∨ v 58 ∨ ¬ v 64
  c450 : v 2 ∨ v 51 ∨ v 6 ∨ v 7
  c453 : v 2 ∨ ¬ v 50 ∨ v 58 ∨ v 7
  c454 : v 2 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 65
  c460 : v 2 ∨ v 5 ∨ v 58 ∨ v 65
  c462 : v 2 ∨ v 5 ∨ v 58 ∨ v 7
  c463 : v 2 ∨ v 5 ∨ ¬ v 57 ∨ v 65
  c469 : v 3 ∨ v 52 ∨ v 59 ∨ v 66
  c471 : v 3 ∨ v 52 ∨ v 59 ∨ v 7
  c474 : v 3 ∨ v 52 ∨ ¬ v 57 ∨ v 7
  c475 : v 3 ∨ v 52 ∨ v 6 ∨ v 66
  c476 : v 3 ∨ v 52 ∨ v 6 ∨ ¬ v 64
  c477 : v 3 ∨ v 52 ∨ v 6 ∨ v 7
  c478 : v 3 ∨ ¬ v 50 ∨ v 59 ∨ v 66
  c480 : v 3 ∨ ¬ v 50 ∨ v 59 ∨ v 7
  c481 : v 3 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 66
  c484 : v 3 ∨ ¬ v 50 ∨ v 6 ∨ v 66
  c489 : v 3 ∨ v 5 ∨ v 59 ∨ v 7
  c490 : v 3 ∨ v 5 ∨ ¬ v 57 ∨ v 66
  c496 : v 4 ∨ v 53 ∨ v 60 ∨ v 67
  c497 : v 4 ∨ v 53 ∨ v 60 ∨ ¬ v 64
  c498 : v 4 ∨ v 53 ∨ v 60 ∨ v 7
  c499 : v 4 ∨ v 53 ∨ ¬ v 57 ∨ v 67
  c500 : v 4 ∨ v 53 ∨ ¬ v 57 ∨ ¬ v 64
  c501 : v 4 ∨ v 53 ∨ ¬ v 57 ∨ v 7
  c502 : v 4 ∨ v 53 ∨ v 6 ∨ v 67
  c503 : v 4 ∨ v 53 ∨ v 6 ∨ ¬ v 64
  c504 : v 4 ∨ v 53 ∨ v 6 ∨ v 7
  c505 : v 4 ∨ ¬ v 50 ∨ v 60 ∨ v 67
  c506 : v 4 ∨ ¬ v 50 ∨ v 60 ∨ ¬ v 64
  c508 : v 4 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 67
  c511 : v 4 ∨ ¬ v 50 ∨ v 6 ∨ v 67
  c512 : v 4 ∨ ¬ v 50 ∨ v 6 ∨ ¬ v 64
  c513 : v 4 ∨ ¬ v 50 ∨ v 6 ∨ v 7
  c515 : v 4 ∨ v 5 ∨ v 60 ∨ ¬ v 64
  c516 : v 4 ∨ v 5 ∨ v 60 ∨ v 7
  c519 : v 4 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c520 : v 4 ∨ v 5 ∨ v 6 ∨ v 67
  c521 : v 4 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c522 : v 4 ∨ v 5 ∨ v 6 ∨ v 7
  c523 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ v 61 ∨ v 68
  c524 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ v 61 ∨ ¬ v 64
  c525 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ v 61 ∨ v 7
  c526 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ ¬ v 57 ∨ v 68
  c527 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ ¬ v 57 ∨ ¬ v 64
  c528 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ ¬ v 57 ∨ v 7
  c529 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ v 6 ∨ v 68
  c530 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ v 6 ∨ ¬ v 64
  c531 : ¬ v 71 ∨ v 1 ∨ v 54 ∨ v 6 ∨ v 7
  c532 : ¬ v 71 ∨ v 1 ∨ ¬ v 50 ∨ v 61 ∨ v 68
  c534 : ¬ v 71 ∨ v 1 ∨ ¬ v 50 ∨ v 61 ∨ v 7
  c537 : ¬ v 71 ∨ v 1 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 7
  c538 : ¬ v 71 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ v 68
  c539 : ¬ v 71 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ ¬ v 64
  c540 : ¬ v 71 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ v 7
  c541 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ v 61 ∨ v 68
  c542 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ v 61 ∨ ¬ v 64
  c543 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ v 61 ∨ v 7

structure Input5 (v : Nat → Prop) : Prop where
  c544 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ v 68
  c545 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 64
  c546 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c547 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ v 6 ∨ v 68
  c548 : ¬ v 71 ∨ v 1 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c550 : ¬ v 72 ∨ v 2 ∨ v 54 ∨ v 61 ∨ v 68
  c556 : ¬ v 72 ∨ v 2 ∨ v 54 ∨ v 6 ∨ v 68
  c568 : ¬ v 72 ∨ v 2 ∨ v 5 ∨ v 61 ∨ v 68
  c573 : ¬ v 72 ∨ v 2 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c577 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ v 61 ∨ v 68
  c578 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ v 61 ∨ ¬ v 64
  c579 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ v 61 ∨ v 7
  c580 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ ¬ v 57 ∨ v 68
  c583 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ v 6 ∨ v 68
  c584 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ v 6 ∨ ¬ v 64
  c585 : ¬ v 73 ∨ v 3 ∨ v 54 ∨ v 6 ∨ v 7
  c586 : ¬ v 73 ∨ v 3 ∨ ¬ v 50 ∨ v 61 ∨ v 68
  c592 : ¬ v 73 ∨ v 3 ∨ ¬ v 50 ∨ v 6 ∨ v 68
  c595 : ¬ v 73 ∨ v 3 ∨ v 5 ∨ v 61 ∨ v 68
  c598 : ¬ v 73 ∨ v 3 ∨ v 5 ∨ ¬ v 57 ∨ v 68
  c604 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ v 61 ∨ v 68
  c605 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ v 61 ∨ ¬ v 64
  c606 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ v 61 ∨ v 7
  c607 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ ¬ v 57 ∨ v 68
  c609 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ ¬ v 57 ∨ v 7
  c610 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ v 6 ∨ v 68
  c611 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ v 6 ∨ ¬ v 64
  c612 : ¬ v 74 ∨ v 4 ∨ v 54 ∨ v 6 ∨ v 7
  c615 : ¬ v 74 ∨ v 4 ∨ ¬ v 50 ∨ v 61 ∨ v 7
  c619 : ¬ v 74 ∨ v 4 ∨ ¬ v 50 ∨ v 6 ∨ v 68
  c622 : ¬ v 74 ∨ v 4 ∨ v 5 ∨ v 61 ∨ v 68
  c624 : ¬ v 74 ∨ v 4 ∨ v 5 ∨ v 61 ∨ v 7
  c625 : ¬ v 74 ∨ v 4 ∨ v 5 ∨ ¬ v 57 ∨ v 68
  c628 : ¬ v 74 ∨ v 4 ∨ v 5 ∨ v 6 ∨ v 68
  c631 : ¬ v 75 ∨ v 5 ∨ v 54 ∨ v 61 ∨ v 68
  c632 : ¬ v 75 ∨ v 5 ∨ v 54 ∨ v 61 ∨ ¬ v 64
  c633 : ¬ v 75 ∨ v 5 ∨ v 54 ∨ v 61 ∨ v 7
  c634 : ¬ v 75 ∨ v 5 ∨ v 54 ∨ ¬ v 57 ∨ v 68
  c638 : ¬ v 75 ∨ v 5 ∨ v 54 ∨ v 6 ∨ ¬ v 64
  c639 : ¬ v 75 ∨ v 5 ∨ v 54 ∨ v 6 ∨ v 7
  c640 : ¬ v 75 ∨ v 5 ∨ ¬ v 50 ∨ v 61 ∨ v 68
  c641 : ¬ v 75 ∨ v 5 ∨ ¬ v 50 ∨ v 61 ∨ ¬ v 64
  c642 : ¬ v 75 ∨ v 5 ∨ ¬ v 50 ∨ v 61 ∨ v 7
  c646 : ¬ v 75 ∨ v 5 ∨ ¬ v 50 ∨ v 6 ∨ v 68
  c649 : ¬ v 75 ∨ v 5 ∨ v 61 ∨ v 68
  c650 : ¬ v 75 ∨ v 5 ∨ v 61 ∨ ¬ v 64
  c651 : ¬ v 75 ∨ v 5 ∨ v 61 ∨ v 7
  c652 : ¬ v 75 ∨ v 5 ∨ ¬ v 57 ∨ v 68
  c653 : ¬ v 75 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 64
  c655 : ¬ v 75 ∨ v 5 ∨ v 6 ∨ v 68
  c656 : ¬ v 75 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c657 : ¬ v 75 ∨ v 5 ∨ v 6 ∨ v 7
  c658 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ v 61 ∨ v 68
  c660 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ v 61 ∨ v 7
  c661 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ ¬ v 57 ∨ v 68
  c662 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ ¬ v 57 ∨ ¬ v 64
  c663 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ ¬ v 57 ∨ v 7
  c664 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ v 68
  c665 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ ¬ v 64
  c666 : ¬ v 76 ∨ v 6 ∨ v 54 ∨ v 7
  c667 : ¬ v 76 ∨ v 6 ∨ ¬ v 50 ∨ v 61 ∨ v 68
  c670 : ¬ v 76 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 68
  c673 : ¬ v 76 ∨ v 6 ∨ ¬ v 50 ∨ v 68
  c674 : ¬ v 76 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 64
  c675 : ¬ v 76 ∨ v 6 ∨ ¬ v 50 ∨ v 7
  c676 : ¬ v 76 ∨ v 6 ∨ v 5 ∨ v 61 ∨ v 68
  c678 : ¬ v 76 ∨ v 6 ∨ v 5 ∨ v 61 ∨ v 7
  c679 : ¬ v 76 ∨ v 6 ∨ v 5 ∨ ¬ v 57 ∨ v 68
  c682 : ¬ v 76 ∨ v 6 ∨ v 5 ∨ v 68
  c683 : ¬ v 76 ∨ v 6 ∨ v 5 ∨ ¬ v 64
  c684 : ¬ v 76 ∨ v 6 ∨ v 5 ∨ v 7
  c685 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ v 61 ∨ v 68
  c687 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ v 61
  c688 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ ¬ v 57 ∨ v 68
  c689 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ ¬ v 57 ∨ ¬ v 64
  c690 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ ¬ v 57
  c692 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ v 6 ∨ ¬ v 64
  c693 : ¬ v 77 ∨ v 7 ∨ v 54 ∨ v 6
  c694 : ¬ v 77 ∨ v 7 ∨ ¬ v 50 ∨ v 61 ∨ v 68
  c695 : ¬ v 77 ∨ v 7 ∨ ¬ v 50 ∨ v 61 ∨ ¬ v 64

structure Input6 (v : Nat → Prop) : Prop where
  c696 : ¬ v 77 ∨ v 7 ∨ ¬ v 50 ∨ v 61
  c697 : ¬ v 77 ∨ v 7 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 68
  c699 : ¬ v 77 ∨ v 7 ∨ ¬ v 50 ∨ ¬ v 57
  c702 : ¬ v 77 ∨ v 7 ∨ ¬ v 50 ∨ v 6
  c703 : ¬ v 77 ∨ v 7 ∨ v 5 ∨ v 61 ∨ v 68
  c704 : ¬ v 77 ∨ v 7 ∨ v 5 ∨ v 61 ∨ ¬ v 64
  c705 : ¬ v 77 ∨ v 7 ∨ v 5 ∨ v 61
  c708 : ¬ v 77 ∨ v 7 ∨ v 5 ∨ ¬ v 57
  c711 : ¬ v 77 ∨ v 7 ∨ v 5 ∨ v 6
  c712 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ v 62 ∨ v 69
  c713 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ v 62 ∨ ¬ v 64
  c714 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ v 62 ∨ v 7
  c715 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ ¬ v 57 ∨ v 69
  c716 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ ¬ v 57 ∨ ¬ v 64
  c717 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ ¬ v 57 ∨ v 7
  c718 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ v 6 ∨ v 69
  c719 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ v 6 ∨ ¬ v 64
  c720 : ¬ v 78 ∨ v 1 ∨ v 55 ∨ v 6 ∨ v 7
  c721 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ v 62 ∨ v 69
  c722 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ v 62 ∨ ¬ v 64
  c723 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ v 62 ∨ v 7
  c724 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 69
  c726 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 7
  c727 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ v 69
  c728 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ ¬ v 64
  c729 : ¬ v 78 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ v 7
  c730 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ v 62 ∨ v 69
  c731 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ v 62 ∨ ¬ v 64
  c732 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ v 62 ∨ v 7
  c733 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ v 69
  c734 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 64
  c735 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c736 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ v 6 ∨ v 69
  c737 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c738 : ¬ v 78 ∨ v 1 ∨ v 5 ∨ v 6 ∨ v 7
  c739 : ¬ v 79 ∨ v 2 ∨ v 55 ∨ v 62 ∨ v 69
  c741 : ¬ v 79 ∨ v 2 ∨ v 55 ∨ v 62 ∨ v 7
  c745 : ¬ v 79 ∨ v 2 ∨ v 55 ∨ v 6 ∨ v 69
  c748 : ¬ v 79 ∨ v 2 ∨ ¬ v 50 ∨ v 62 ∨ v 69
  c757 : ¬ v 79 ∨ v 2 ∨ v 5 ∨ v 62 ∨ v 69
  c758 : ¬ v 79 ∨ v 2 ∨ v 5 ∨ v 62 ∨ ¬ v 64
  c760 : ¬ v 79 ∨ v 2 ∨ v 5 ∨ ¬ v 57 ∨ v 69
  c766 : ¬ v 80 ∨ v 3 ∨ v 55 ∨ v 62 ∨ v 69
  c767 : ¬ v 80 ∨ v 3 ∨ v 55 ∨ v 62 ∨ ¬ v 64
  c768 : ¬ v 80 ∨ v 3 ∨ v 55 ∨ v 62 ∨ v 7
  c774 : ¬ v 80 ∨ v 3 ∨ v 55 ∨ v 6 ∨ v 7
  c793 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ v 62 ∨ v 69
  c794 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ v 62 ∨ ¬ v 64
  c795 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ v 62 ∨ v 7
  c796 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ ¬ v 57 ∨ v 69
  c798 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ ¬ v 57 ∨ v 7
  c799 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ v 6 ∨ v 69
  c800 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ v 6 ∨ ¬ v 64
  c801 : ¬ v 81 ∨ v 4 ∨ v 55 ∨ v 6 ∨ v 7
  c802 : ¬ v 81 ∨ v 4 ∨ ¬ v 50 ∨ v 62 ∨ v 69
  c804 : ¬ v 81 ∨ v 4 ∨ ¬ v 50 ∨ v 62 ∨ v 7
  c808 : ¬ v 81 ∨ v 4 ∨ ¬ v 50 ∨ v 6 ∨ v 69
  c811 : ¬ v 81 ∨ v 4 ∨ v 5 ∨ v 62 ∨ v 69
  c812 : ¬ v 81 ∨ v 4 ∨ v 5 ∨ v 62 ∨ ¬ v 64
  c813 : ¬ v 81 ∨ v 4 ∨ v 5 ∨ v 62 ∨ v 7
  c821 : ¬ v 82 ∨ v 5 ∨ v 55 ∨ v 62 ∨ ¬ v 64
  c822 : ¬ v 82 ∨ v 5 ∨ v 55 ∨ v 62 ∨ v 7
  c829 : ¬ v 82 ∨ v 5 ∨ ¬ v 50 ∨ v 62 ∨ v 69
  c831 : ¬ v 82 ∨ v 5 ∨ ¬ v 50 ∨ v 62 ∨ v 7
  c836 : ¬ v 82 ∨ v 5 ∨ ¬ v 50 ∨ v 6 ∨ ¬ v 64
  c838 : ¬ v 82 ∨ v 5 ∨ v 62 ∨ v 69
  c839 : ¬ v 82 ∨ v 5 ∨ v 62 ∨ ¬ v 64
  c840 : ¬ v 82 ∨ v 5 ∨ v 62 ∨ v 7
  c841 : ¬ v 82 ∨ v 5 ∨ ¬ v 57 ∨ v 69
  c842 : ¬ v 82 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 64
  c843 : ¬ v 82 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c844 : ¬ v 82 ∨ v 5 ∨ v 6 ∨ v 69
  c845 : ¬ v 82 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c846 : ¬ v 82 ∨ v 5 ∨ v 6 ∨ v 7
  c847 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ v 62 ∨ v 69
  c848 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ v 62 ∨ ¬ v 64
  c849 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ v 62 ∨ v 7
  c850 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ ¬ v 57 ∨ v 69
  c851 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ ¬ v 57 ∨ ¬ v 64
  c852 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ ¬ v 57 ∨ v 7

structure Input7 (v : Nat → Prop) : Prop where
  c853 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ v 69
  c854 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ ¬ v 64
  c855 : ¬ v 83 ∨ v 6 ∨ v 55 ∨ v 7
  c856 : ¬ v 83 ∨ v 6 ∨ ¬ v 50 ∨ v 62 ∨ v 69
  c857 : ¬ v 83 ∨ v 6 ∨ ¬ v 50 ∨ v 62 ∨ ¬ v 64
  c859 : ¬ v 83 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 69
  c862 : ¬ v 83 ∨ v 6 ∨ ¬ v 50 ∨ v 69
  c863 : ¬ v 83 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 64
  c864 : ¬ v 83 ∨ v 6 ∨ ¬ v 50 ∨ v 7
  c865 : ¬ v 83 ∨ v 6 ∨ v 5 ∨ v 62 ∨ v 69
  c866 : ¬ v 83 ∨ v 6 ∨ v 5 ∨ v 62 ∨ ¬ v 64
  c868 : ¬ v 83 ∨ v 6 ∨ v 5 ∨ ¬ v 57 ∨ v 69
  c871 : ¬ v 83 ∨ v 6 ∨ v 5 ∨ v 69
  c872 : ¬ v 83 ∨ v 6 ∨ v 5 ∨ ¬ v 64
  c873 : ¬ v 83 ∨ v 6 ∨ v 5 ∨ v 7
  c874 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ v 62 ∨ v 69
  c875 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ v 62 ∨ ¬ v 64
  c876 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ v 62
  c877 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ ¬ v 57 ∨ v 69
  c879 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ ¬ v 57
  c881 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ v 6 ∨ ¬ v 64
  c882 : ¬ v 84 ∨ v 7 ∨ v 55 ∨ v 6
  c885 : ¬ v 84 ∨ v 7 ∨ ¬ v 50 ∨ v 62
  c886 : ¬ v 84 ∨ v 7 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 69
  c888 : ¬ v 84 ∨ v 7 ∨ ¬ v 50 ∨ ¬ v 57
  c891 : ¬ v 84 ∨ v 7 ∨ ¬ v 50 ∨ v 6
  c892 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ v 62 ∨ v 69
  c893 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ v 62 ∨ ¬ v 64
  c894 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ v 62
  c895 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ ¬ v 57 ∨ v 69
  c896 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 64
  c897 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ ¬ v 57
  c900 : ¬ v 84 ∨ v 7 ∨ v 5 ∨ v 6
  c901 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ v 63 ∨ v 70
  c902 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ v 63 ∨ ¬ v 64
  c903 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ v 63 ∨ v 7
  c904 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ ¬ v 57 ∨ v 70
  c905 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 64
  c906 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ ¬ v 57 ∨ v 7
  c907 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ v 6 ∨ v 70
  c908 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ v 6 ∨ ¬ v 64
  c909 : ¬ v 85 ∨ v 1 ∨ v 56 ∨ v 6 ∨ v 7
  c910 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ v 63 ∨ v 70
  c911 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ v 63 ∨ ¬ v 64
  c912 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ v 63 ∨ v 7
  c913 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 70
  c915 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 7
  c916 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ v 70
  c917 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ ¬ v 64
  c918 : ¬ v 85 ∨ v 1 ∨ ¬ v 50 ∨ v 6 ∨ v 7
  c919 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ v 63 ∨ v 70
  c920 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ v 63 ∨ ¬ v 64
  c921 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ v 63 ∨ v 7
  c922 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ v 70
  c923 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ ¬ v 64
  c924 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c925 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ v 6 ∨ v 70
  c926 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c927 : ¬ v 85 ∨ v 1 ∨ v 5 ∨ v 6 ∨ v 7
  c928 : ¬ v 86 ∨ v 2 ∨ v 56 ∨ v 63 ∨ v 70
  c929 : ¬ v 86 ∨ v 2 ∨ v 56 ∨ v 63 ∨ ¬ v 64
  c930 : ¬ v 86 ∨ v 2 ∨ v 56 ∨ v 63 ∨ v 7
  c940 : ¬ v 86 ∨ v 2 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 70
  c957 : ¬ v 87 ∨ v 3 ∨ v 56 ∨ v 63 ∨ v 7
  c959 : ¬ v 87 ∨ v 3 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 64
  c961 : ¬ v 87 ∨ v 3 ∨ v 56 ∨ v 6 ∨ v 70
  c964 : ¬ v 87 ∨ v 3 ∨ ¬ v 50 ∨ v 63 ∨ v 70
  c970 : ¬ v 87 ∨ v 3 ∨ ¬ v 50 ∨ v 6 ∨ v 70
  c979 : ¬ v 87 ∨ v 3 ∨ v 5 ∨ v 6 ∨ v 70
  c982 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ v 63 ∨ v 70
  c983 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ v 63 ∨ ¬ v 64
  c984 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ v 63 ∨ v 7
  c985 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ ¬ v 57 ∨ v 70
  c987 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ ¬ v 57 ∨ v 7
  c988 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ v 6 ∨ v 70
  c990 : ¬ v 88 ∨ v 4 ∨ v 56 ∨ v 6 ∨ v 7
  c991 : ¬ v 88 ∨ v 4 ∨ ¬ v 50 ∨ v 63 ∨ v 70
  c992 : ¬ v 88 ∨ v 4 ∨ ¬ v 50 ∨ v 63 ∨ ¬ v 64
  c993 : ¬ v 88 ∨ v 4 ∨ ¬ v 50 ∨ v 63 ∨ v 7
  c994 : ¬ v 88 ∨ v 4 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 70

structure Input8 (v : Nat → Prop) : Prop where
  c997 : ¬ v 88 ∨ v 4 ∨ ¬ v 50 ∨ v 6 ∨ v 70
  c1000 : ¬ v 88 ∨ v 4 ∨ v 5 ∨ v 63 ∨ v 70
  c1001 : ¬ v 88 ∨ v 4 ∨ v 5 ∨ v 63 ∨ ¬ v 64
  c1002 : ¬ v 88 ∨ v 4 ∨ v 5 ∨ v 63 ∨ v 7
  c1003 : ¬ v 88 ∨ v 4 ∨ v 5 ∨ ¬ v 57 ∨ v 70
  c1006 : ¬ v 88 ∨ v 4 ∨ v 5 ∨ v 6 ∨ v 70
  c1009 : ¬ v 89 ∨ v 5 ∨ v 56 ∨ v 63 ∨ v 70
  c1013 : ¬ v 89 ∨ v 5 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 64
  c1015 : ¬ v 89 ∨ v 5 ∨ v 56 ∨ v 6 ∨ v 70
  c1018 : ¬ v 89 ∨ v 5 ∨ ¬ v 50 ∨ v 63 ∨ v 70
  c1020 : ¬ v 89 ∨ v 5 ∨ ¬ v 50 ∨ v 63 ∨ v 7
  c1021 : ¬ v 89 ∨ v 5 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 70
  c1024 : ¬ v 89 ∨ v 5 ∨ ¬ v 50 ∨ v 6 ∨ v 70
  c1027 : ¬ v 89 ∨ v 5 ∨ v 63 ∨ v 70
  c1028 : ¬ v 89 ∨ v 5 ∨ v 63 ∨ ¬ v 64
  c1029 : ¬ v 89 ∨ v 5 ∨ v 63 ∨ v 7
  c1030 : ¬ v 89 ∨ v 5 ∨ ¬ v 57 ∨ v 70
  c1032 : ¬ v 89 ∨ v 5 ∨ ¬ v 57 ∨ v 7
  c1033 : ¬ v 89 ∨ v 5 ∨ v 6 ∨ v 70
  c1034 : ¬ v 89 ∨ v 5 ∨ v 6 ∨ ¬ v 64
  c1035 : ¬ v 89 ∨ v 5 ∨ v 6 ∨ v 7
  c1036 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ v 63 ∨ v 70
  c1039 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ ¬ v 57 ∨ v 70
  c1040 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 64
  c1041 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ ¬ v 57 ∨ v 7
  c1042 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ v 70
  c1043 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ ¬ v 64
  c1044 : ¬ v 90 ∨ v 6 ∨ v 56 ∨ v 7
  c1048 : ¬ v 90 ∨ v 6 ∨ ¬ v 50 ∨ ¬ v 57 ∨ v 70
  c1051 : ¬ v 90 ∨ v 6 ∨ ¬ v 50 ∨ v 70
  c1053 : ¬ v 90 ∨ v 6 ∨ ¬ v 50 ∨ v 7
  c1060 : ¬ v 90 ∨ v 6 ∨ v 5 ∨ v 70
  c1063 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ v 63 ∨ v 70
  c1064 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ v 63 ∨ ¬ v 64
  c1065 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ v 63
  c1066 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ ¬ v 57 ∨ v 70
  c1067 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ ¬ v 57 ∨ ¬ v 64
  c1068 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ ¬ v 57
  c1069 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ v 6 ∨ v 70
  c1070 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ v 6 ∨ ¬ v 64
  c1071 : ¬ v 91 ∨ v 7 ∨ v 56 ∨ v 6
  c1072 : ¬ v 91 ∨ v 7 ∨ ¬ v 50 ∨ v 63 ∨ v 70
  c1073 : ¬ v 91 ∨ v 7 ∨ ¬ v 50 ∨ v 63 ∨ ¬ v 64
  c1074 : ¬ v 91 ∨ v 7 ∨ ¬ v 50 ∨ v 63
  c1077 : ¬ v 91 ∨ v 7 ∨ ¬ v 50 ∨ ¬ v 57
  c1079 : ¬ v 91 ∨ v 7 ∨ ¬ v 50 ∨ v 6 ∨ ¬ v 64
  c1080 : ¬ v 91 ∨ v 7 ∨ ¬ v 50 ∨ v 6
  c1081 : ¬ v 91 ∨ v 7 ∨ v 5 ∨ v 63 ∨ v 70
  c1082 : ¬ v 91 ∨ v 7 ∨ v 5 ∨ v 63 ∨ ¬ v 64
  c1083 : ¬ v 91 ∨ v 7 ∨ v 5 ∨ v 63
  c1086 : ¬ v 91 ∨ v 7 ∨ v 5 ∨ ¬ v 57
  c1089 : ¬ v 91 ∨ v 7 ∨ v 5 ∨ v 6
  c1090 : v 8 ∨ v 50 ∨ v 57 ∨ v 64
  c1091 : v 8 ∨ v 50 ∨ v 57 ∨ ¬ v 65
  c1092 : v 8 ∨ v 50 ∨ v 57 ∨ v 14
  c1093 : v 8 ∨ v 50 ∨ ¬ v 58 ∨ v 64
  c1094 : v 8 ∨ v 50 ∨ ¬ v 58 ∨ ¬ v 65
  c1095 : v 8 ∨ v 50 ∨ ¬ v 58 ∨ v 14
  c1096 : v 8 ∨ v 50 ∨ v 13 ∨ v 64
  c1097 : v 8 ∨ v 50 ∨ v 13 ∨ ¬ v 65
  c1098 : v 8 ∨ v 50 ∨ v 13 ∨ v 14
  c1099 : v 8 ∨ ¬ v 51 ∨ v 57 ∨ v 64
  c1101 : v 8 ∨ ¬ v 51 ∨ v 57 ∨ v 14
  c1105 : v 8 ∨ ¬ v 51 ∨ v 13 ∨ v 64
  c1108 : v 8 ∨ v 12 ∨ v 57 ∨ v 64
  c1109 : v 8 ∨ v 12 ∨ v 57 ∨ ¬ v 65
  c1110 : v 8 ∨ v 12 ∨ v 57 ∨ v 14
  c1114 : v 8 ∨ v 12 ∨ v 13 ∨ v 64
  c1115 : v 8 ∨ v 12 ∨ v 13 ∨ ¬ v 65
  c1116 : v 8 ∨ v 12 ∨ v 13 ∨ v 14
  c1123 : v 10 ∨ v 52 ∨ v 13 ∨ v 66
  c1125 : v 10 ∨ v 52 ∨ v 13 ∨ v 14
  c1135 : v 10 ∨ v 12 ∨ v 59 ∨ v 66
  c1141 : v 10 ∨ v 12 ∨ v 13 ∨ v 66
  c1144 : v 11 ∨ v 53 ∨ v 60 ∨ v 67
  c1146 : v 11 ∨ v 53 ∨ v 60 ∨ v 14
  c1147 : v 11 ∨ v 53 ∨ ¬ v 58 ∨ v 67
  c1150 : v 11 ∨ v 53 ∨ v 13 ∨ v 67
  c1152 : v 11 ∨ v 53 ∨ v 13 ∨ v 14
  c1153 : v 11 ∨ ¬ v 51 ∨ v 60 ∨ v 67

structure Input9 (v : Nat → Prop) : Prop where
  c1162 : v 11 ∨ v 12 ∨ v 60 ∨ v 67
  c1163 : v 11 ∨ v 12 ∨ v 60 ∨ ¬ v 65
  c1164 : v 11 ∨ v 12 ∨ v 60 ∨ v 14
  c1173 : ¬ v 71 ∨ v 8 ∨ v 54 ∨ v 61 ∨ v 14
  c1177 : ¬ v 71 ∨ v 8 ∨ v 54 ∨ v 13 ∨ v 68
  c1188 : ¬ v 71 ∨ v 8 ∨ ¬ v 51 ∨ v 13 ∨ v 14
  c1189 : ¬ v 71 ∨ v 8 ∨ v 12 ∨ v 61 ∨ v 68
  c1192 : ¬ v 71 ∨ v 8 ∨ v 12 ∨ ¬ v 58 ∨ v 68
  c1195 : ¬ v 71 ∨ v 8 ∨ v 12 ∨ v 13 ∨ v 68
  c1198 : ¬ v 72 ∨ v 9 ∨ v 54 ∨ v 61 ∨ v 68
  c1204 : ¬ v 72 ∨ v 9 ∨ v 54 ∨ v 13 ∨ v 68
  c1216 : ¬ v 72 ∨ v 9 ∨ v 12 ∨ v 61 ∨ v 68
  c1222 : ¬ v 72 ∨ v 9 ∨ v 12 ∨ v 13 ∨ v 68
  c1225 : ¬ v 73 ∨ v 10 ∨ v 54 ∨ v 61 ∨ v 68
  c1243 : ¬ v 73 ∨ v 10 ∨ v 12 ∨ v 61 ∨ v 68
  c1249 : ¬ v 73 ∨ v 10 ∨ v 12 ∨ v 13 ∨ v 68
  c1252 : ¬ v 74 ∨ v 11 ∨ v 54 ∨ v 61 ∨ v 68
  c1254 : ¬ v 74 ∨ v 11 ∨ v 54 ∨ v 61 ∨ v 14
  c1279 : ¬ v 75 ∨ v 12 ∨ v 54 ∨ v 61 ∨ v 68
  c1281 : ¬ v 75 ∨ v 12 ∨ v 54 ∨ v 61 ∨ v 14
  c1285 : ¬ v 75 ∨ v 12 ∨ v 54 ∨ v 13 ∨ v 68
  c1297 : ¬ v 75 ∨ v 12 ∨ v 61 ∨ v 68
  c1298 : ¬ v 75 ∨ v 12 ∨ v 61 ∨ ¬ v 65
  c1299 : ¬ v 75 ∨ v 12 ∨ v 61 ∨ v 14
  c1303 : ¬ v 75 ∨ v 12 ∨ v 13 ∨ v 68
  c1304 : ¬ v 75 ∨ v 12 ∨ v 13 ∨ ¬ v 65
  c1306 : ¬ v 76 ∨ v 13 ∨ v 54 ∨ v 61 ∨ v 68
  c1312 : ¬ v 76 ∨ v 13 ∨ v 54 ∨ v 68
  c1313 : ¬ v 76 ∨ v 13 ∨ v 54 ∨ ¬ v 65
  c1314 : ¬ v 76 ∨ v 13 ∨ v 54 ∨ v 14
  c1321 : ¬ v 76 ∨ v 13 ∨ ¬ v 51 ∨ v 68
  c1330 : ¬ v 76 ∨ v 13 ∨ v 12 ∨ v 68
  c1335 : ¬ v 77 ∨ v 14 ∨ v 54 ∨ v 61
  c1338 : ¬ v 77 ∨ v 14 ∨ v 54 ∨ ¬ v 58
  c1341 : ¬ v 77 ∨ v 14 ∨ v 54 ∨ v 13
  c1344 : ¬ v 77 ∨ v 14 ∨ ¬ v 51 ∨ v 61
  c1353 : ¬ v 77 ∨ v 14 ∨ v 12 ∨ v 61
  c1362 : ¬ v 78 ∨ v 8 ∨ v 55 ∨ v 62 ∨ v 14
  c1366 : ¬ v 78 ∨ v 8 ∨ v 55 ∨ v 13 ∨ v 69
  c1368 : ¬ v 78 ∨ v 8 ∨ v 55 ∨ v 13 ∨ v 14
  c1378 : ¬ v 78 ∨ v 8 ∨ v 12 ∨ v 62 ∨ v 69
  c1380 : ¬ v 78 ∨ v 8 ∨ v 12 ∨ v 62 ∨ v 14
  c1387 : ¬ v 79 ∨ v 9 ∨ v 55 ∨ v 62 ∨ v 69
  c1389 : ¬ v 79 ∨ v 9 ∨ v 55 ∨ v 62 ∨ v 14
  c1405 : ¬ v 79 ∨ v 9 ∨ v 12 ∨ v 62 ∨ v 69
  c1411 : ¬ v 79 ∨ v 9 ∨ v 12 ∨ v 13 ∨ v 69
  c1441 : ¬ v 81 ∨ v 11 ∨ v 55 ∨ v 62 ∨ v 69
  c1442 : ¬ v 81 ∨ v 11 ∨ v 55 ∨ v 62 ∨ ¬ v 65
  c1443 : ¬ v 81 ∨ v 11 ∨ v 55 ∨ v 62 ∨ v 14
  c1444 : ¬ v 81 ∨ v 11 ∨ v 55 ∨ ¬ v 58 ∨ v 69
  c1446 : ¬ v 81 ∨ v 11 ∨ v 55 ∨ ¬ v 58 ∨ v 14
  c1447 : ¬ v 81 ∨ v 11 ∨ v 55 ∨ v 13 ∨ v 69
  c1459 : ¬ v 81 ∨ v 11 ∨ v 12 ∨ v 62 ∨ v 69
  c1486 : ¬ v 82 ∨ v 12 ∨ v 62 ∨ v 69
  c1487 : ¬ v 82 ∨ v 12 ∨ v 62 ∨ ¬ v 65
  c1488 : ¬ v 82 ∨ v 12 ∨ v 62 ∨ v 14
  c1492 : ¬ v 82 ∨ v 12 ∨ v 13 ∨ v 69
  c1498 : ¬ v 83 ∨ v 13 ∨ v 55 ∨ ¬ v 58 ∨ v 69
  c1501 : ¬ v 83 ∨ v 13 ∨ v 55 ∨ v 69
  c1502 : ¬ v 83 ∨ v 13 ∨ v 55 ∨ ¬ v 65
  c1503 : ¬ v 83 ∨ v 13 ∨ v 55 ∨ v 14
  c1519 : ¬ v 83 ∨ v 13 ∨ v 12 ∨ v 69
  c1524 : ¬ v 84 ∨ v 14 ∨ v 55 ∨ v 62
  c1527 : ¬ v 84 ∨ v 14 ∨ v 55 ∨ ¬ v 58
  c1530 : ¬ v 84 ∨ v 14 ∨ v 55 ∨ v 13
  c1533 : ¬ v 84 ∨ v 14 ∨ ¬ v 51 ∨ v 62
  c1542 : ¬ v 84 ∨ v 14 ∨ v 12 ∨ v 62
  c1551 : ¬ v 85 ∨ v 8 ∨ v 56 ∨ v 63 ∨ v 14
  c1555 : ¬ v 85 ∨ v 8 ∨ v 56 ∨ v 13 ∨ v 70
  c1557 : ¬ v 85 ∨ v 8 ∨ v 56 ∨ v 13 ∨ v 14
  c1566 : ¬ v 85 ∨ v 8 ∨ ¬ v 51 ∨ v 13 ∨ v 14
  c1567 : ¬ v 85 ∨ v 8 ∨ v 12 ∨ v 63 ∨ v 70
  c1570 : ¬ v 85 ∨ v 8 ∨ v 12 ∨ ¬ v 58 ∨ v 70
  c1573 : ¬ v 85 ∨ v 8 ∨ v 12 ∨ v 13 ∨ v 70
  c1574 : ¬ v 85 ∨ v 8 ∨ v 12 ∨ v 13 ∨ ¬ v 65
  c1575 : ¬ v 85 ∨ v 8 ∨ v 12 ∨ v 13 ∨ v 14
  c1595 : ¬ v 86 ∨ v 9 ∨ v 12 ∨ v 63 ∨ ¬ v 65
  c1600 : ¬ v 86 ∨ v 9 ∨ v 12 ∨ v 13 ∨ v 70
  c1630 : ¬ v 88 ∨ v 11 ∨ v 56 ∨ v 63 ∨ v 70
  c1633 : ¬ v 88 ∨ v 11 ∨ v 56 ∨ ¬ v 58 ∨ v 70

structure Input10 (v : Nat → Prop) : Prop where
  c1636 : ¬ v 88 ∨ v 11 ∨ v 56 ∨ v 13 ∨ v 70
  c1639 : ¬ v 88 ∨ v 11 ∨ ¬ v 51 ∨ v 63 ∨ v 70
  c1648 : ¬ v 88 ∨ v 11 ∨ v 12 ∨ v 63 ∨ v 70
  c1651 : ¬ v 88 ∨ v 11 ∨ v 12 ∨ ¬ v 58 ∨ v 70
  c1652 : ¬ v 88 ∨ v 11 ∨ v 12 ∨ ¬ v 58 ∨ ¬ v 65
  c1654 : ¬ v 88 ∨ v 11 ∨ v 12 ∨ v 13 ∨ v 70
  c1675 : ¬ v 89 ∨ v 12 ∨ v 63 ∨ v 70
  c1678 : ¬ v 89 ∨ v 12 ∨ ¬ v 58 ∨ v 70
  c1681 : ¬ v 89 ∨ v 12 ∨ v 13 ∨ v 70
  c1690 : ¬ v 90 ∨ v 13 ∨ v 56 ∨ v 70
  c1691 : ¬ v 90 ∨ v 13 ∨ v 56 ∨ ¬ v 65
  c1692 : ¬ v 90 ∨ v 13 ∨ v 56 ∨ v 14
  c1699 : ¬ v 90 ∨ v 13 ∨ ¬ v 51 ∨ v 70
  c1708 : ¬ v 90 ∨ v 13 ∨ v 12 ∨ v 70
  c1713 : ¬ v 91 ∨ v 14 ∨ v 56 ∨ v 63
  c1714 : ¬ v 91 ∨ v 14 ∨ v 56 ∨ ¬ v 58 ∨ v 70
  c1716 : ¬ v 91 ∨ v 14 ∨ v 56 ∨ ¬ v 58
  c1719 : ¬ v 91 ∨ v 14 ∨ v 56 ∨ v 13
  c1722 : ¬ v 91 ∨ v 14 ∨ ¬ v 51 ∨ v 63
  c1731 : ¬ v 91 ∨ v 14 ∨ v 12 ∨ v 63
  c1738 : v 15 ∨ v 50 ∨ v 57 ∨ v 64
  c1739 : v 15 ∨ v 50 ∨ v 57 ∨ ¬ v 66
  c1740 : v 15 ∨ v 50 ∨ v 57 ∨ v 21
  c1741 : v 15 ∨ v 50 ∨ ¬ v 59 ∨ v 64
  c1743 : v 15 ∨ v 50 ∨ ¬ v 59 ∨ v 21
  c1744 : v 15 ∨ v 50 ∨ v 20 ∨ v 64
  c1745 : v 15 ∨ v 50 ∨ v 20 ∨ ¬ v 66
  c1746 : v 15 ∨ v 50 ∨ v 20 ∨ v 21
  c1747 : v 15 ∨ ¬ v 52 ∨ v 57 ∨ v 64
  c1748 : v 15 ∨ ¬ v 52 ∨ v 57 ∨ ¬ v 66
  c1749 : v 15 ∨ ¬ v 52 ∨ v 57 ∨ v 21
  c1753 : v 15 ∨ ¬ v 52 ∨ v 20 ∨ v 64
  c1756 : v 15 ∨ v 19 ∨ v 57 ∨ v 64
  c1757 : v 15 ∨ v 19 ∨ v 57 ∨ ¬ v 66
  c1758 : v 15 ∨ v 19 ∨ v 57 ∨ v 21
  c1759 : v 15 ∨ v 19 ∨ ¬ v 59 ∨ v 64
  c1760 : v 15 ∨ v 19 ∨ ¬ v 59 ∨ ¬ v 66
  c1761 : v 15 ∨ v 19 ∨ ¬ v 59 ∨ v 21
  c1762 : v 15 ∨ v 19 ∨ v 20 ∨ v 64
  c1763 : v 15 ∨ v 19 ∨ v 20 ∨ ¬ v 66
  c1764 : v 15 ∨ v 19 ∨ v 20 ∨ v 21
  c1767 : v 16 ∨ v 51 ∨ v 58 ∨ v 21
  c1793 : v 18 ∨ v 53 ∨ v 60 ∨ ¬ v 66
  c1794 : v 18 ∨ v 53 ∨ v 60 ∨ v 21
  c1798 : v 18 ∨ v 53 ∨ v 20 ∨ v 67
  c1799 : v 18 ∨ v 53 ∨ v 20 ∨ ¬ v 66
  c1800 : v 18 ∨ v 53 ∨ v 20 ∨ v 21
  c1801 : v 18 ∨ ¬ v 52 ∨ v 60 ∨ v 67
  c1810 : v 18 ∨ v 19 ∨ v 60 ∨ v 67
  c1811 : v 18 ∨ v 19 ∨ v 60 ∨ ¬ v 66
  c1812 : v 18 ∨ v 19 ∨ v 60 ∨ v 21
  c1815 : v 18 ∨ v 19 ∨ ¬ v 59 ∨ v 21
  c1818 : v 18 ∨ v 19 ∨ v 20 ∨ v 21
  c1820 : ¬ v 71 ∨ v 15 ∨ v 54 ∨ v 61 ∨ ¬ v 66
  c1821 : ¬ v 71 ∨ v 15 ∨ v 54 ∨ v 61 ∨ v 21
  c1822 : ¬ v 71 ∨ v 15 ∨ v 54 ∨ ¬ v 59 ∨ v 68
  c1825 : ¬ v 71 ∨ v 15 ∨ v 54 ∨ v 20 ∨ v 68
  c1827 : ¬ v 71 ∨ v 15 ∨ v 54 ∨ v 20 ∨ v 21
  c1828 : ¬ v 71 ∨ v 15 ∨ ¬ v 52 ∨ v 61 ∨ v 68
  c1837 : ¬ v 71 ∨ v 15 ∨ v 19 ∨ v 61 ∨ v 68
  c1838 : ¬ v 71 ∨ v 15 ∨ v 19 ∨ v 61 ∨ ¬ v 66
  c1839 : ¬ v 71 ∨ v 15 ∨ v 19 ∨ v 61 ∨ v 21
  c1846 : ¬ v 72 ∨ v 16 ∨ v 54 ∨ v 61 ∨ v 68
  c1852 : ¬ v 72 ∨ v 16 ∨ v 54 ∨ v 20 ∨ v 68
  c1870 : ¬ v 72 ∨ v 16 ∨ v 19 ∨ v 20 ∨ v 68
  c1873 : ¬ v 73 ∨ v 17 ∨ v 54 ∨ v 61 ∨ v 68
  c1874 : ¬ v 73 ∨ v 17 ∨ v 54 ∨ v 61 ∨ ¬ v 66
  c1876 : ¬ v 73 ∨ v 17 ∨ v 54 ∨ ¬ v 59 ∨ v 68
  c1879 : ¬ v 73 ∨ v 17 ∨ v 54 ∨ v 20 ∨ v 68
  c1882 : ¬ v 73 ∨ v 17 ∨ ¬ v 52 ∨ v 61 ∨ v 68
  c1891 : ¬ v 73 ∨ v 17 ∨ v 19 ∨ v 61 ∨ v 68
  c1897 : ¬ v 73 ∨ v 17 ∨ v 19 ∨ v 20 ∨ v 68
  c1901 : ¬ v 74 ∨ v 18 ∨ v 54 ∨ v 61 ∨ ¬ v 66
  c1906 : ¬ v 74 ∨ v 18 ∨ v 54 ∨ v 20 ∨ v 68
  c1918 : ¬ v 74 ∨ v 18 ∨ v 19 ∨ v 61 ∨ v 68
  c1927 : ¬ v 75 ∨ v 19 ∨ v 54 ∨ v 61 ∨ v 68
  c1933 : ¬ v 75 ∨ v 19 ∨ v 54 ∨ v 20 ∨ v 68
  c1942 : ¬ v 75 ∨ v 19 ∨ ¬ v 52 ∨ v 20 ∨ v 68
  c1945 : ¬ v 75 ∨ v 19 ∨ v 61 ∨ v 68
  c1946 : ¬ v 75 ∨ v 19 ∨ v 61 ∨ ¬ v 66

structure Input11 (v : Nat → Prop) : Prop where
  c1947 : ¬ v 75 ∨ v 19 ∨ v 61 ∨ v 21
  c1948 : ¬ v 75 ∨ v 19 ∨ ¬ v 59 ∨ v 68
  c1951 : ¬ v 75 ∨ v 19 ∨ v 20 ∨ v 68
  c1952 : ¬ v 75 ∨ v 19 ∨ v 20 ∨ ¬ v 66
  c1953 : ¬ v 75 ∨ v 19 ∨ v 20 ∨ v 21
  c1954 : ¬ v 76 ∨ v 20 ∨ v 54 ∨ v 61 ∨ v 68
  c1960 : ¬ v 76 ∨ v 20 ∨ v 54 ∨ v 68
  c1961 : ¬ v 76 ∨ v 20 ∨ v 54 ∨ ¬ v 66
  c1962 : ¬ v 76 ∨ v 20 ∨ v 54 ∨ v 21
  c1966 : ¬ v 76 ∨ v 20 ∨ ¬ v 52 ∨ ¬ v 59 ∨ v 68
  c1969 : ¬ v 76 ∨ v 20 ∨ ¬ v 52 ∨ v 68
  c1972 : ¬ v 76 ∨ v 20 ∨ v 19 ∨ v 61 ∨ v 68
  c1978 : ¬ v 76 ∨ v 20 ∨ v 19 ∨ v 68
  c1979 : ¬ v 76 ∨ v 20 ∨ v 19 ∨ ¬ v 66
  c1981 : ¬ v 77 ∨ v 21 ∨ v 54 ∨ v 61 ∨ v 68
  c1983 : ¬ v 77 ∨ v 21 ∨ v 54 ∨ v 61
  c1984 : ¬ v 77 ∨ v 21 ∨ v 54 ∨ ¬ v 59 ∨ v 68
  c1986 : ¬ v 77 ∨ v 21 ∨ v 54 ∨ ¬ v 59
  c1987 : ¬ v 77 ∨ v 21 ∨ v 54 ∨ v 20 ∨ v 68
  c1989 : ¬ v 77 ∨ v 21 ∨ v 54 ∨ v 20
  c1992 : ¬ v 77 ∨ v 21 ∨ ¬ v 52 ∨ v 61
  c1999 : ¬ v 77 ∨ v 21 ∨ v 19 ∨ v 61 ∨ v 68
  c2001 : ¬ v 77 ∨ v 21 ∨ v 19 ∨ v 61
  c2005 : ¬ v 77 ∨ v 21 ∨ v 19 ∨ v 20 ∨ v 68
  c2007 : ¬ v 77 ∨ v 21 ∨ v 19 ∨ v 20
  c2009 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ v 62 ∨ ¬ v 66
  c2010 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ v 62 ∨ v 21
  c2011 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ ¬ v 59 ∨ v 69
  c2012 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ ¬ v 59 ∨ ¬ v 66
  c2014 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ v 20 ∨ v 69
  c2015 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ v 20 ∨ ¬ v 66
  c2016 : ¬ v 78 ∨ v 15 ∨ v 55 ∨ v 20 ∨ v 21
  c2017 : ¬ v 78 ∨ v 15 ∨ ¬ v 52 ∨ v 62 ∨ v 69
  c2019 : ¬ v 78 ∨ v 15 ∨ ¬ v 52 ∨ v 62 ∨ v 21
  c2026 : ¬ v 78 ∨ v 15 ∨ v 19 ∨ v 62 ∨ v 69
  c2028 : ¬ v 78 ∨ v 15 ∨ v 19 ∨ v 62 ∨ v 21
  c2029 : ¬ v 78 ∨ v 15 ∨ v 19 ∨ ¬ v 59 ∨ v 69
  c2032 : ¬ v 78 ∨ v 15 ∨ v 19 ∨ v 20 ∨ v 69
  c2053 : ¬ v 79 ∨ v 16 ∨ v 19 ∨ v 62 ∨ v 69
  c2064 : ¬ v 80 ∨ v 17 ∨ v 55 ∨ v 62 ∨ v 21
  c2068 : ¬ v 80 ∨ v 17 ∨ v 55 ∨ v 20 ∨ v 69
  c2080 : ¬ v 80 ∨ v 17 ∨ v 19 ∨ v 62 ∨ v 69
  c2081 : ¬ v 80 ∨ v 17 ∨ v 19 ∨ v 62 ∨ ¬ v 66
  c2086 : ¬ v 80 ∨ v 17 ∨ v 19 ∨ v 20 ∨ v 69
  c2089 : ¬ v 81 ∨ v 18 ∨ v 55 ∨ v 62 ∨ v 69
  c2113 : ¬ v 81 ∨ v 18 ∨ v 19 ∨ v 20 ∨ v 69
  c2116 : ¬ v 82 ∨ v 19 ∨ v 55 ∨ v 62 ∨ v 69
  c2119 : ¬ v 82 ∨ v 19 ∨ v 55 ∨ ¬ v 59 ∨ v 69
  c2122 : ¬ v 82 ∨ v 19 ∨ v 55 ∨ v 20 ∨ v 69
  c2134 : ¬ v 82 ∨ v 19 ∨ v 62 ∨ v 69
  c2135 : ¬ v 82 ∨ v 19 ∨ v 62 ∨ ¬ v 66
  c2136 : ¬ v 82 ∨ v 19 ∨ v 62 ∨ v 21
  c2137 : ¬ v 82 ∨ v 19 ∨ ¬ v 59 ∨ v 69
  c2140 : ¬ v 82 ∨ v 19 ∨ v 20 ∨ v 69
  c2145 : ¬ v 83 ∨ v 20 ∨ v 55 ∨ v 62 ∨ v 21
  c2149 : ¬ v 83 ∨ v 20 ∨ v 55 ∨ v 69
  c2151 : ¬ v 83 ∨ v 20 ∨ v 55 ∨ v 21
  c2152 : ¬ v 83 ∨ v 20 ∨ ¬ v 52 ∨ v 62 ∨ v 69
  c2158 : ¬ v 83 ∨ v 20 ∨ ¬ v 52 ∨ v 69
  c2167 : ¬ v 83 ∨ v 20 ∨ v 19 ∨ v 69
  c2169 : ¬ v 83 ∨ v 20 ∨ v 19 ∨ v 21
  c2172 : ¬ v 84 ∨ v 21 ∨ v 55 ∨ v 62
  c2175 : ¬ v 84 ∨ v 21 ∨ v 55 ∨ ¬ v 59
  c2178 : ¬ v 84 ∨ v 21 ∨ v 55 ∨ v 20
  c2181 : ¬ v 84 ∨ v 21 ∨ ¬ v 52 ∨ v 62
  c2187 : ¬ v 84 ∨ v 21 ∨ ¬ v 52 ∨ v 20
  c2190 : ¬ v 84 ∨ v 21 ∨ v 19 ∨ v 62
  c2199 : ¬ v 85 ∨ v 15 ∨ v 56 ∨ v 63 ∨ v 21
  c2200 : ¬ v 85 ∨ v 15 ∨ v 56 ∨ ¬ v 59 ∨ v 70
  c2201 : ¬ v 85 ∨ v 15 ∨ v 56 ∨ ¬ v 59 ∨ ¬ v 66
  c2203 : ¬ v 85 ∨ v 15 ∨ v 56 ∨ v 20 ∨ v 70
  c2204 : ¬ v 85 ∨ v 15 ∨ v 56 ∨ v 20 ∨ ¬ v 66
  c2205 : ¬ v 85 ∨ v 15 ∨ v 56 ∨ v 20 ∨ v 21
  c2206 : ¬ v 85 ∨ v 15 ∨ ¬ v 52 ∨ v 63 ∨ v 70
  c2207 : ¬ v 85 ∨ v 15 ∨ ¬ v 52 ∨ v 63 ∨ ¬ v 66
  c2209 : ¬ v 85 ∨ v 15 ∨ ¬ v 52 ∨ ¬ v 59 ∨ v 70
  c2215 : ¬ v 85 ∨ v 15 ∨ v 19 ∨ v 63 ∨ v 70
  c2217 : ¬ v 85 ∨ v 15 ∨ v 19 ∨ v 63 ∨ v 21
  c2218 : ¬ v 85 ∨ v 15 ∨ v 19 ∨ ¬ v 59 ∨ v 70
  c2221 : ¬ v 85 ∨ v 15 ∨ v 19 ∨ v 20 ∨ v 70

structure Input12 (v : Nat → Prop) : Prop where
  c2252 : ¬ v 87 ∨ v 17 ∨ v 56 ∨ v 63 ∨ ¬ v 66
  c2275 : ¬ v 87 ∨ v 17 ∨ v 19 ∨ v 20 ∨ v 70
  c2276 : ¬ v 87 ∨ v 17 ∨ v 19 ∨ v 20 ∨ ¬ v 66
  c2278 : ¬ v 88 ∨ v 18 ∨ v 56 ∨ v 63 ∨ v 70
  c2284 : ¬ v 88 ∨ v 18 ∨ v 56 ∨ v 20 ∨ v 70
  c2293 : ¬ v 88 ∨ v 18 ∨ ¬ v 52 ∨ v 20 ∨ v 70
  c2298 : ¬ v 88 ∨ v 18 ∨ v 19 ∨ v 63 ∨ v 21
  c2308 : ¬ v 89 ∨ v 19 ∨ v 56 ∨ ¬ v 59 ∨ v 70
  c2311 : ¬ v 89 ∨ v 19 ∨ v 56 ∨ v 20 ∨ v 70
  c2323 : ¬ v 89 ∨ v 19 ∨ v 63 ∨ v 70
  c2325 : ¬ v 89 ∨ v 19 ∨ v 63 ∨ v 21
  c2326 : ¬ v 89 ∨ v 19 ∨ ¬ v 59 ∨ v 70
  c2329 : ¬ v 89 ∨ v 19 ∨ v 20 ∨ v 70
  c2331 : ¬ v 89 ∨ v 19 ∨ v 20 ∨ v 21
  c2337 : ¬ v 90 ∨ v 20 ∨ v 56 ∨ ¬ v 59 ∨ v 21
  c2338 : ¬ v 90 ∨ v 20 ∨ v 56 ∨ v 70
  c2339 : ¬ v 90 ∨ v 20 ∨ v 56 ∨ ¬ v 66
  c2340 : ¬ v 90 ∨ v 20 ∨ v 56 ∨ v 21
  c2347 : ¬ v 90 ∨ v 20 ∨ ¬ v 52 ∨ v 70
  c2349 : ¬ v 90 ∨ v 20 ∨ ¬ v 52 ∨ v 21
  c2350 : ¬ v 90 ∨ v 20 ∨ v 19 ∨ v 63 ∨ v 70
  c2356 : ¬ v 90 ∨ v 20 ∨ v 19 ∨ v 70
  c2358 : ¬ v 90 ∨ v 20 ∨ v 19 ∨ v 21
  c2359 : ¬ v 91 ∨ v 21 ∨ v 56 ∨ v 63 ∨ v 70
  c2361 : ¬ v 91 ∨ v 21 ∨ v 56 ∨ v 63
  c2367 : ¬ v 91 ∨ v 21 ∨ v 56 ∨ v 20
  c2377 : ¬ v 91 ∨ v 21 ∨ v 19 ∨ v 63 ∨ v 70
  c2379 : ¬ v 91 ∨ v 21 ∨ v 19 ∨ v 63
  c2383 : ¬ v 91 ∨ v 21 ∨ v 19 ∨ v 20 ∨ v 70
  c2386 : v 22 ∨ v 50 ∨ v 57 ∨ v 64
  c2387 : v 22 ∨ v 50 ∨ v 57 ∨ ¬ v 67
  c2388 : v 22 ∨ v 50 ∨ v 57 ∨ v 28
  c2389 : v 22 ∨ v 50 ∨ ¬ v 60 ∨ v 64
  c2391 : v 22 ∨ v 50 ∨ ¬ v 60 ∨ v 28
  c2392 : v 22 ∨ v 50 ∨ v 27 ∨ v 64
  c2393 : v 22 ∨ v 50 ∨ v 27 ∨ ¬ v 67
  c2394 : v 22 ∨ v 50 ∨ v 27 ∨ v 28
  c2395 : v 22 ∨ ¬ v 53 ∨ v 57 ∨ v 64
  c2396 : v 22 ∨ ¬ v 53 ∨ v 57 ∨ ¬ v 67
  c2397 : v 22 ∨ ¬ v 53 ∨ v 57 ∨ v 28
  c2398 : v 22 ∨ ¬ v 53 ∨ ¬ v 60 ∨ v 64
  c2400 : v 22 ∨ ¬ v 53 ∨ ¬ v 60 ∨ v 28
  c2401 : v 22 ∨ ¬ v 53 ∨ v 27 ∨ v 64
  c2402 : v 22 ∨ ¬ v 53 ∨ v 27 ∨ ¬ v 67
  c2403 : v 22 ∨ ¬ v 53 ∨ v 27 ∨ v 28
  c2404 : v 22 ∨ v 26 ∨ v 57 ∨ v 64
  c2405 : v 22 ∨ v 26 ∨ v 57 ∨ ¬ v 67
  c2406 : v 22 ∨ v 26 ∨ v 57 ∨ v 28
  c2407 : v 22 ∨ v 26 ∨ ¬ v 60 ∨ v 64
  c2408 : v 22 ∨ v 26 ∨ ¬ v 60 ∨ ¬ v 67
  c2409 : v 22 ∨ v 26 ∨ ¬ v 60 ∨ v 28
  c2410 : v 22 ∨ v 26 ∨ v 27 ∨ v 64
  c2411 : v 22 ∨ v 26 ∨ v 27 ∨ ¬ v 67
  c2421 : v 23 ∨ v 51 ∨ v 27 ∨ v 28
  c2441 : v 24 ∨ v 52 ∨ v 59 ∨ ¬ v 67
  c2442 : v 24 ∨ v 52 ∨ v 59 ∨ v 28
  c2446 : v 24 ∨ v 52 ∨ v 27 ∨ v 66
  c2448 : v 24 ∨ v 52 ∨ v 27 ∨ v 28
  c2458 : v 24 ∨ v 26 ∨ v 59 ∨ v 66
  c2460 : v 24 ∨ v 26 ∨ v 59 ∨ v 28
  c2464 : v 24 ∨ v 26 ∨ v 27 ∨ v 66
  c2468 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ v 61 ∨ ¬ v 67
  c2469 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ v 61 ∨ v 28
  c2470 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ ¬ v 60 ∨ v 68
  c2471 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ ¬ v 60 ∨ ¬ v 67
  c2472 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ ¬ v 60 ∨ v 28
  c2473 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ v 27 ∨ v 68
  c2474 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ v 27 ∨ ¬ v 67
  c2475 : ¬ v 71 ∨ v 22 ∨ v 54 ∨ v 27 ∨ v 28
  c2476 : ¬ v 71 ∨ v 22 ∨ ¬ v 53 ∨ v 61 ∨ v 68
  c2477 : ¬ v 71 ∨ v 22 ∨ ¬ v 53 ∨ v 61 ∨ ¬ v 67
  c2478 : ¬ v 71 ∨ v 22 ∨ ¬ v 53 ∨ v 61 ∨ v 28
  c2482 : ¬ v 71 ∨ v 22 ∨ ¬ v 53 ∨ v 27 ∨ v 68
  c2485 : ¬ v 71 ∨ v 22 ∨ v 26 ∨ v 61 ∨ v 68
  c2487 : ¬ v 71 ∨ v 22 ∨ v 26 ∨ v 61 ∨ v 28
  c2491 : ¬ v 71 ∨ v 22 ∨ v 26 ∨ v 27 ∨ v 68
  c2492 : ¬ v 71 ∨ v 22 ∨ v 26 ∨ v 27 ∨ ¬ v 67
  c2524 : ¬ v 73 ∨ v 24 ∨ v 54 ∨ ¬ v 60 ∨ v 68
  c2527 : ¬ v 73 ∨ v 24 ∨ v 54 ∨ v 27 ∨ v 68
  c2536 : ¬ v 73 ∨ v 24 ∨ ¬ v 53 ∨ v 27 ∨ v 68

structure Input13 (v : Nat → Prop) : Prop where
  c2545 : ¬ v 73 ∨ v 24 ∨ v 26 ∨ v 27 ∨ v 68
  c2548 : ¬ v 74 ∨ v 25 ∨ v 54 ∨ v 61 ∨ v 68
  c2549 : ¬ v 74 ∨ v 25 ∨ v 54 ∨ v 61 ∨ ¬ v 67
  c2550 : ¬ v 74 ∨ v 25 ∨ v 54 ∨ v 61 ∨ v 28
  c2551 : ¬ v 74 ∨ v 25 ∨ v 54 ∨ ¬ v 60 ∨ v 68
  c2554 : ¬ v 74 ∨ v 25 ∨ v 54 ∨ v 27 ∨ v 68
  c2555 : ¬ v 74 ∨ v 25 ∨ v 54 ∨ v 27 ∨ ¬ v 67
  c2557 : ¬ v 74 ∨ v 25 ∨ ¬ v 53 ∨ v 61 ∨ v 68
  c2566 : ¬ v 74 ∨ v 25 ∨ v 26 ∨ v 61 ∨ v 68
  c2568 : ¬ v 74 ∨ v 25 ∨ v 26 ∨ v 61 ∨ v 28
  c2572 : ¬ v 74 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 68
  c2574 : ¬ v 74 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 28
  c2575 : ¬ v 75 ∨ v 26 ∨ v 54 ∨ v 61 ∨ v 68
  c2577 : ¬ v 75 ∨ v 26 ∨ v 54 ∨ v 61 ∨ v 28
  c2593 : ¬ v 75 ∨ v 26 ∨ v 61 ∨ v 68
  c2594 : ¬ v 75 ∨ v 26 ∨ v 61 ∨ ¬ v 67
  c2595 : ¬ v 75 ∨ v 26 ∨ v 61 ∨ v 28
  c2596 : ¬ v 75 ∨ v 26 ∨ ¬ v 60 ∨ v 68
  c2599 : ¬ v 75 ∨ v 26 ∨ v 27 ∨ v 68
  c2601 : ¬ v 75 ∨ v 26 ∨ v 27 ∨ v 28
  c2604 : ¬ v 76 ∨ v 27 ∨ v 54 ∨ v 61 ∨ v 28
  c2605 : ¬ v 76 ∨ v 27 ∨ v 54 ∨ ¬ v 60 ∨ v 68
  c2608 : ¬ v 76 ∨ v 27 ∨ v 54 ∨ v 68
  c2609 : ¬ v 76 ∨ v 27 ∨ v 54 ∨ ¬ v 67
  c2610 : ¬ v 76 ∨ v 27 ∨ v 54 ∨ v 28
  c2617 : ¬ v 76 ∨ v 27 ∨ ¬ v 53 ∨ v 68
  c2618 : ¬ v 76 ∨ v 27 ∨ ¬ v 53 ∨ ¬ v 67
  c2625 : ¬ v 76 ∨ v 27 ∨ v 26 ∨ ¬ v 60 ∨ v 28
  c2626 : ¬ v 76 ∨ v 27 ∨ v 26 ∨ v 68
  c2628 : ¬ v 76 ∨ v 27 ∨ v 26 ∨ v 28
  c2629 : ¬ v 77 ∨ v 28 ∨ v 54 ∨ v 61 ∨ v 68
  c2631 : ¬ v 77 ∨ v 28 ∨ v 54 ∨ v 61
  c2632 : ¬ v 77 ∨ v 28 ∨ v 54 ∨ ¬ v 60 ∨ v 68
  c2634 : ¬ v 77 ∨ v 28 ∨ v 54 ∨ ¬ v 60
  c2636 : ¬ v 77 ∨ v 28 ∨ v 54 ∨ v 27 ∨ ¬ v 67
  c2637 : ¬ v 77 ∨ v 28 ∨ v 54 ∨ v 27
  c2638 : ¬ v 77 ∨ v 28 ∨ ¬ v 53 ∨ v 61 ∨ v 68
  c2639 : ¬ v 77 ∨ v 28 ∨ ¬ v 53 ∨ v 61 ∨ ¬ v 67
  c2640 : ¬ v 77 ∨ v 28 ∨ ¬ v 53 ∨ v 61
  c2643 : ¬ v 77 ∨ v 28 ∨ ¬ v 53 ∨ ¬ v 60
  c2644 : ¬ v 77 ∨ v 28 ∨ ¬ v 53 ∨ v 27 ∨ v 68
  c2646 : ¬ v 77 ∨ v 28 ∨ ¬ v 53 ∨ v 27
  c2647 : ¬ v 77 ∨ v 28 ∨ v 26 ∨ v 61 ∨ v 68
  c2649 : ¬ v 77 ∨ v 28 ∨ v 26 ∨ v 61
  c2651 : ¬ v 77 ∨ v 28 ∨ v 26 ∨ ¬ v 60 ∨ ¬ v 67
  c2653 : ¬ v 77 ∨ v 28 ∨ v 26 ∨ v 27 ∨ v 68
  c2655 : ¬ v 77 ∨ v 28 ∨ v 26 ∨ v 27
  c2656 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ v 62 ∨ v 69
  c2657 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ v 62 ∨ ¬ v 67
  c2658 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ v 62 ∨ v 28
  c2659 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ ¬ v 60 ∨ v 69
  c2660 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ ¬ v 60 ∨ ¬ v 67
  c2661 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ ¬ v 60 ∨ v 28
  c2662 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ v 27 ∨ v 69
  c2663 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ v 27 ∨ ¬ v 67
  c2664 : ¬ v 78 ∨ v 22 ∨ v 55 ∨ v 27 ∨ v 28
  c2665 : ¬ v 78 ∨ v 22 ∨ ¬ v 53 ∨ v 62 ∨ v 69
  c2666 : ¬ v 78 ∨ v 22 ∨ ¬ v 53 ∨ v 62 ∨ ¬ v 67
  c2667 : ¬ v 78 ∨ v 22 ∨ ¬ v 53 ∨ v 62 ∨ v 28
  c2668 : ¬ v 78 ∨ v 22 ∨ ¬ v 53 ∨ ¬ v 60 ∨ v 69
  c2671 : ¬ v 78 ∨ v 22 ∨ ¬ v 53 ∨ v 27 ∨ v 69
  c2674 : ¬ v 78 ∨ v 22 ∨ v 26 ∨ v 62 ∨ v 69
  c2675 : ¬ v 78 ∨ v 22 ∨ v 26 ∨ v 62 ∨ ¬ v 67
  c2676 : ¬ v 78 ∨ v 22 ∨ v 26 ∨ v 62 ∨ v 28
  c2680 : ¬ v 78 ∨ v 22 ∨ v 26 ∨ v 27 ∨ v 69
  c2683 : ¬ v 79 ∨ v 23 ∨ v 55 ∨ v 62 ∨ v 69
  c2685 : ¬ v 79 ∨ v 23 ∨ v 55 ∨ v 62 ∨ v 28
  c2730 : ¬ v 80 ∨ v 24 ∨ v 26 ∨ v 62 ∨ v 28
  c2734 : ¬ v 80 ∨ v 24 ∨ v 26 ∨ v 27 ∨ v 69
  c2737 : ¬ v 81 ∨ v 25 ∨ v 55 ∨ v 62 ∨ v 69
  c2738 : ¬ v 81 ∨ v 25 ∨ v 55 ∨ v 62 ∨ ¬ v 67
  c2739 : ¬ v 81 ∨ v 25 ∨ v 55 ∨ v 62 ∨ v 28
  c2740 : ¬ v 81 ∨ v 25 ∨ v 55 ∨ ¬ v 60 ∨ v 69
  c2743 : ¬ v 81 ∨ v 25 ∨ v 55 ∨ v 27 ∨ v 69
  c2745 : ¬ v 81 ∨ v 25 ∨ v 55 ∨ v 27 ∨ v 28
  c2746 : ¬ v 81 ∨ v 25 ∨ ¬ v 53 ∨ v 62 ∨ v 69
  c2747 : ¬ v 81 ∨ v 25 ∨ ¬ v 53 ∨ v 62 ∨ ¬ v 67
  c2748 : ¬ v 81 ∨ v 25 ∨ ¬ v 53 ∨ v 62 ∨ v 28
  c2755 : ¬ v 81 ∨ v 25 ∨ v 26 ∨ v 62 ∨ v 69
  c2756 : ¬ v 81 ∨ v 25 ∨ v 26 ∨ v 62 ∨ ¬ v 67

structure Input14 (v : Nat → Prop) : Prop where
  c2757 : ¬ v 81 ∨ v 25 ∨ v 26 ∨ v 62 ∨ v 28
  c2761 : ¬ v 81 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 69
  c2763 : ¬ v 81 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 28
  c2770 : ¬ v 82 ∨ v 26 ∨ v 55 ∨ v 27 ∨ v 69
  c2773 : ¬ v 82 ∨ v 26 ∨ ¬ v 53 ∨ v 62 ∨ v 69
  c2775 : ¬ v 82 ∨ v 26 ∨ ¬ v 53 ∨ v 62 ∨ v 28
  c2782 : ¬ v 82 ∨ v 26 ∨ v 62 ∨ v 69
  c2783 : ¬ v 82 ∨ v 26 ∨ v 62 ∨ ¬ v 67
  c2784 : ¬ v 82 ∨ v 26 ∨ v 62 ∨ v 28
  c2785 : ¬ v 82 ∨ v 26 ∨ ¬ v 60 ∨ v 69
  c2788 : ¬ v 82 ∨ v 26 ∨ v 27 ∨ v 69
  c2791 : ¬ v 83 ∨ v 27 ∨ v 55 ∨ v 62 ∨ v 69
  c2794 : ¬ v 83 ∨ v 27 ∨ v 55 ∨ ¬ v 60 ∨ v 69
  c2797 : ¬ v 83 ∨ v 27 ∨ v 55 ∨ v 69
  c2798 : ¬ v 83 ∨ v 27 ∨ v 55 ∨ ¬ v 67
  c2799 : ¬ v 83 ∨ v 27 ∨ v 55 ∨ v 28
  c2800 : ¬ v 83 ∨ v 27 ∨ ¬ v 53 ∨ v 62 ∨ v 69
  c2801 : ¬ v 83 ∨ v 27 ∨ ¬ v 53 ∨ v 62 ∨ ¬ v 67
  c2806 : ¬ v 83 ∨ v 27 ∨ ¬ v 53 ∨ v 69
  c2808 : ¬ v 83 ∨ v 27 ∨ ¬ v 53 ∨ v 28
  c2809 : ¬ v 83 ∨ v 27 ∨ v 26 ∨ v 62 ∨ v 69
  c2815 : ¬ v 83 ∨ v 27 ∨ v 26 ∨ v 69
  c2817 : ¬ v 83 ∨ v 27 ∨ v 26 ∨ v 28
  c2819 : ¬ v 84 ∨ v 28 ∨ v 55 ∨ v 62 ∨ ¬ v 67
  c2820 : ¬ v 84 ∨ v 28 ∨ v 55 ∨ v 62
  c2822 : ¬ v 84 ∨ v 28 ∨ v 55 ∨ ¬ v 60 ∨ ¬ v 67
  c2823 : ¬ v 84 ∨ v 28 ∨ v 55 ∨ ¬ v 60
  c2824 : ¬ v 84 ∨ v 28 ∨ v 55 ∨ v 27 ∨ v 69
  c2826 : ¬ v 84 ∨ v 28 ∨ v 55 ∨ v 27
  c2827 : ¬ v 84 ∨ v 28 ∨ ¬ v 53 ∨ v 62 ∨ v 69
  c2828 : ¬ v 84 ∨ v 28 ∨ ¬ v 53 ∨ v 62 ∨ ¬ v 67
  c2829 : ¬ v 84 ∨ v 28 ∨ ¬ v 53 ∨ v 62
  c2832 : ¬ v 84 ∨ v 28 ∨ ¬ v 53 ∨ ¬ v 60
  c2838 : ¬ v 84 ∨ v 28 ∨ v 26 ∨ v 62
  c2844 : ¬ v 84 ∨ v 28 ∨ v 26 ∨ v 27
  c2845 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ v 63 ∨ v 70
  c2846 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ v 63 ∨ ¬ v 67
  c2847 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ v 63 ∨ v 28
  c2848 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ ¬ v 60 ∨ v 70
  c2851 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ v 27 ∨ v 70
  c2852 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ v 27 ∨ ¬ v 67
  c2853 : ¬ v 85 ∨ v 22 ∨ v 56 ∨ v 27 ∨ v 28
  c2854 : ¬ v 85 ∨ v 22 ∨ ¬ v 53 ∨ v 63 ∨ v 70
  c2856 : ¬ v 85 ∨ v 22 ∨ ¬ v 53 ∨ v 63 ∨ v 28
  c2857 : ¬ v 85 ∨ v 22 ∨ ¬ v 53 ∨ ¬ v 60 ∨ v 70
  c2860 : ¬ v 85 ∨ v 22 ∨ ¬ v 53 ∨ v 27 ∨ v 70
  c2863 : ¬ v 85 ∨ v 22 ∨ v 26 ∨ v 63 ∨ v 70
  c2865 : ¬ v 85 ∨ v 22 ∨ v 26 ∨ v 63 ∨ v 28
  c2866 : ¬ v 85 ∨ v 22 ∨ v 26 ∨ ¬ v 60 ∨ v 70
  c2869 : ¬ v 85 ∨ v 22 ∨ v 26 ∨ v 27 ∨ v 70
  c2872 : ¬ v 86 ∨ v 23 ∨ v 56 ∨ v 63 ∨ v 70
  c2926 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ v 63 ∨ v 70
  c2927 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ v 63 ∨ ¬ v 67
  c2928 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ v 63 ∨ v 28
  c2929 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ ¬ v 60 ∨ v 70
  c2932 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ v 27 ∨ v 70
  c2933 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ v 27 ∨ ¬ v 67
  c2934 : ¬ v 88 ∨ v 25 ∨ v 56 ∨ v 27 ∨ v 28
  c2935 : ¬ v 88 ∨ v 25 ∨ ¬ v 53 ∨ v 63 ∨ v 70
  c2937 : ¬ v 88 ∨ v 25 ∨ ¬ v 53 ∨ v 63 ∨ v 28
  c2941 : ¬ v 88 ∨ v 25 ∨ ¬ v 53 ∨ v 27 ∨ v 70
  c2942 : ¬ v 88 ∨ v 25 ∨ ¬ v 53 ∨ v 27 ∨ ¬ v 67
  c2943 : ¬ v 88 ∨ v 25 ∨ ¬ v 53 ∨ v 27 ∨ v 28
  c2944 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ v 63 ∨ v 70
  c2945 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ v 63 ∨ ¬ v 67
  c2946 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ v 63 ∨ v 28
  c2947 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ ¬ v 60 ∨ v 70
  c2949 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ ¬ v 60 ∨ v 28
  c2950 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 70
  c2951 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ v 27 ∨ ¬ v 67
  c2952 : ¬ v 88 ∨ v 25 ∨ v 26 ∨ v 27 ∨ v 28
  c2955 : ¬ v 89 ∨ v 26 ∨ v 56 ∨ v 63 ∨ v 28
  c2962 : ¬ v 89 ∨ v 26 ∨ ¬ v 53 ∨ v 63 ∨ v 70
  c2965 : ¬ v 89 ∨ v 26 ∨ ¬ v 53 ∨ ¬ v 60 ∨ v 70
  c2971 : ¬ v 89 ∨ v 26 ∨ v 63 ∨ v 70
  c2972 : ¬ v 89 ∨ v 26 ∨ v 63 ∨ ¬ v 67
  c2973 : ¬ v 89 ∨ v 26 ∨ v 63 ∨ v 28
  c2974 : ¬ v 89 ∨ v 26 ∨ ¬ v 60 ∨ v 70
  c2977 : ¬ v 89 ∨ v 26 ∨ v 27 ∨ v 70
  c2980 : ¬ v 90 ∨ v 27 ∨ v 56 ∨ v 63 ∨ v 70

structure Input15 (v : Nat → Prop) : Prop where
  c2983 : ¬ v 90 ∨ v 27 ∨ v 56 ∨ ¬ v 60 ∨ v 70
  c2986 : ¬ v 90 ∨ v 27 ∨ v 56 ∨ v 70
  c2987 : ¬ v 90 ∨ v 27 ∨ v 56 ∨ ¬ v 67
  c2992 : ¬ v 90 ∨ v 27 ∨ ¬ v 53 ∨ ¬ v 60 ∨ v 70
  c2995 : ¬ v 90 ∨ v 27 ∨ ¬ v 53 ∨ v 70
  c2998 : ¬ v 90 ∨ v 27 ∨ v 26 ∨ v 63 ∨ v 70
  c3001 : ¬ v 90 ∨ v 27 ∨ v 26 ∨ ¬ v 60 ∨ v 70
  c3004 : ¬ v 90 ∨ v 27 ∨ v 26 ∨ v 70
  c3007 : ¬ v 91 ∨ v 28 ∨ v 56 ∨ v 63 ∨ v 70
  c3008 : ¬ v 91 ∨ v 28 ∨ v 56 ∨ v 63 ∨ ¬ v 67
  c3009 : ¬ v 91 ∨ v 28 ∨ v 56 ∨ v 63
  c3012 : ¬ v 91 ∨ v 28 ∨ v 56 ∨ ¬ v 60
  c3015 : ¬ v 91 ∨ v 28 ∨ v 56 ∨ v 27
  c3016 : ¬ v 91 ∨ v 28 ∨ ¬ v 53 ∨ v 63 ∨ v 70
  c3025 : ¬ v 91 ∨ v 28 ∨ v 26 ∨ v 63 ∨ v 70
  c3027 : ¬ v 91 ∨ v 28 ∨ v 26 ∨ v 63
  c3031 : ¬ v 91 ∨ v 28 ∨ v 26 ∨ v 27 ∨ v 70
  c3033 : ¬ v 91 ∨ v 28 ∨ v 26 ∨ v 27
  c3034 : v 29 ∨ v 50 ∨ v 57 ∨ v 64
  c3035 : v 29 ∨ v 50 ∨ v 57 ∨ ¬ v 68
  c3036 : v 29 ∨ v 50 ∨ v 57 ∨ v 35
  c3037 : v 29 ∨ v 50 ∨ ¬ v 61 ∨ v 64
  c3038 : v 29 ∨ v 50 ∨ ¬ v 61 ∨ ¬ v 68
  c3039 : v 29 ∨ v 50 ∨ ¬ v 61 ∨ v 35
  c3040 : v 29 ∨ v 50 ∨ v 34 ∨ v 64
  c3041 : v 29 ∨ v 50 ∨ v 34 ∨ ¬ v 68
  c3042 : v 29 ∨ v 50 ∨ v 34 ∨ v 35
  c3043 : v 29 ∨ ¬ v 54 ∨ v 57 ∨ v 64
  c3044 : v 29 ∨ ¬ v 54 ∨ v 57 ∨ ¬ v 68
  c3045 : v 29 ∨ ¬ v 54 ∨ v 57 ∨ v 35
  c3046 : v 29 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 64
  c3047 : v 29 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 68
  c3048 : v 29 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 35
  c3049 : v 29 ∨ ¬ v 54 ∨ v 34 ∨ v 64
  c3050 : v 29 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3051 : v 29 ∨ ¬ v 54 ∨ v 34 ∨ v 35
  c3052 : v 29 ∨ v 33 ∨ v 57 ∨ v 64
  c3053 : v 29 ∨ v 33 ∨ v 57 ∨ ¬ v 68
  c3054 : v 29 ∨ v 33 ∨ v 57 ∨ v 35
  c3055 : v 29 ∨ v 33 ∨ ¬ v 61 ∨ v 64
  c3056 : v 29 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3057 : v 29 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3058 : v 29 ∨ v 33 ∨ v 34 ∨ v 64
  c3059 : v 29 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3060 : v 29 ∨ v 33 ∨ v 34 ∨ v 35
  c3061 : v 30 ∨ v 51 ∨ v 58 ∨ v 65
  c3062 : v 30 ∨ v 51 ∨ v 58 ∨ ¬ v 68
  c3063 : v 30 ∨ v 51 ∨ v 58 ∨ v 35
  c3067 : v 30 ∨ v 51 ∨ v 34 ∨ v 65
  c3070 : v 30 ∨ ¬ v 54 ∨ v 58 ∨ v 65
  c3071 : v 30 ∨ ¬ v 54 ∨ v 58 ∨ ¬ v 68
  c3072 : v 30 ∨ ¬ v 54 ∨ v 58 ∨ v 35
  c3074 : v 30 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 68
  c3076 : v 30 ∨ ¬ v 54 ∨ v 34 ∨ v 65
  c3077 : v 30 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3078 : v 30 ∨ ¬ v 54 ∨ v 34 ∨ v 35
  c3080 : v 30 ∨ v 33 ∨ v 58 ∨ ¬ v 68
  c3081 : v 30 ∨ v 33 ∨ v 58 ∨ v 35
  c3083 : v 30 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3084 : v 30 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3085 : v 30 ∨ v 33 ∨ v 34 ∨ v 65
  c3086 : v 30 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3087 : v 30 ∨ v 33 ∨ v 34 ∨ v 35
  c3088 : v 31 ∨ v 52 ∨ v 59 ∨ v 66
  c3089 : v 31 ∨ v 52 ∨ v 59 ∨ ¬ v 68
  c3090 : v 31 ∨ v 52 ∨ v 59 ∨ v 35
  c3093 : v 31 ∨ v 52 ∨ ¬ v 61 ∨ v 35
  c3095 : v 31 ∨ v 52 ∨ v 34 ∨ ¬ v 68
  c3096 : v 31 ∨ v 52 ∨ v 34 ∨ v 35
  c3097 : v 31 ∨ ¬ v 54 ∨ v 59 ∨ v 66
  c3099 : v 31 ∨ ¬ v 54 ∨ v 59 ∨ v 35
  c3103 : v 31 ∨ ¬ v 54 ∨ v 34 ∨ v 66
  c3104 : v 31 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3105 : v 31 ∨ ¬ v 54 ∨ v 34 ∨ v 35
  c3106 : v 31 ∨ v 33 ∨ v 59 ∨ v 66
  c3107 : v 31 ∨ v 33 ∨ v 59 ∨ ¬ v 68
  c3108 : v 31 ∨ v 33 ∨ v 59 ∨ v 35
  c3109 : v 31 ∨ v 33 ∨ ¬ v 61 ∨ v 66
  c3111 : v 31 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3112 : v 31 ∨ v 33 ∨ v 34 ∨ v 66

structure Input16 (v : Nat → Prop) : Prop where
  c3113 : v 31 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3114 : v 31 ∨ v 33 ∨ v 34 ∨ v 35
  c3115 : v 32 ∨ v 53 ∨ v 60 ∨ v 67
  c3116 : v 32 ∨ v 53 ∨ v 60 ∨ ¬ v 68
  c3118 : v 32 ∨ v 53 ∨ ¬ v 61 ∨ v 67
  c3119 : v 32 ∨ v 53 ∨ ¬ v 61 ∨ ¬ v 68
  c3120 : v 32 ∨ v 53 ∨ ¬ v 61 ∨ v 35
  c3121 : v 32 ∨ v 53 ∨ v 34 ∨ v 67
  c3122 : v 32 ∨ v 53 ∨ v 34 ∨ ¬ v 68
  c3123 : v 32 ∨ v 53 ∨ v 34 ∨ v 35
  c3124 : v 32 ∨ ¬ v 54 ∨ v 60 ∨ v 67
  c3125 : v 32 ∨ ¬ v 54 ∨ v 60 ∨ ¬ v 68
  c3126 : v 32 ∨ ¬ v 54 ∨ v 60 ∨ v 35
  c3127 : v 32 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 67
  c3130 : v 32 ∨ ¬ v 54 ∨ v 34 ∨ v 67
  c3131 : v 32 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3132 : v 32 ∨ ¬ v 54 ∨ v 34 ∨ v 35
  c3133 : v 32 ∨ v 33 ∨ v 60 ∨ v 67
  c3134 : v 32 ∨ v 33 ∨ v 60 ∨ ¬ v 68
  c3135 : v 32 ∨ v 33 ∨ v 60 ∨ v 35
  c3136 : v 32 ∨ v 33 ∨ ¬ v 61 ∨ v 67
  c3137 : v 32 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3138 : v 32 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3139 : v 32 ∨ v 33 ∨ v 34 ∨ v 67
  c3140 : v 32 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3141 : v 32 ∨ v 33 ∨ v 34 ∨ v 35
  c3142 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ v 62 ∨ v 69
  c3143 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ v 62 ∨ ¬ v 68
  c3144 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ v 62 ∨ v 35
  c3145 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ ¬ v 61 ∨ v 69
  c3146 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ ¬ v 61 ∨ ¬ v 68
  c3147 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ ¬ v 61 ∨ v 35
  c3148 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ v 34 ∨ v 69
  c3149 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ v 34 ∨ ¬ v 68
  c3150 : ¬ v 78 ∨ v 29 ∨ v 55 ∨ v 34 ∨ v 35
  c3151 : ¬ v 78 ∨ v 29 ∨ ¬ v 54 ∨ v 62 ∨ v 69
  c3152 : ¬ v 78 ∨ v 29 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 68
  c3153 : ¬ v 78 ∨ v 29 ∨ ¬ v 54 ∨ v 62 ∨ v 35
  c3154 : ¬ v 78 ∨ v 29 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 69
  c3157 : ¬ v 78 ∨ v 29 ∨ ¬ v 54 ∨ v 34 ∨ v 69
  c3160 : ¬ v 78 ∨ v 29 ∨ v 33 ∨ v 62 ∨ v 69
  c3161 : ¬ v 78 ∨ v 29 ∨ v 33 ∨ v 62 ∨ ¬ v 68
  c3162 : ¬ v 78 ∨ v 29 ∨ v 33 ∨ v 62 ∨ v 35
  c3163 : ¬ v 78 ∨ v 29 ∨ v 33 ∨ ¬ v 61 ∨ v 69
  c3166 : ¬ v 78 ∨ v 29 ∨ v 33 ∨ v 34 ∨ v 69
  c3169 : ¬ v 79 ∨ v 30 ∨ v 55 ∨ v 62 ∨ v 69
  c3171 : ¬ v 79 ∨ v 30 ∨ v 55 ∨ v 62 ∨ v 35
  c3175 : ¬ v 79 ∨ v 30 ∨ v 55 ∨ v 34 ∨ v 69
  c3177 : ¬ v 79 ∨ v 30 ∨ v 55 ∨ v 34 ∨ v 35
  c3187 : ¬ v 79 ∨ v 30 ∨ v 33 ∨ v 62 ∨ v 69
  c3193 : ¬ v 79 ∨ v 30 ∨ v 33 ∨ v 34 ∨ v 69
  c3196 : ¬ v 80 ∨ v 31 ∨ v 55 ∨ v 62 ∨ v 69
  c3197 : ¬ v 80 ∨ v 31 ∨ v 55 ∨ v 62 ∨ ¬ v 68
  c3198 : ¬ v 80 ∨ v 31 ∨ v 55 ∨ v 62 ∨ v 35
  c3202 : ¬ v 80 ∨ v 31 ∨ v 55 ∨ v 34 ∨ v 69
  c3203 : ¬ v 80 ∨ v 31 ∨ v 55 ∨ v 34 ∨ ¬ v 68
  c3206 : ¬ v 80 ∨ v 31 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 68
  c3214 : ¬ v 80 ∨ v 31 ∨ v 33 ∨ v 62 ∨ v 69
  c3220 : ¬ v 80 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 69
  c3223 : ¬ v 81 ∨ v 32 ∨ v 55 ∨ v 62 ∨ v 69
  c3225 : ¬ v 81 ∨ v 32 ∨ v 55 ∨ v 62 ∨ v 35
  c3228 : ¬ v 81 ∨ v 32 ∨ v 55 ∨ ¬ v 61 ∨ v 35
  c3229 : ¬ v 81 ∨ v 32 ∨ v 55 ∨ v 34 ∨ v 69
  c3230 : ¬ v 81 ∨ v 32 ∨ v 55 ∨ v 34 ∨ ¬ v 68
  c3231 : ¬ v 81 ∨ v 32 ∨ v 55 ∨ v 34 ∨ v 35
  c3232 : ¬ v 81 ∨ v 32 ∨ ¬ v 54 ∨ v 62 ∨ v 69
  c3233 : ¬ v 81 ∨ v 32 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 68
  c3234 : ¬ v 81 ∨ v 32 ∨ ¬ v 54 ∨ v 62 ∨ v 35
  c3238 : ¬ v 81 ∨ v 32 ∨ ¬ v 54 ∨ v 34 ∨ v 69
  c3241 : ¬ v 81 ∨ v 32 ∨ v 33 ∨ v 62 ∨ v 69
  c3243 : ¬ v 81 ∨ v 32 ∨ v 33 ∨ v 62 ∨ v 35
  c3244 : ¬ v 81 ∨ v 32 ∨ v 33 ∨ ¬ v 61 ∨ v 69
  c3247 : ¬ v 81 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 69
  c3250 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ v 62 ∨ v 69
  c3251 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ v 62 ∨ ¬ v 68
  c3252 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ v 62 ∨ v 35
  c3254 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ ¬ v 61 ∨ ¬ v 68
  c3255 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ ¬ v 61 ∨ v 35
  c3256 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ v 34 ∨ v 69
  c3257 : ¬ v 82 ∨ v 33 ∨ v 55 ∨ v 34 ∨ ¬ v 68

structure Input17 (v : Nat → Prop) : Prop where
  c3259 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ v 62 ∨ v 69
  c3260 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 68
  c3261 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ v 62 ∨ v 35
  c3262 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 69
  c3264 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 35
  c3265 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ v 34 ∨ v 69
  c3266 : ¬ v 82 ∨ v 33 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3268 : ¬ v 82 ∨ v 33 ∨ v 62 ∨ v 69
  c3269 : ¬ v 82 ∨ v 33 ∨ v 62 ∨ ¬ v 68
  c3270 : ¬ v 82 ∨ v 33 ∨ v 62 ∨ v 35
  c3271 : ¬ v 82 ∨ v 33 ∨ ¬ v 61 ∨ v 69
  c3272 : ¬ v 82 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3273 : ¬ v 82 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3274 : ¬ v 82 ∨ v 33 ∨ v 34 ∨ v 69
  c3275 : ¬ v 82 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3276 : ¬ v 82 ∨ v 33 ∨ v 34 ∨ v 35
  c3277 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ v 62 ∨ v 69
  c3278 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ v 62 ∨ ¬ v 68
  c3279 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ v 62 ∨ v 35
  c3280 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ ¬ v 61 ∨ v 69
  c3281 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ ¬ v 61 ∨ ¬ v 68
  c3282 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ ¬ v 61 ∨ v 35
  c3283 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ v 69
  c3284 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ ¬ v 68
  c3285 : ¬ v 83 ∨ v 34 ∨ v 55 ∨ v 35
  c3286 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ v 62 ∨ v 69
  c3287 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 68
  c3288 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ v 62 ∨ v 35
  c3289 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 69
  c3291 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 35
  c3292 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ v 69
  c3293 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 68
  c3294 : ¬ v 83 ∨ v 34 ∨ ¬ v 54 ∨ v 35
  c3295 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 69
  c3296 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ v 62 ∨ ¬ v 68
  c3297 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ v 62 ∨ v 35
  c3298 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ ¬ v 61 ∨ v 69
  c3299 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3300 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3301 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ v 69
  c3302 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ ¬ v 68
  c3303 : ¬ v 83 ∨ v 34 ∨ v 33 ∨ v 35
  c3304 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ v 62 ∨ v 69
  c3305 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ v 62 ∨ ¬ v 68
  c3306 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ v 62
  c3308 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ ¬ v 61 ∨ ¬ v 68
  c3309 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ ¬ v 61
  c3310 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ v 34 ∨ v 69
  c3312 : ¬ v 84 ∨ v 35 ∨ v 55 ∨ v 34
  c3313 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 62 ∨ v 69
  c3314 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 62 ∨ ¬ v 68
  c3315 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 62
  c3317 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 68
  c3318 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 61
  c3319 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 34 ∨ v 69
  c3320 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3321 : ¬ v 84 ∨ v 35 ∨ ¬ v 54 ∨ v 34
  c3322 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ v 62 ∨ v 69
  c3323 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ v 62 ∨ ¬ v 68
  c3324 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ v 62
  c3325 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ ¬ v 61 ∨ v 69
  c3326 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3327 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ ¬ v 61
  c3328 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ v 34 ∨ v 69
  c3329 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3330 : ¬ v 84 ∨ v 35 ∨ v 33 ∨ v 34
  c3331 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ v 63 ∨ v 70
  c3332 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ v 63 ∨ ¬ v 68
  c3333 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ v 63 ∨ v 35
  c3334 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ ¬ v 61 ∨ v 70
  c3335 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ ¬ v 61 ∨ ¬ v 68
  c3336 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ ¬ v 61 ∨ v 35
  c3337 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ v 34 ∨ v 70
  c3338 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ v 34 ∨ ¬ v 68
  c3339 : ¬ v 85 ∨ v 29 ∨ v 56 ∨ v 34 ∨ v 35
  c3340 : ¬ v 85 ∨ v 29 ∨ ¬ v 54 ∨ v 63 ∨ v 70
  c3341 : ¬ v 85 ∨ v 29 ∨ ¬ v 54 ∨ v 63 ∨ ¬ v 68
  c3342 : ¬ v 85 ∨ v 29 ∨ ¬ v 54 ∨ v 63 ∨ v 35
  c3343 : ¬ v 85 ∨ v 29 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 70
  c3346 : ¬ v 85 ∨ v 29 ∨ ¬ v 54 ∨ v 34 ∨ v 70

structure Input18 (v : Nat → Prop) : Prop where
  c3349 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ v 63 ∨ v 70
  c3350 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ v 63 ∨ ¬ v 68
  c3351 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ v 63 ∨ v 35
  c3352 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ ¬ v 61 ∨ v 70
  c3354 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3355 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ v 34 ∨ v 70
  c3356 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3357 : ¬ v 85 ∨ v 29 ∨ v 33 ∨ v 34 ∨ v 35
  c3360 : ¬ v 86 ∨ v 30 ∨ v 56 ∨ v 63 ∨ v 35
  c3363 : ¬ v 86 ∨ v 30 ∨ v 56 ∨ ¬ v 61 ∨ v 35
  c3364 : ¬ v 86 ∨ v 30 ∨ v 56 ∨ v 34 ∨ v 70
  c3376 : ¬ v 86 ∨ v 30 ∨ v 33 ∨ v 63 ∨ v 70
  c3387 : ¬ v 87 ∨ v 31 ∨ v 56 ∨ v 63 ∨ v 35
  c3390 : ¬ v 87 ∨ v 31 ∨ v 56 ∨ ¬ v 61 ∨ v 35
  c3391 : ¬ v 87 ∨ v 31 ∨ v 56 ∨ v 34 ∨ v 70
  c3393 : ¬ v 87 ∨ v 31 ∨ v 56 ∨ v 34 ∨ v 35
  c3403 : ¬ v 87 ∨ v 31 ∨ v 33 ∨ v 63 ∨ v 70
  c3405 : ¬ v 87 ∨ v 31 ∨ v 33 ∨ v 63 ∨ v 35
  c3409 : ¬ v 87 ∨ v 31 ∨ v 33 ∨ v 34 ∨ v 70
  c3412 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ v 63 ∨ v 70
  c3414 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ v 63 ∨ v 35
  c3415 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ ¬ v 61 ∨ v 70
  c3416 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ ¬ v 61 ∨ ¬ v 68
  c3417 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ ¬ v 61 ∨ v 35
  c3418 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ v 34 ∨ v 70
  c3419 : ¬ v 88 ∨ v 32 ∨ v 56 ∨ v 34 ∨ ¬ v 68
  c3421 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ v 63 ∨ v 70
  c3422 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ v 63 ∨ ¬ v 68
  c3423 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ v 63 ∨ v 35
  c3424 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 70
  c3425 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 68
  c3426 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 35
  c3427 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ v 34 ∨ v 70
  c3428 : ¬ v 88 ∨ v 32 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3430 : ¬ v 88 ∨ v 32 ∨ v 33 ∨ v 63 ∨ v 70
  c3431 : ¬ v 88 ∨ v 32 ∨ v 33 ∨ v 63 ∨ ¬ v 68
  c3432 : ¬ v 88 ∨ v 32 ∨ v 33 ∨ v 63 ∨ v 35
  c3433 : ¬ v 88 ∨ v 32 ∨ v 33 ∨ ¬ v 61 ∨ v 70
  c3436 : ¬ v 88 ∨ v 32 ∨ v 33 ∨ v 34 ∨ v 70
  c3439 : ¬ v 89 ∨ v 33 ∨ v 56 ∨ v 63 ∨ v 70
  c3440 : ¬ v 89 ∨ v 33 ∨ v 56 ∨ v 63 ∨ ¬ v 68
  c3442 : ¬ v 89 ∨ v 33 ∨ v 56 ∨ ¬ v 61 ∨ v 70
  c3446 : ¬ v 89 ∨ v 33 ∨ v 56 ∨ v 34 ∨ ¬ v 68
  c3448 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ v 63 ∨ v 70
  c3449 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ v 63 ∨ ¬ v 68
  c3450 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ v 63 ∨ v 35
  c3453 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 35
  c3454 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ v 34 ∨ v 70
  c3455 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3456 : ¬ v 89 ∨ v 33 ∨ ¬ v 54 ∨ v 34 ∨ v 35
  c3457 : ¬ v 89 ∨ v 33 ∨ v 63 ∨ v 70
  c3458 : ¬ v 89 ∨ v 33 ∨ v 63 ∨ ¬ v 68
  c3459 : ¬ v 89 ∨ v 33 ∨ v 63 ∨ v 35
  c3460 : ¬ v 89 ∨ v 33 ∨ ¬ v 61 ∨ v 70
  c3462 : ¬ v 89 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3463 : ¬ v 89 ∨ v 33 ∨ v 34 ∨ v 70
  c3464 : ¬ v 89 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3465 : ¬ v 89 ∨ v 33 ∨ v 34 ∨ v 35
  c3469 : ¬ v 90 ∨ v 34 ∨ v 56 ∨ ¬ v 61 ∨ v 70
  c3470 : ¬ v 90 ∨ v 34 ∨ v 56 ∨ ¬ v 61 ∨ ¬ v 68
  c3471 : ¬ v 90 ∨ v 34 ∨ v 56 ∨ ¬ v 61 ∨ v 35
  c3472 : ¬ v 90 ∨ v 34 ∨ v 56 ∨ v 70
  c3473 : ¬ v 90 ∨ v 34 ∨ v 56 ∨ ¬ v 68
  c3474 : ¬ v 90 ∨ v 34 ∨ v 56 ∨ v 35
  c3475 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ v 63 ∨ v 70
  c3477 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ v 63 ∨ v 35
  c3478 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 70
  c3480 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 35
  c3481 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ v 70
  c3482 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ ¬ v 68
  c3483 : ¬ v 90 ∨ v 34 ∨ ¬ v 54 ∨ v 35
  c3487 : ¬ v 90 ∨ v 34 ∨ v 33 ∨ ¬ v 61 ∨ v 70
  c3488 : ¬ v 90 ∨ v 34 ∨ v 33 ∨ ¬ v 61 ∨ ¬ v 68
  c3489 : ¬ v 90 ∨ v 34 ∨ v 33 ∨ ¬ v 61 ∨ v 35
  c3490 : ¬ v 90 ∨ v 34 ∨ v 33 ∨ v 70
  c3491 : ¬ v 90 ∨ v 34 ∨ v 33 ∨ ¬ v 68
  c3492 : ¬ v 90 ∨ v 34 ∨ v 33 ∨ v 35
  c3493 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ v 63 ∨ v 70
  c3494 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ v 63 ∨ ¬ v 68
  c3495 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ v 63

structure Input19 (v : Nat → Prop) : Prop where
  c3496 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ ¬ v 61 ∨ v 70
  c3497 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ ¬ v 61 ∨ ¬ v 68
  c3498 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ ¬ v 61
  c3499 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ v 34 ∨ v 70
  c3500 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ v 34 ∨ ¬ v 68
  c3501 : ¬ v 91 ∨ v 35 ∨ v 56 ∨ v 34
  c3503 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ v 63 ∨ ¬ v 68
  c3504 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ v 63
  c3505 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 61 ∨ v 70
  c3507 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ ¬ v 61
  c3508 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ v 34 ∨ v 70
  c3509 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ v 34 ∨ ¬ v 68
  c3510 : ¬ v 91 ∨ v 35 ∨ ¬ v 54 ∨ v 34
  c3511 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ v 63 ∨ v 70
  c3512 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ v 63 ∨ ¬ v 68
  c3513 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ v 63
  c3514 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ ¬ v 61 ∨ v 70
  c3516 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ ¬ v 61
  c3517 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ v 34 ∨ v 70
  c3518 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ v 34 ∨ ¬ v 68
  c3519 : ¬ v 91 ∨ v 35 ∨ v 33 ∨ v 34
  c3520 : v 36 ∨ v 50 ∨ v 57 ∨ v 64
  c3521 : v 36 ∨ v 50 ∨ v 57 ∨ ¬ v 69
  c3522 : v 36 ∨ v 50 ∨ v 57 ∨ v 42
  c3523 : v 36 ∨ v 50 ∨ ¬ v 62 ∨ v 64
  c3524 : v 36 ∨ v 50 ∨ ¬ v 62 ∨ ¬ v 69
  c3525 : v 36 ∨ v 50 ∨ ¬ v 62 ∨ v 42
  c3526 : v 36 ∨ v 50 ∨ v 41 ∨ v 64
  c3527 : v 36 ∨ v 50 ∨ v 41 ∨ ¬ v 69
  c3528 : v 36 ∨ v 50 ∨ v 41 ∨ v 42
  c3529 : v 36 ∨ ¬ v 55 ∨ v 57 ∨ v 64
  c3530 : v 36 ∨ ¬ v 55 ∨ v 57 ∨ ¬ v 69
  c3531 : v 36 ∨ ¬ v 55 ∨ v 57 ∨ v 42
  c3532 : v 36 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 64
  c3533 : v 36 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 69
  c3534 : v 36 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 42
  c3535 : v 36 ∨ ¬ v 55 ∨ v 41 ∨ v 64
  c3536 : v 36 ∨ ¬ v 55 ∨ v 41 ∨ ¬ v 69
  c3537 : v 36 ∨ ¬ v 55 ∨ v 41 ∨ v 42
  c3538 : v 36 ∨ v 40 ∨ v 57 ∨ v 64
  c3539 : v 36 ∨ v 40 ∨ v 57 ∨ ¬ v 69
  c3540 : v 36 ∨ v 40 ∨ v 57 ∨ v 42
  c3541 : v 36 ∨ v 40 ∨ ¬ v 62 ∨ v 64
  c3542 : v 36 ∨ v 40 ∨ ¬ v 62 ∨ ¬ v 69
  c3543 : v 36 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3544 : v 36 ∨ v 40 ∨ v 41 ∨ v 64
  c3545 : v 36 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3546 : v 36 ∨ v 40 ∨ v 41 ∨ v 42
  c3550 : v 37 ∨ v 51 ∨ ¬ v 62 ∨ v 65
  c3552 : v 37 ∨ v 51 ∨ ¬ v 62 ∨ v 42
  c3554 : v 37 ∨ v 51 ∨ v 41 ∨ ¬ v 69
  c3555 : v 37 ∨ v 51 ∨ v 41 ∨ v 42
  c3556 : v 37 ∨ ¬ v 55 ∨ v 58 ∨ v 65
  c3557 : v 37 ∨ ¬ v 55 ∨ v 58 ∨ ¬ v 69
  c3558 : v 37 ∨ ¬ v 55 ∨ v 58 ∨ v 42
  c3559 : v 37 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 65
  c3561 : v 37 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 42
  c3562 : v 37 ∨ ¬ v 55 ∨ v 41 ∨ v 65
  c3564 : v 37 ∨ ¬ v 55 ∨ v 41 ∨ v 42
  c3565 : v 37 ∨ v 40 ∨ v 58 ∨ v 65
  c3566 : v 37 ∨ v 40 ∨ v 58 ∨ ¬ v 69
  c3568 : v 37 ∨ v 40 ∨ ¬ v 62 ∨ v 65
  c3570 : v 37 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3571 : v 37 ∨ v 40 ∨ v 41 ∨ v 65
  c3572 : v 37 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3576 : v 38 ∨ v 52 ∨ v 59 ∨ v 42
  c3579 : v 38 ∨ v 52 ∨ ¬ v 62 ∨ v 42
  c3580 : v 38 ∨ v 52 ∨ v 41 ∨ v 66
  c3581 : v 38 ∨ v 52 ∨ v 41 ∨ ¬ v 69
  c3582 : v 38 ∨ v 52 ∨ v 41 ∨ v 42
  c3584 : v 38 ∨ ¬ v 55 ∨ v 59 ∨ ¬ v 69
  c3585 : v 38 ∨ ¬ v 55 ∨ v 59 ∨ v 42
  c3586 : v 38 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 66
  c3587 : v 38 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 69
  c3588 : v 38 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 42
  c3589 : v 38 ∨ ¬ v 55 ∨ v 41 ∨ v 66
  c3590 : v 38 ∨ ¬ v 55 ∨ v 41 ∨ ¬ v 69
  c3591 : v 38 ∨ ¬ v 55 ∨ v 41 ∨ v 42
  c3593 : v 38 ∨ v 40 ∨ v 59 ∨ ¬ v 69
  c3594 : v 38 ∨ v 40 ∨ v 59 ∨ v 42

structure Input20 (v : Nat → Prop) : Prop where
  c3595 : v 38 ∨ v 40 ∨ ¬ v 62 ∨ v 66
  c3596 : v 38 ∨ v 40 ∨ ¬ v 62 ∨ ¬ v 69
  c3597 : v 38 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3598 : v 38 ∨ v 40 ∨ v 41 ∨ v 66
  c3599 : v 38 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3600 : v 38 ∨ v 40 ∨ v 41 ∨ v 42
  c3601 : v 39 ∨ v 53 ∨ v 60 ∨ v 67
  c3602 : v 39 ∨ v 53 ∨ v 60 ∨ ¬ v 69
  c3603 : v 39 ∨ v 53 ∨ v 60 ∨ v 42
  c3604 : v 39 ∨ v 53 ∨ ¬ v 62 ∨ v 67
  c3605 : v 39 ∨ v 53 ∨ ¬ v 62 ∨ ¬ v 69
  c3606 : v 39 ∨ v 53 ∨ ¬ v 62 ∨ v 42
  c3607 : v 39 ∨ v 53 ∨ v 41 ∨ v 67
  c3608 : v 39 ∨ v 53 ∨ v 41 ∨ ¬ v 69
  c3609 : v 39 ∨ v 53 ∨ v 41 ∨ v 42
  c3610 : v 39 ∨ ¬ v 55 ∨ v 60 ∨ v 67
  c3611 : v 39 ∨ ¬ v 55 ∨ v 60 ∨ ¬ v 69
  c3612 : v 39 ∨ ¬ v 55 ∨ v 60 ∨ v 42
  c3613 : v 39 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 67
  c3615 : v 39 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 42
  c3617 : v 39 ∨ ¬ v 55 ∨ v 41 ∨ ¬ v 69
  c3618 : v 39 ∨ ¬ v 55 ∨ v 41 ∨ v 42
  c3619 : v 39 ∨ v 40 ∨ v 60 ∨ v 67
  c3620 : v 39 ∨ v 40 ∨ v 60 ∨ ¬ v 69
  c3621 : v 39 ∨ v 40 ∨ v 60 ∨ v 42
  c3622 : v 39 ∨ v 40 ∨ ¬ v 62 ∨ v 67
  c3624 : v 39 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3625 : v 39 ∨ v 40 ∨ v 41 ∨ v 67
  c3626 : v 39 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3627 : v 39 ∨ v 40 ∨ v 41 ∨ v 42
  c3628 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ v 61 ∨ v 68
  c3629 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ v 61 ∨ ¬ v 69
  c3630 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ v 61 ∨ v 42
  c3631 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ ¬ v 62 ∨ v 68
  c3632 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ ¬ v 62 ∨ ¬ v 69
  c3633 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ ¬ v 62 ∨ v 42
  c3634 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ v 41 ∨ v 68
  c3635 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ v 41 ∨ ¬ v 69
  c3636 : ¬ v 71 ∨ v 36 ∨ v 54 ∨ v 41 ∨ v 42
  c3637 : ¬ v 71 ∨ v 36 ∨ ¬ v 55 ∨ v 61 ∨ v 68
  c3638 : ¬ v 71 ∨ v 36 ∨ ¬ v 55 ∨ v 61 ∨ ¬ v 69
  c3639 : ¬ v 71 ∨ v 36 ∨ ¬ v 55 ∨ v 61 ∨ v 42
  c3640 : ¬ v 71 ∨ v 36 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 68
  c3643 : ¬ v 71 ∨ v 36 ∨ ¬ v 55 ∨ v 41 ∨ v 68
  c3644 : ¬ v 71 ∨ v 36 ∨ ¬ v 55 ∨ v 41 ∨ ¬ v 69
  c3646 : ¬ v 71 ∨ v 36 ∨ v 40 ∨ v 61 ∨ v 68
  c3647 : ¬ v 71 ∨ v 36 ∨ v 40 ∨ v 61 ∨ ¬ v 69
  c3648 : ¬ v 71 ∨ v 36 ∨ v 40 ∨ v 61 ∨ v 42
  c3649 : ¬ v 71 ∨ v 36 ∨ v 40 ∨ ¬ v 62 ∨ v 68
  c3652 : ¬ v 71 ∨ v 36 ∨ v 40 ∨ v 41 ∨ v 68
  c3655 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ v 61 ∨ v 68
  c3656 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ v 61 ∨ ¬ v 69
  c3658 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ ¬ v 62 ∨ v 68
  c3659 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ ¬ v 62 ∨ ¬ v 69
  c3660 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ ¬ v 62 ∨ v 42
  c3661 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ v 41 ∨ v 68
  c3663 : ¬ v 72 ∨ v 37 ∨ v 54 ∨ v 41 ∨ v 42
  c3667 : ¬ v 72 ∨ v 37 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 68
  c3673 : ¬ v 72 ∨ v 37 ∨ v 40 ∨ v 61 ∨ v 68
  c3675 : ¬ v 72 ∨ v 37 ∨ v 40 ∨ v 61 ∨ v 42
  c3676 : ¬ v 72 ∨ v 37 ∨ v 40 ∨ ¬ v 62 ∨ v 68
  c3679 : ¬ v 72 ∨ v 37 ∨ v 40 ∨ v 41 ∨ v 68
  c3684 : ¬ v 73 ∨ v 38 ∨ v 54 ∨ v 61 ∨ v 42
  c3687 : ¬ v 73 ∨ v 38 ∨ v 54 ∨ ¬ v 62 ∨ v 42
  c3688 : ¬ v 73 ∨ v 38 ∨ v 54 ∨ v 41 ∨ v 68
  c3701 : ¬ v 73 ∨ v 38 ∨ v 40 ∨ v 61 ∨ ¬ v 69
  c3709 : ¬ v 74 ∨ v 39 ∨ v 54 ∨ v 61 ∨ v 68
  c3710 : ¬ v 74 ∨ v 39 ∨ v 54 ∨ v 61 ∨ ¬ v 69
  c3711 : ¬ v 74 ∨ v 39 ∨ v 54 ∨ v 61 ∨ v 42
  c3715 : ¬ v 74 ∨ v 39 ∨ v 54 ∨ v 41 ∨ v 68
  c3716 : ¬ v 74 ∨ v 39 ∨ v 54 ∨ v 41 ∨ ¬ v 69
  c3727 : ¬ v 74 ∨ v 39 ∨ v 40 ∨ v 61 ∨ v 68
  c3729 : ¬ v 74 ∨ v 39 ∨ v 40 ∨ v 61 ∨ v 42
  c3730 : ¬ v 74 ∨ v 39 ∨ v 40 ∨ ¬ v 62 ∨ v 68
  c3733 : ¬ v 74 ∨ v 39 ∨ v 40 ∨ v 41 ∨ v 68
  c3736 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ v 61 ∨ v 68
  c3738 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ v 61 ∨ v 42
  c3739 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ ¬ v 62 ∨ v 68
  c3741 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ ¬ v 62 ∨ v 42
  c3742 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ v 41 ∨ v 68

structure Input21 (v : Nat → Prop) : Prop where
  c3743 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ v 41 ∨ ¬ v 69
  c3744 : ¬ v 75 ∨ v 40 ∨ v 54 ∨ v 41 ∨ v 42
  c3745 : ¬ v 75 ∨ v 40 ∨ ¬ v 55 ∨ v 61 ∨ v 68
  c3746 : ¬ v 75 ∨ v 40 ∨ ¬ v 55 ∨ v 61 ∨ ¬ v 69
  c3747 : ¬ v 75 ∨ v 40 ∨ ¬ v 55 ∨ v 61 ∨ v 42
  c3748 : ¬ v 75 ∨ v 40 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 68
  c3751 : ¬ v 75 ∨ v 40 ∨ ¬ v 55 ∨ v 41 ∨ v 68
  c3754 : ¬ v 75 ∨ v 40 ∨ v 61 ∨ v 68
  c3755 : ¬ v 75 ∨ v 40 ∨ v 61 ∨ ¬ v 69
  c3756 : ¬ v 75 ∨ v 40 ∨ v 61 ∨ v 42
  c3757 : ¬ v 75 ∨ v 40 ∨ ¬ v 62 ∨ v 68
  c3758 : ¬ v 75 ∨ v 40 ∨ ¬ v 62 ∨ ¬ v 69
  c3759 : ¬ v 75 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3760 : ¬ v 75 ∨ v 40 ∨ v 41 ∨ v 68
  c3761 : ¬ v 75 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3762 : ¬ v 75 ∨ v 40 ∨ v 41 ∨ v 42
  c3763 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ v 61 ∨ v 68
  c3766 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ ¬ v 62 ∨ v 68
  c3767 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ ¬ v 62 ∨ ¬ v 69
  c3768 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ ¬ v 62 ∨ v 42
  c3769 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ v 68
  c3770 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ ¬ v 69
  c3771 : ¬ v 76 ∨ v 41 ∨ v 54 ∨ v 42
  c3773 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ v 61 ∨ ¬ v 69
  c3774 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ v 61 ∨ v 42
  c3775 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 68
  c3777 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 42
  c3778 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ v 68
  c3779 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ ¬ v 69
  c3780 : ¬ v 76 ∨ v 41 ∨ ¬ v 55 ∨ v 42
  c3781 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ v 61 ∨ v 68
  c3782 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ v 61 ∨ ¬ v 69
  c3784 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ ¬ v 62 ∨ v 68
  c3785 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ ¬ v 62 ∨ ¬ v 69
  c3786 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3787 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ v 68
  c3788 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ ¬ v 69
  c3789 : ¬ v 76 ∨ v 41 ∨ v 40 ∨ v 42
  c3791 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ v 61 ∨ ¬ v 69
  c3792 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ v 61
  c3793 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ ¬ v 62 ∨ v 68
  c3794 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ ¬ v 62 ∨ ¬ v 69
  c3795 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ ¬ v 62
  c3796 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ v 41 ∨ v 68
  c3797 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ v 41 ∨ ¬ v 69
  c3798 : ¬ v 77 ∨ v 42 ∨ v 54 ∨ v 41
  c3799 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ v 61 ∨ v 68
  c3801 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ v 61
  c3802 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 68
  c3804 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ ¬ v 62
  c3805 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ v 41 ∨ v 68
  c3806 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ v 41 ∨ ¬ v 69
  c3807 : ¬ v 77 ∨ v 42 ∨ ¬ v 55 ∨ v 41
  c3808 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ v 61 ∨ v 68
  c3809 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ v 61 ∨ ¬ v 69
  c3810 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ v 61
  c3811 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ ¬ v 62 ∨ v 68
  c3812 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ ¬ v 62 ∨ ¬ v 69
  c3813 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ ¬ v 62
  c3815 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3816 : ¬ v 77 ∨ v 42 ∨ v 40 ∨ v 41
  c3817 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ v 63 ∨ v 70
  c3818 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ v 63 ∨ ¬ v 69
  c3819 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ v 63 ∨ v 42
  c3820 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ ¬ v 62 ∨ v 70
  c3821 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ ¬ v 62 ∨ ¬ v 69
  c3822 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ ¬ v 62 ∨ v 42
  c3823 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ v 41 ∨ v 70
  c3824 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ v 41 ∨ ¬ v 69
  c3825 : ¬ v 85 ∨ v 36 ∨ v 56 ∨ v 41 ∨ v 42
  c3826 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ v 63 ∨ v 70
  c3827 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ v 63 ∨ ¬ v 69
  c3828 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ v 63 ∨ v 42
  c3829 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 70
  c3832 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ v 41 ∨ v 70
  c3833 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ v 41 ∨ ¬ v 69
  c3834 : ¬ v 85 ∨ v 36 ∨ ¬ v 55 ∨ v 41 ∨ v 42
  c3835 : ¬ v 85 ∨ v 36 ∨ v 40 ∨ v 63 ∨ v 70
  c3836 : ¬ v 85 ∨ v 36 ∨ v 40 ∨ v 63 ∨ ¬ v 69
  c3837 : ¬ v 85 ∨ v 36 ∨ v 40 ∨ v 63 ∨ v 42

structure Input22 (v : Nat → Prop) : Prop where
  c3838 : ¬ v 85 ∨ v 36 ∨ v 40 ∨ ¬ v 62 ∨ v 70
  c3841 : ¬ v 85 ∨ v 36 ∨ v 40 ∨ v 41 ∨ v 70
  c3852 : ¬ v 86 ∨ v 37 ∨ v 56 ∨ v 41 ∨ v 42
  c3874 : ¬ v 87 ∨ v 38 ∨ v 56 ∨ ¬ v 62 ∨ v 70
  c3877 : ¬ v 87 ∨ v 38 ∨ v 56 ∨ v 41 ∨ v 70
  c3889 : ¬ v 87 ∨ v 38 ∨ v 40 ∨ v 63 ∨ v 70
  c3898 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ v 63 ∨ v 70
  c3900 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ v 63 ∨ v 42
  c3901 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ ¬ v 62 ∨ v 70
  c3902 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ ¬ v 62 ∨ ¬ v 69
  c3903 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ ¬ v 62 ∨ v 42
  c3904 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ v 41 ∨ v 70
  c3905 : ¬ v 88 ∨ v 39 ∨ v 56 ∨ v 41 ∨ ¬ v 69
  c3907 : ¬ v 88 ∨ v 39 ∨ ¬ v 55 ∨ v 63 ∨ v 70
  c3908 : ¬ v 88 ∨ v 39 ∨ ¬ v 55 ∨ v 63 ∨ ¬ v 69
  c3910 : ¬ v 88 ∨ v 39 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 70
  c3913 : ¬ v 88 ∨ v 39 ∨ ¬ v 55 ∨ v 41 ∨ v 70
  c3916 : ¬ v 88 ∨ v 39 ∨ v 40 ∨ v 63 ∨ v 70
  c3919 : ¬ v 88 ∨ v 39 ∨ v 40 ∨ ¬ v 62 ∨ v 70
  c3922 : ¬ v 88 ∨ v 39 ∨ v 40 ∨ v 41 ∨ v 70
  c3925 : ¬ v 89 ∨ v 40 ∨ v 56 ∨ v 63 ∨ v 70
  c3928 : ¬ v 89 ∨ v 40 ∨ v 56 ∨ ¬ v 62 ∨ v 70
  c3929 : ¬ v 89 ∨ v 40 ∨ v 56 ∨ ¬ v 62 ∨ ¬ v 69
  c3932 : ¬ v 89 ∨ v 40 ∨ v 56 ∨ v 41 ∨ ¬ v 69
  c3934 : ¬ v 89 ∨ v 40 ∨ ¬ v 55 ∨ v 63 ∨ v 70
  c3935 : ¬ v 89 ∨ v 40 ∨ ¬ v 55 ∨ v 63 ∨ ¬ v 69
  c3936 : ¬ v 89 ∨ v 40 ∨ ¬ v 55 ∨ v 63 ∨ v 42
  c3937 : ¬ v 89 ∨ v 40 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 70
  c3940 : ¬ v 89 ∨ v 40 ∨ ¬ v 55 ∨ v 41 ∨ v 70
  c3943 : ¬ v 89 ∨ v 40 ∨ v 63 ∨ v 70
  c3944 : ¬ v 89 ∨ v 40 ∨ v 63 ∨ ¬ v 69
  c3945 : ¬ v 89 ∨ v 40 ∨ v 63 ∨ v 42
  c3946 : ¬ v 89 ∨ v 40 ∨ ¬ v 62 ∨ v 70
  c3947 : ¬ v 89 ∨ v 40 ∨ ¬ v 62 ∨ ¬ v 69
  c3948 : ¬ v 89 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3949 : ¬ v 89 ∨ v 40 ∨ v 41 ∨ v 70
  c3950 : ¬ v 89 ∨ v 40 ∨ v 41 ∨ ¬ v 69
  c3951 : ¬ v 89 ∨ v 40 ∨ v 41 ∨ v 42
  c3952 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ v 63 ∨ v 70
  c3954 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ v 63 ∨ v 42
  c3955 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ ¬ v 62 ∨ v 70
  c3956 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ ¬ v 62 ∨ ¬ v 69
  c3957 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ ¬ v 62 ∨ v 42
  c3958 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ v 70
  c3959 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ ¬ v 69
  c3960 : ¬ v 90 ∨ v 41 ∨ v 56 ∨ v 42
  c3964 : ¬ v 90 ∨ v 41 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 70
  c3966 : ¬ v 90 ∨ v 41 ∨ ¬ v 55 ∨ ¬ v 62 ∨ v 42
  c3967 : ¬ v 90 ∨ v 41 ∨ ¬ v 55 ∨ v 70
  c3969 : ¬ v 90 ∨ v 41 ∨ ¬ v 55 ∨ v 42
  c3970 : ¬ v 90 ∨ v 41 ∨ v 40 ∨ v 63 ∨ v 70
  c3973 : ¬ v 90 ∨ v 41 ∨ v 40 ∨ ¬ v 62 ∨ v 70
  c3975 : ¬ v 90 ∨ v 41 ∨ v 40 ∨ ¬ v 62 ∨ v 42
  c3976 : ¬ v 90 ∨ v 41 ∨ v 40 ∨ v 70
  c3977 : ¬ v 90 ∨ v 41 ∨ v 40 ∨ ¬ v 69
  c3978 : ¬ v 90 ∨ v 41 ∨ v 40 ∨ v 42
  c3979 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ v 63 ∨ v 70
  c3980 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ v 63 ∨ ¬ v 69
  c3981 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ v 63
  c3982 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ ¬ v 62 ∨ v 70
  c3983 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ ¬ v 62 ∨ ¬ v 69
  c3984 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ ¬ v 62
  c3985 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ v 41 ∨ v 70
  c3986 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ v 41 ∨ ¬ v 69
  c3987 : ¬ v 91 ∨ v 42 ∨ v 56 ∨ v 41
  c3988 : ¬ v 91 ∨ v 42 ∨ ¬ v 55 ∨ v 63 ∨ v 70
  c3989 : ¬ v 91 ∨ v 42 ∨ ¬ v 55 ∨ v 63 ∨ ¬ v 69
  c3990 : ¬ v 91 ∨ v 42 ∨ ¬ v 55 ∨ v 63
  c3993 : ¬ v 91 ∨ v 42 ∨ ¬ v 55 ∨ ¬ v 62
  c3996 : ¬ v 91 ∨ v 42 ∨ ¬ v 55 ∨ v 41
  c3997 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ v 63 ∨ v 70
  c3998 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ v 63 ∨ ¬ v 69
  c3999 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ v 63
  c4000 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ ¬ v 62 ∨ v 70
  c4002 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ ¬ v 62
  c4003 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ v 41 ∨ v 70
  c4005 : ¬ v 91 ∨ v 42 ∨ v 40 ∨ v 41
  c4006 : v 43 ∨ v 50 ∨ v 57 ∨ v 64
  c4007 : v 43 ∨ v 50 ∨ v 57 ∨ ¬ v 70
  c4008 : v 43 ∨ v 50 ∨ v 57 ∨ v 49

structure Input23 (v : Nat → Prop) : Prop where
  c4009 : v 43 ∨ v 50 ∨ ¬ v 63 ∨ v 64
  c4010 : v 43 ∨ v 50 ∨ ¬ v 63 ∨ ¬ v 70
  c4011 : v 43 ∨ v 50 ∨ ¬ v 63 ∨ v 49
  c4012 : v 43 ∨ v 50 ∨ v 48 ∨ v 64
  c4013 : v 43 ∨ v 50 ∨ v 48 ∨ ¬ v 70
  c4014 : v 43 ∨ v 50 ∨ v 48 ∨ v 49
  c4015 : v 43 ∨ ¬ v 56 ∨ v 57 ∨ v 64
  c4016 : v 43 ∨ ¬ v 56 ∨ v 57 ∨ ¬ v 70
  c4017 : v 43 ∨ ¬ v 56 ∨ v 57 ∨ v 49
  c4018 : v 43 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 64
  c4019 : v 43 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 70
  c4020 : v 43 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 49
  c4021 : v 43 ∨ ¬ v 56 ∨ v 48 ∨ v 64
  c4022 : v 43 ∨ ¬ v 56 ∨ v 48 ∨ ¬ v 70
  c4023 : v 43 ∨ ¬ v 56 ∨ v 48 ∨ v 49
  c4024 : v 43 ∨ v 47 ∨ v 57 ∨ v 64
  c4025 : v 43 ∨ v 47 ∨ v 57 ∨ ¬ v 70
  c4026 : v 43 ∨ v 47 ∨ v 57 ∨ v 49
  c4027 : v 43 ∨ v 47 ∨ ¬ v 63 ∨ v 64
  c4028 : v 43 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4029 : v 43 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4030 : v 43 ∨ v 47 ∨ v 48 ∨ v 64
  c4031 : v 43 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4032 : v 43 ∨ v 47 ∨ v 48 ∨ v 49
  c4033 : v 44 ∨ v 51 ∨ v 58 ∨ v 65
  c4034 : v 44 ∨ v 51 ∨ v 58 ∨ ¬ v 70
  c4035 : v 44 ∨ v 51 ∨ v 58 ∨ v 49
  c4039 : v 44 ∨ v 51 ∨ v 48 ∨ v 65
  c4040 : v 44 ∨ v 51 ∨ v 48 ∨ ¬ v 70
  c4041 : v 44 ∨ v 51 ∨ v 48 ∨ v 49
  c4042 : v 44 ∨ ¬ v 56 ∨ v 58 ∨ v 65
  c4045 : v 44 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 65
  c4048 : v 44 ∨ ¬ v 56 ∨ v 48 ∨ v 65
  c4049 : v 44 ∨ ¬ v 56 ∨ v 48 ∨ ¬ v 70
  c4050 : v 44 ∨ ¬ v 56 ∨ v 48 ∨ v 49
  c4051 : v 44 ∨ v 47 ∨ v 58 ∨ v 65
  c4052 : v 44 ∨ v 47 ∨ v 58 ∨ ¬ v 70
  c4057 : v 44 ∨ v 47 ∨ v 48 ∨ v 65
  c4058 : v 44 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4059 : v 44 ∨ v 47 ∨ v 48 ∨ v 49
  c4060 : v 45 ∨ v 52 ∨ v 59 ∨ v 66
  c4061 : v 45 ∨ v 52 ∨ v 59 ∨ ¬ v 70
  c4063 : v 45 ∨ v 52 ∨ ¬ v 63 ∨ v 66
  c4066 : v 45 ∨ v 52 ∨ v 48 ∨ v 66
  c4067 : v 45 ∨ v 52 ∨ v 48 ∨ ¬ v 70
  c4068 : v 45 ∨ v 52 ∨ v 48 ∨ v 49
  c4069 : v 45 ∨ ¬ v 56 ∨ v 59 ∨ v 66
  c4072 : v 45 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 66
  c4073 : v 45 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 70
  c4074 : v 45 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 49
  c4075 : v 45 ∨ ¬ v 56 ∨ v 48 ∨ v 66
  c4076 : v 45 ∨ ¬ v 56 ∨ v 48 ∨ ¬ v 70
  c4077 : v 45 ∨ ¬ v 56 ∨ v 48 ∨ v 49
  c4078 : v 45 ∨ v 47 ∨ v 59 ∨ v 66
  c4079 : v 45 ∨ v 47 ∨ v 59 ∨ ¬ v 70
  c4080 : v 45 ∨ v 47 ∨ v 59 ∨ v 49
  c4081 : v 45 ∨ v 47 ∨ ¬ v 63 ∨ v 66
  c4082 : v 45 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4083 : v 45 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4084 : v 45 ∨ v 47 ∨ v 48 ∨ v 66
  c4085 : v 45 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4086 : v 45 ∨ v 47 ∨ v 48 ∨ v 49
  c4087 : v 46 ∨ v 53 ∨ v 60 ∨ v 67
  c4088 : v 46 ∨ v 53 ∨ v 60 ∨ ¬ v 70
  c4089 : v 46 ∨ v 53 ∨ v 60 ∨ v 49
  c4090 : v 46 ∨ v 53 ∨ ¬ v 63 ∨ v 67
  c4091 : v 46 ∨ v 53 ∨ ¬ v 63 ∨ ¬ v 70
  c4092 : v 46 ∨ v 53 ∨ ¬ v 63 ∨ v 49
  c4094 : v 46 ∨ v 53 ∨ v 48 ∨ ¬ v 70
  c4095 : v 46 ∨ v 53 ∨ v 48 ∨ v 49
  c4096 : v 46 ∨ ¬ v 56 ∨ v 60 ∨ v 67
  c4097 : v 46 ∨ ¬ v 56 ∨ v 60 ∨ ¬ v 70
  c4098 : v 46 ∨ ¬ v 56 ∨ v 60 ∨ v 49
  c4099 : v 46 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 67
  c4100 : v 46 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 70
  c4101 : v 46 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 49
  c4102 : v 46 ∨ ¬ v 56 ∨ v 48 ∨ v 67
  c4103 : v 46 ∨ ¬ v 56 ∨ v 48 ∨ ¬ v 70
  c4104 : v 46 ∨ ¬ v 56 ∨ v 48 ∨ v 49
  c4105 : v 46 ∨ v 47 ∨ v 60 ∨ v 67

structure Input24 (v : Nat → Prop) : Prop where
  c4106 : v 46 ∨ v 47 ∨ v 60 ∨ ¬ v 70
  c4107 : v 46 ∨ v 47 ∨ v 60 ∨ v 49
  c4108 : v 46 ∨ v 47 ∨ ¬ v 63 ∨ v 67
  c4109 : v 46 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4110 : v 46 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4111 : v 46 ∨ v 47 ∨ v 48 ∨ v 67
  c4112 : v 46 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4113 : v 46 ∨ v 47 ∨ v 48 ∨ v 49
  c4114 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ v 61 ∨ v 68
  c4115 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ v 61 ∨ ¬ v 70
  c4116 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ v 61 ∨ v 49
  c4117 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ ¬ v 63 ∨ v 68
  c4118 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ ¬ v 63 ∨ ¬ v 70
  c4119 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ ¬ v 63 ∨ v 49
  c4120 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ v 48 ∨ v 68
  c4121 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ v 48 ∨ ¬ v 70
  c4122 : ¬ v 71 ∨ v 43 ∨ v 54 ∨ v 48 ∨ v 49
  c4123 : ¬ v 71 ∨ v 43 ∨ ¬ v 56 ∨ v 61 ∨ v 68
  c4124 : ¬ v 71 ∨ v 43 ∨ ¬ v 56 ∨ v 61 ∨ ¬ v 70
  c4125 : ¬ v 71 ∨ v 43 ∨ ¬ v 56 ∨ v 61 ∨ v 49
  c4126 : ¬ v 71 ∨ v 43 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 68
  c4129 : ¬ v 71 ∨ v 43 ∨ ¬ v 56 ∨ v 48 ∨ v 68
  c4132 : ¬ v 71 ∨ v 43 ∨ v 47 ∨ v 61 ∨ v 68
  c4133 : ¬ v 71 ∨ v 43 ∨ v 47 ∨ v 61 ∨ ¬ v 70
  c4134 : ¬ v 71 ∨ v 43 ∨ v 47 ∨ v 61 ∨ v 49
  c4135 : ¬ v 71 ∨ v 43 ∨ v 47 ∨ ¬ v 63 ∨ v 68
  c4138 : ¬ v 71 ∨ v 43 ∨ v 47 ∨ v 48 ∨ v 68
  c4141 : ¬ v 72 ∨ v 44 ∨ v 54 ∨ v 61 ∨ v 68
  c4145 : ¬ v 72 ∨ v 44 ∨ v 54 ∨ ¬ v 63 ∨ ¬ v 70
  c4146 : ¬ v 72 ∨ v 44 ∨ v 54 ∨ ¬ v 63 ∨ v 49
  c4147 : ¬ v 72 ∨ v 44 ∨ v 54 ∨ v 48 ∨ v 68
  c4153 : ¬ v 72 ∨ v 44 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 68
  c4159 : ¬ v 72 ∨ v 44 ∨ v 47 ∨ v 61 ∨ v 68
  c4165 : ¬ v 72 ∨ v 44 ∨ v 47 ∨ v 48 ∨ v 68
  c4168 : ¬ v 73 ∨ v 45 ∨ v 54 ∨ v 61 ∨ v 68
  c4171 : ¬ v 73 ∨ v 45 ∨ v 54 ∨ ¬ v 63 ∨ v 68
  c4174 : ¬ v 73 ∨ v 45 ∨ v 54 ∨ v 48 ∨ v 68
  c4177 : ¬ v 73 ∨ v 45 ∨ ¬ v 56 ∨ v 61 ∨ v 68
  c4180 : ¬ v 73 ∨ v 45 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 68
  c4183 : ¬ v 73 ∨ v 45 ∨ ¬ v 56 ∨ v 48 ∨ v 68
  c4186 : ¬ v 73 ∨ v 45 ∨ v 47 ∨ v 61 ∨ v 68
  c4187 : ¬ v 73 ∨ v 45 ∨ v 47 ∨ v 61 ∨ ¬ v 70
  c4189 : ¬ v 73 ∨ v 45 ∨ v 47 ∨ ¬ v 63 ∨ v 68
  c4192 : ¬ v 73 ∨ v 45 ∨ v 47 ∨ v 48 ∨ v 68
  c4195 : ¬ v 74 ∨ v 46 ∨ v 54 ∨ v 61 ∨ v 68
  c4197 : ¬ v 74 ∨ v 46 ∨ v 54 ∨ v 61 ∨ v 49
  c4198 : ¬ v 74 ∨ v 46 ∨ v 54 ∨ ¬ v 63 ∨ v 68
  c4199 : ¬ v 74 ∨ v 46 ∨ v 54 ∨ ¬ v 63 ∨ ¬ v 70
  c4201 : ¬ v 74 ∨ v 46 ∨ v 54 ∨ v 48 ∨ v 68
  c4202 : ¬ v 74 ∨ v 46 ∨ v 54 ∨ v 48 ∨ ¬ v 70
  c4204 : ¬ v 74 ∨ v 46 ∨ ¬ v 56 ∨ v 61 ∨ v 68
  c4207 : ¬ v 74 ∨ v 46 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 68
  c4210 : ¬ v 74 ∨ v 46 ∨ ¬ v 56 ∨ v 48 ∨ v 68
  c4213 : ¬ v 74 ∨ v 46 ∨ v 47 ∨ v 61 ∨ v 68
  c4214 : ¬ v 74 ∨ v 46 ∨ v 47 ∨ v 61 ∨ ¬ v 70
  c4215 : ¬ v 74 ∨ v 46 ∨ v 47 ∨ v 61 ∨ v 49
  c4216 : ¬ v 74 ∨ v 46 ∨ v 47 ∨ ¬ v 63 ∨ v 68
  c4219 : ¬ v 74 ∨ v 46 ∨ v 47 ∨ v 48 ∨ v 68
  c4222 : ¬ v 75 ∨ v 47 ∨ v 54 ∨ v 61 ∨ v 68
  c4223 : ¬ v 75 ∨ v 47 ∨ v 54 ∨ v 61 ∨ ¬ v 70
  c4225 : ¬ v 75 ∨ v 47 ∨ v 54 ∨ ¬ v 63 ∨ v 68
  c4228 : ¬ v 75 ∨ v 47 ∨ v 54 ∨ v 48 ∨ v 68
  c4231 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ v 61 ∨ v 68
  c4232 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ v 61 ∨ ¬ v 70
  c4233 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ v 61 ∨ v 49
  c4234 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 68
  c4236 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 49
  c4237 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ v 48 ∨ v 68
  c4239 : ¬ v 75 ∨ v 47 ∨ ¬ v 56 ∨ v 48 ∨ v 49
  c4240 : ¬ v 75 ∨ v 47 ∨ v 61 ∨ v 68
  c4241 : ¬ v 75 ∨ v 47 ∨ v 61 ∨ ¬ v 70
  c4242 : ¬ v 75 ∨ v 47 ∨ v 61 ∨ v 49
  c4243 : ¬ v 75 ∨ v 47 ∨ ¬ v 63 ∨ v 68
  c4244 : ¬ v 75 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4245 : ¬ v 75 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4246 : ¬ v 75 ∨ v 47 ∨ v 48 ∨ v 68
  c4247 : ¬ v 75 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4248 : ¬ v 75 ∨ v 47 ∨ v 48 ∨ v 49
  c4251 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ v 61 ∨ v 49
  c4252 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ ¬ v 63 ∨ v 68

structure Input25 (v : Nat → Prop) : Prop where
  c4253 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ ¬ v 63 ∨ ¬ v 70
  c4254 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ ¬ v 63 ∨ v 49
  c4255 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ v 68
  c4256 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ ¬ v 70
  c4257 : ¬ v 76 ∨ v 48 ∨ v 54 ∨ v 49
  c4258 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ v 61 ∨ v 68
  c4259 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ v 61 ∨ ¬ v 70
  c4260 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ v 61 ∨ v 49
  c4261 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 68
  c4263 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 49
  c4264 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ v 68
  c4265 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ ¬ v 70
  c4266 : ¬ v 76 ∨ v 48 ∨ ¬ v 56 ∨ v 49
  c4267 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ v 61 ∨ v 68
  c4268 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ v 61 ∨ ¬ v 70
  c4270 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ ¬ v 63 ∨ v 68
  c4271 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4272 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4273 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ v 68
  c4274 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ ¬ v 70
  c4275 : ¬ v 76 ∨ v 48 ∨ v 47 ∨ v 49
  c4276 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ v 61 ∨ v 68
  c4277 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ v 61 ∨ ¬ v 70
  c4278 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ v 61
  c4279 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ ¬ v 63 ∨ v 68
  c4280 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ ¬ v 63 ∨ ¬ v 70
  c4281 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ ¬ v 63
  c4283 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ v 48 ∨ ¬ v 70
  c4284 : ¬ v 77 ∨ v 49 ∨ v 54 ∨ v 48
  c4285 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ v 61 ∨ v 68
  c4286 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ v 61 ∨ ¬ v 70
  c4287 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ v 61
  c4289 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 70
  c4290 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ ¬ v 63
  c4292 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ v 48 ∨ ¬ v 70
  c4293 : ¬ v 77 ∨ v 49 ∨ ¬ v 56 ∨ v 48
  c4295 : ¬ v 77 ∨ v 49 ∨ v 47 ∨ v 61 ∨ ¬ v 70
  c4296 : ¬ v 77 ∨ v 49 ∨ v 47 ∨ v 61
  c4298 : ¬ v 77 ∨ v 49 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4299 : ¬ v 77 ∨ v 49 ∨ v 47 ∨ ¬ v 63
  c4301 : ¬ v 77 ∨ v 49 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4302 : ¬ v 77 ∨ v 49 ∨ v 47 ∨ v 48
  c4303 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ v 62 ∨ v 69
  c4304 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ v 62 ∨ ¬ v 70
  c4305 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ v 62 ∨ v 49
  c4306 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ ¬ v 63 ∨ v 69
  c4307 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ ¬ v 63 ∨ ¬ v 70
  c4308 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ ¬ v 63 ∨ v 49
  c4309 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ v 48 ∨ v 69
  c4310 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ v 48 ∨ ¬ v 70
  c4311 : ¬ v 78 ∨ v 43 ∨ v 55 ∨ v 48 ∨ v 49
  c4312 : ¬ v 78 ∨ v 43 ∨ ¬ v 56 ∨ v 62 ∨ v 69
  c4313 : ¬ v 78 ∨ v 43 ∨ ¬ v 56 ∨ v 62 ∨ ¬ v 70
  c4314 : ¬ v 78 ∨ v 43 ∨ ¬ v 56 ∨ v 62 ∨ v 49
  c4315 : ¬ v 78 ∨ v 43 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 69
  c4318 : ¬ v 78 ∨ v 43 ∨ ¬ v 56 ∨ v 48 ∨ v 69
  c4321 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ v 62 ∨ v 69
  c4322 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ v 62 ∨ ¬ v 70
  c4323 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ v 62 ∨ v 49
  c4324 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ ¬ v 63 ∨ v 69
  c4326 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4327 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ v 48 ∨ v 69
  c4328 : ¬ v 78 ∨ v 43 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4330 : ¬ v 79 ∨ v 44 ∨ v 55 ∨ v 62 ∨ v 69
  c4336 : ¬ v 79 ∨ v 44 ∨ v 55 ∨ v 48 ∨ v 69
  c4338 : ¬ v 79 ∨ v 44 ∨ v 55 ∨ v 48 ∨ v 49
  c4357 : ¬ v 80 ∨ v 45 ∨ v 55 ∨ v 62 ∨ v 69
  c4359 : ¬ v 80 ∨ v 45 ∨ v 55 ∨ v 62 ∨ v 49
  c4364 : ¬ v 80 ∨ v 45 ∨ v 55 ∨ v 48 ∨ ¬ v 70
  c4365 : ¬ v 80 ∨ v 45 ∨ v 55 ∨ v 48 ∨ v 49
  c4368 : ¬ v 80 ∨ v 45 ∨ ¬ v 56 ∨ v 62 ∨ v 49
  c4369 : ¬ v 80 ∨ v 45 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 69
  c4372 : ¬ v 80 ∨ v 45 ∨ ¬ v 56 ∨ v 48 ∨ v 69
  c4375 : ¬ v 80 ∨ v 45 ∨ v 47 ∨ v 62 ∨ v 69
  c4377 : ¬ v 80 ∨ v 45 ∨ v 47 ∨ v 62 ∨ v 49
  c4378 : ¬ v 80 ∨ v 45 ∨ v 47 ∨ ¬ v 63 ∨ v 69
  c4381 : ¬ v 80 ∨ v 45 ∨ v 47 ∨ v 48 ∨ v 69
  c4384 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ v 62 ∨ v 69
  c4385 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ v 62 ∨ ¬ v 70
  c4386 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ v 62 ∨ v 49

structure Input26 (v : Nat → Prop) : Prop where
  c4387 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ ¬ v 63 ∨ v 69
  c4388 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ ¬ v 63 ∨ ¬ v 70
  c4389 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ ¬ v 63 ∨ v 49
  c4390 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ v 48 ∨ v 69
  c4391 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ v 48 ∨ ¬ v 70
  c4392 : ¬ v 81 ∨ v 46 ∨ v 55 ∨ v 48 ∨ v 49
  c4393 : ¬ v 81 ∨ v 46 ∨ ¬ v 56 ∨ v 62 ∨ v 69
  c4394 : ¬ v 81 ∨ v 46 ∨ ¬ v 56 ∨ v 62 ∨ ¬ v 70
  c4395 : ¬ v 81 ∨ v 46 ∨ ¬ v 56 ∨ v 62 ∨ v 49
  c4396 : ¬ v 81 ∨ v 46 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 69
  c4399 : ¬ v 81 ∨ v 46 ∨ ¬ v 56 ∨ v 48 ∨ v 69
  c4402 : ¬ v 81 ∨ v 46 ∨ v 47 ∨ v 62 ∨ v 69
  c4403 : ¬ v 81 ∨ v 46 ∨ v 47 ∨ v 62 ∨ ¬ v 70
  c4404 : ¬ v 81 ∨ v 46 ∨ v 47 ∨ v 62 ∨ v 49
  c4408 : ¬ v 81 ∨ v 46 ∨ v 47 ∨ v 48 ∨ v 69
  c4411 : ¬ v 82 ∨ v 47 ∨ v 55 ∨ v 62 ∨ v 69
  c4414 : ¬ v 82 ∨ v 47 ∨ v 55 ∨ ¬ v 63 ∨ v 69
  c4416 : ¬ v 82 ∨ v 47 ∨ v 55 ∨ ¬ v 63 ∨ v 49
  c4417 : ¬ v 82 ∨ v 47 ∨ v 55 ∨ v 48 ∨ v 69
  c4418 : ¬ v 82 ∨ v 47 ∨ v 55 ∨ v 48 ∨ ¬ v 70
  c4419 : ¬ v 82 ∨ v 47 ∨ v 55 ∨ v 48 ∨ v 49
  c4420 : ¬ v 82 ∨ v 47 ∨ ¬ v 56 ∨ v 62 ∨ v 69
  c4421 : ¬ v 82 ∨ v 47 ∨ ¬ v 56 ∨ v 62 ∨ ¬ v 70
  c4422 : ¬ v 82 ∨ v 47 ∨ ¬ v 56 ∨ v 62 ∨ v 49
  c4423 : ¬ v 82 ∨ v 47 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 69
  c4425 : ¬ v 82 ∨ v 47 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 49
  c4426 : ¬ v 82 ∨ v 47 ∨ ¬ v 56 ∨ v 48 ∨ v 69
  c4429 : ¬ v 82 ∨ v 47 ∨ v 62 ∨ v 69
  c4430 : ¬ v 82 ∨ v 47 ∨ v 62 ∨ ¬ v 70
  c4431 : ¬ v 82 ∨ v 47 ∨ v 62 ∨ v 49
  c4432 : ¬ v 82 ∨ v 47 ∨ ¬ v 63 ∨ v 69
  c4433 : ¬ v 82 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4434 : ¬ v 82 ∨ v 47 ∨ ¬ v 63 ∨ v 49
  c4435 : ¬ v 82 ∨ v 47 ∨ v 48 ∨ v 69
  c4436 : ¬ v 82 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4437 : ¬ v 82 ∨ v 47 ∨ v 48 ∨ v 49
  c4438 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ v 62 ∨ v 69
  c4439 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ v 62 ∨ ¬ v 70
  c4440 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ v 62 ∨ v 49
  c4441 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ ¬ v 63 ∨ v 69
  c4442 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ ¬ v 63 ∨ ¬ v 70
  c4443 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ ¬ v 63 ∨ v 49
  c4444 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ v 69
  c4445 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ ¬ v 70
  c4446 : ¬ v 83 ∨ v 48 ∨ v 55 ∨ v 49
  c4447 : ¬ v 83 ∨ v 48 ∨ ¬ v 56 ∨ v 62 ∨ v 69
  c4450 : ¬ v 83 ∨ v 48 ∨ ¬ v 56 ∨ ¬ v 63 ∨ v 69
  c4453 : ¬ v 83 ∨ v 48 ∨ ¬ v 56 ∨ v 69
  c4454 : ¬ v 83 ∨ v 48 ∨ ¬ v 56 ∨ ¬ v 70
  c4455 : ¬ v 83 ∨ v 48 ∨ ¬ v 56 ∨ v 49
  c4458 : ¬ v 83 ∨ v 48 ∨ v 47 ∨ v 62 ∨ v 49
  c4459 : ¬ v 83 ∨ v 48 ∨ v 47 ∨ ¬ v 63 ∨ v 69
  c4462 : ¬ v 83 ∨ v 48 ∨ v 47 ∨ v 69
  c4463 : ¬ v 83 ∨ v 48 ∨ v 47 ∨ ¬ v 70
  c4464 : ¬ v 83 ∨ v 48 ∨ v 47 ∨ v 49
  c4465 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ v 62 ∨ v 69
  c4466 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ v 62 ∨ ¬ v 70
  c4467 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ v 62
  c4469 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ ¬ v 63 ∨ ¬ v 70
  c4470 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ ¬ v 63
  c4471 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ v 48 ∨ v 69
  c4472 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ v 48 ∨ ¬ v 70
  c4473 : ¬ v 84 ∨ v 49 ∨ v 55 ∨ v 48
  c4475 : ¬ v 84 ∨ v 49 ∨ ¬ v 56 ∨ v 62 ∨ ¬ v 70
  c4476 : ¬ v 84 ∨ v 49 ∨ ¬ v 56 ∨ v 62
  c4478 : ¬ v 84 ∨ v 49 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 70
  c4479 : ¬ v 84 ∨ v 49 ∨ ¬ v 56 ∨ ¬ v 63
  c4481 : ¬ v 84 ∨ v 49 ∨ ¬ v 56 ∨ v 48 ∨ ¬ v 70
  c4482 : ¬ v 84 ∨ v 49 ∨ ¬ v 56 ∨ v 48
  c4483 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ v 62 ∨ v 69
  c4484 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ v 62 ∨ ¬ v 70
  c4485 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ v 62
  c4487 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ ¬ v 63 ∨ ¬ v 70
  c4488 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ ¬ v 63
  c4489 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ v 48 ∨ v 69
  c4490 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ v 48 ∨ ¬ v 70
  c4491 : ¬ v 84 ∨ v 49 ∨ v 47 ∨ v 48
  c4492 : v 8 ∨ v 72 ∨ v 79 ∨ v 86
  c4493 : v 8 ∨ v 72 ∨ v 79 ∨ ¬ v 85
  c4494 : v 8 ∨ v 72 ∨ v 79 ∨ v 43

structure Input27 (v : Nat → Prop) : Prop where
  c4499 : v 8 ∨ v 72 ∨ v 36 ∨ ¬ v 85
  c4501 : v 8 ∨ ¬ v 71 ∨ v 79 ∨ v 86
  c4503 : v 8 ∨ ¬ v 71 ∨ v 79 ∨ v 43
  c4504 : v 8 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 86
  c4508 : v 8 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4510 : v 8 ∨ v 29 ∨ v 79 ∨ v 86
  c4511 : v 8 ∨ v 29 ∨ v 79 ∨ ¬ v 85
  c4512 : v 8 ∨ v 29 ∨ v 79 ∨ v 43
  c4513 : v 8 ∨ v 29 ∨ ¬ v 78 ∨ v 86
  c4514 : v 8 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4516 : v 8 ∨ v 29 ∨ v 36 ∨ v 86
  c4517 : v 8 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4518 : v 8 ∨ v 29 ∨ v 36 ∨ v 43
  c4520 : v 15 ∨ v 73 ∨ v 80 ∨ ¬ v 85
  c4521 : v 15 ∨ v 73 ∨ v 80 ∨ v 43
  c4523 : v 15 ∨ v 73 ∨ ¬ v 78 ∨ ¬ v 85
  c4524 : v 15 ∨ v 73 ∨ ¬ v 78 ∨ v 43
  c4526 : v 15 ∨ v 73 ∨ v 36 ∨ ¬ v 85
  c4528 : v 15 ∨ ¬ v 71 ∨ v 80 ∨ v 87
  c4530 : v 15 ∨ ¬ v 71 ∨ v 80 ∨ v 43
  c4531 : v 15 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 87
  c4532 : v 15 ∨ ¬ v 71 ∨ ¬ v 78 ∨ ¬ v 85
  c4535 : v 15 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4537 : v 15 ∨ v 29 ∨ v 80 ∨ v 87
  c4539 : v 15 ∨ v 29 ∨ v 80 ∨ v 43
  c4540 : v 15 ∨ v 29 ∨ ¬ v 78 ∨ v 87
  c4543 : v 15 ∨ v 29 ∨ v 36 ∨ v 87
  c4544 : v 15 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4545 : v 15 ∨ v 29 ∨ v 36 ∨ v 43
  c4546 : v 22 ∨ v 74 ∨ v 81 ∨ v 88
  c4547 : v 22 ∨ v 74 ∨ v 81 ∨ ¬ v 85
  c4548 : v 22 ∨ v 74 ∨ v 81 ∨ v 43
  c4549 : v 22 ∨ v 74 ∨ ¬ v 78 ∨ v 88
  c4551 : v 22 ∨ v 74 ∨ ¬ v 78 ∨ v 43
  c4552 : v 22 ∨ v 74 ∨ v 36 ∨ v 88
  c4553 : v 22 ∨ v 74 ∨ v 36 ∨ ¬ v 85
  c4554 : v 22 ∨ v 74 ∨ v 36 ∨ v 43
  c4555 : v 22 ∨ ¬ v 71 ∨ v 81 ∨ v 88
  c4556 : v 22 ∨ ¬ v 71 ∨ v 81 ∨ ¬ v 85
  c4557 : v 22 ∨ ¬ v 71 ∨ v 81 ∨ v 43
  c4560 : v 22 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 43
  c4561 : v 22 ∨ ¬ v 71 ∨ v 36 ∨ v 88
  c4563 : v 22 ∨ ¬ v 71 ∨ v 36 ∨ v 43
  c4564 : v 22 ∨ v 29 ∨ v 81 ∨ v 88
  c4565 : v 22 ∨ v 29 ∨ v 81 ∨ ¬ v 85
  c4566 : v 22 ∨ v 29 ∨ v 81 ∨ v 43
  c4567 : v 22 ∨ v 29 ∨ ¬ v 78 ∨ v 88
  c4568 : v 22 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4569 : v 22 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4570 : v 22 ∨ v 29 ∨ v 36 ∨ v 88
  c4571 : v 22 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4572 : v 22 ∨ v 29 ∨ v 36 ∨ v 43
  c4573 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ v 82 ∨ v 89
  c4574 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ v 82 ∨ ¬ v 85
  c4575 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ v 82 ∨ v 43
  c4576 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ ¬ v 78 ∨ v 89
  c4577 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 85
  c4578 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ ¬ v 78 ∨ v 43
  c4579 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ v 36 ∨ v 89
  c4580 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ v 36 ∨ ¬ v 85
  c4581 : ¬ v 50 ∨ v 1 ∨ v 75 ∨ v 36 ∨ v 43
  c4582 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ v 82 ∨ v 89
  c4583 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ v 82 ∨ ¬ v 85
  c4584 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ v 82 ∨ v 43
  c4585 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 89
  c4587 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 43
  c4588 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ v 89
  c4589 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4590 : ¬ v 50 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ v 43
  c4591 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ v 82 ∨ v 89
  c4592 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ v 82 ∨ ¬ v 85
  c4593 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ v 82 ∨ v 43
  c4594 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ v 89
  c4595 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4596 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4597 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ v 36 ∨ v 89
  c4598 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4599 : ¬ v 50 ∨ v 1 ∨ v 29 ∨ v 36 ∨ v 43
  c4600 : ¬ v 51 ∨ v 8 ∨ v 75 ∨ v 82 ∨ v 89
  c4601 : ¬ v 51 ∨ v 8 ∨ v 75 ∨ v 82 ∨ ¬ v 85

structure Input28 (v : Nat → Prop) : Prop where
  c4602 : ¬ v 51 ∨ v 8 ∨ v 75 ∨ v 82 ∨ v 43
  c4606 : ¬ v 51 ∨ v 8 ∨ v 75 ∨ v 36 ∨ v 89
  c4607 : ¬ v 51 ∨ v 8 ∨ v 75 ∨ v 36 ∨ ¬ v 85
  c4611 : ¬ v 51 ∨ v 8 ∨ ¬ v 71 ∨ v 82 ∨ v 43
  c4627 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ v 82 ∨ v 89
  c4628 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ v 82 ∨ ¬ v 85
  c4629 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ v 82 ∨ v 43
  c4630 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ ¬ v 78 ∨ v 89
  c4631 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 85
  c4633 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ v 36 ∨ v 89
  c4634 : ¬ v 52 ∨ v 15 ∨ v 75 ∨ v 36 ∨ ¬ v 85
  c4637 : ¬ v 52 ∨ v 15 ∨ ¬ v 71 ∨ v 82 ∨ ¬ v 85
  c4638 : ¬ v 52 ∨ v 15 ∨ ¬ v 71 ∨ v 82 ∨ v 43
  c4642 : ¬ v 52 ∨ v 15 ∨ ¬ v 71 ∨ v 36 ∨ v 89
  c4645 : ¬ v 52 ∨ v 15 ∨ v 29 ∨ v 82 ∨ v 89
  c4646 : ¬ v 52 ∨ v 15 ∨ v 29 ∨ v 82 ∨ ¬ v 85
  c4654 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ v 82 ∨ v 89
  c4656 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ v 82 ∨ v 43
  c4657 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ ¬ v 78 ∨ v 89
  c4659 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ ¬ v 78 ∨ v 43
  c4660 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ v 36 ∨ v 89
  c4661 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ v 36 ∨ ¬ v 85
  c4662 : ¬ v 53 ∨ v 22 ∨ v 75 ∨ v 36 ∨ v 43
  c4663 : ¬ v 53 ∨ v 22 ∨ ¬ v 71 ∨ v 82 ∨ v 89
  c4665 : ¬ v 53 ∨ v 22 ∨ ¬ v 71 ∨ v 82 ∨ v 43
  c4669 : ¬ v 53 ∨ v 22 ∨ ¬ v 71 ∨ v 36 ∨ v 89
  c4670 : ¬ v 53 ∨ v 22 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4672 : ¬ v 53 ∨ v 22 ∨ v 29 ∨ v 82 ∨ v 89
  c4673 : ¬ v 53 ∨ v 22 ∨ v 29 ∨ v 82 ∨ ¬ v 85
  c4674 : ¬ v 53 ∨ v 22 ∨ v 29 ∨ v 82 ∨ v 43
  c4678 : ¬ v 53 ∨ v 22 ∨ v 29 ∨ v 36 ∨ v 89
  c4682 : ¬ v 54 ∨ v 29 ∨ v 75 ∨ v 82 ∨ ¬ v 85
  c4683 : ¬ v 54 ∨ v 29 ∨ v 75 ∨ v 82 ∨ v 43
  c4684 : ¬ v 54 ∨ v 29 ∨ v 75 ∨ ¬ v 78 ∨ v 89
  c4686 : ¬ v 54 ∨ v 29 ∨ v 75 ∨ ¬ v 78 ∨ v 43
  c4690 : ¬ v 54 ∨ v 29 ∨ ¬ v 71 ∨ v 82 ∨ v 89
  c4691 : ¬ v 54 ∨ v 29 ∨ ¬ v 71 ∨ v 82 ∨ ¬ v 85
  c4692 : ¬ v 54 ∨ v 29 ∨ ¬ v 71 ∨ v 82 ∨ v 43
  c4693 : ¬ v 54 ∨ v 29 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 89
  c4696 : ¬ v 54 ∨ v 29 ∨ ¬ v 71 ∨ v 36 ∨ v 89
  c4699 : ¬ v 54 ∨ v 29 ∨ v 82 ∨ v 89
  c4700 : ¬ v 54 ∨ v 29 ∨ v 82 ∨ ¬ v 85
  c4701 : ¬ v 54 ∨ v 29 ∨ v 82 ∨ v 43
  c4702 : ¬ v 54 ∨ v 29 ∨ ¬ v 78 ∨ v 89
  c4703 : ¬ v 54 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4704 : ¬ v 54 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4705 : ¬ v 54 ∨ v 29 ∨ v 36 ∨ v 89
  c4706 : ¬ v 54 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4707 : ¬ v 54 ∨ v 29 ∨ v 36 ∨ v 43
  c4709 : ¬ v 55 ∨ v 36 ∨ v 75 ∨ v 82 ∨ ¬ v 85
  c4712 : ¬ v 55 ∨ v 36 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 85
  c4713 : ¬ v 55 ∨ v 36 ∨ v 75 ∨ ¬ v 78 ∨ v 43
  c4714 : ¬ v 55 ∨ v 36 ∨ v 75 ∨ v 89
  c4715 : ¬ v 55 ∨ v 36 ∨ v 75 ∨ ¬ v 85
  c4716 : ¬ v 55 ∨ v 36 ∨ v 75 ∨ v 43
  c4720 : ¬ v 55 ∨ v 36 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 89
  c4723 : ¬ v 55 ∨ v 36 ∨ ¬ v 71 ∨ v 89
  c4724 : ¬ v 55 ∨ v 36 ∨ ¬ v 71 ∨ ¬ v 85
  c4725 : ¬ v 55 ∨ v 36 ∨ ¬ v 71 ∨ v 43
  c4726 : ¬ v 55 ∨ v 36 ∨ v 29 ∨ v 82 ∨ v 89
  c4729 : ¬ v 55 ∨ v 36 ∨ v 29 ∨ ¬ v 78 ∨ v 89
  c4732 : ¬ v 55 ∨ v 36 ∨ v 29 ∨ v 89
  c4733 : ¬ v 55 ∨ v 36 ∨ v 29 ∨ ¬ v 85
  c4734 : ¬ v 55 ∨ v 36 ∨ v 29 ∨ v 43
  c4735 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ v 82 ∨ v 89
  c4736 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ v 82 ∨ ¬ v 85
  c4737 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ v 82
  c4739 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ ¬ v 78 ∨ ¬ v 85
  c4740 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ ¬ v 78
  c4741 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ v 36 ∨ v 89
  c4742 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ v 36 ∨ ¬ v 85
  c4743 : ¬ v 56 ∨ v 43 ∨ v 75 ∨ v 36
  c4744 : ¬ v 56 ∨ v 43 ∨ ¬ v 71 ∨ v 82 ∨ v 89
  c4745 : ¬ v 56 ∨ v 43 ∨ ¬ v 71 ∨ v 82 ∨ ¬ v 85
  c4746 : ¬ v 56 ∨ v 43 ∨ ¬ v 71 ∨ v 82
  c4749 : ¬ v 56 ∨ v 43 ∨ ¬ v 71 ∨ ¬ v 78
  c4751 : ¬ v 56 ∨ v 43 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4752 : ¬ v 56 ∨ v 43 ∨ ¬ v 71 ∨ v 36
  c4754 : ¬ v 56 ∨ v 43 ∨ v 29 ∨ v 82 ∨ ¬ v 85
  c4755 : ¬ v 56 ∨ v 43 ∨ v 29 ∨ v 82

structure Input29 (v : Nat → Prop) : Prop where
  c4758 : ¬ v 56 ∨ v 43 ∨ v 29 ∨ ¬ v 78
  c4761 : ¬ v 56 ∨ v 43 ∨ v 29 ∨ v 36
  c4762 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ v 83 ∨ v 90
  c4763 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ v 83 ∨ ¬ v 85
  c4764 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ v 83 ∨ v 43
  c4765 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ ¬ v 78 ∨ v 90
  c4766 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ ¬ v 78 ∨ ¬ v 85
  c4767 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ ¬ v 78 ∨ v 43
  c4768 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ v 36 ∨ v 90
  c4769 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ v 36 ∨ ¬ v 85
  c4770 : ¬ v 57 ∨ v 1 ∨ v 76 ∨ v 36 ∨ v 43
  c4771 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ v 83 ∨ v 90
  c4772 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ v 83 ∨ ¬ v 85
  c4773 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ v 83 ∨ v 43
  c4774 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 90
  c4776 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 43
  c4777 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ v 90
  c4778 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4779 : ¬ v 57 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ v 43
  c4780 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ v 83 ∨ v 90
  c4781 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ v 83 ∨ ¬ v 85
  c4782 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ v 83 ∨ v 43
  c4783 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ v 90
  c4784 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4785 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4786 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ v 36 ∨ v 90
  c4787 : ¬ v 57 ∨ v 1 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4791 : ¬ v 58 ∨ v 8 ∨ v 76 ∨ v 83 ∨ v 43
  c4796 : ¬ v 58 ∨ v 8 ∨ v 76 ∨ v 36 ∨ ¬ v 85
  c4798 : ¬ v 58 ∨ v 8 ∨ ¬ v 71 ∨ v 83 ∨ v 90
  c4799 : ¬ v 58 ∨ v 8 ∨ ¬ v 71 ∨ v 83 ∨ ¬ v 85
  c4807 : ¬ v 58 ∨ v 8 ∨ v 29 ∨ v 83 ∨ v 90
  c4817 : ¬ v 59 ∨ v 15 ∨ v 76 ∨ v 83 ∨ ¬ v 85
  c4818 : ¬ v 59 ∨ v 15 ∨ v 76 ∨ v 83 ∨ v 43
  c4819 : ¬ v 59 ∨ v 15 ∨ v 76 ∨ ¬ v 78 ∨ v 90
  c4820 : ¬ v 59 ∨ v 15 ∨ v 76 ∨ ¬ v 78 ∨ ¬ v 85
  c4822 : ¬ v 59 ∨ v 15 ∨ v 76 ∨ v 36 ∨ v 90
  c4823 : ¬ v 59 ∨ v 15 ∨ v 76 ∨ v 36 ∨ ¬ v 85
  c4825 : ¬ v 59 ∨ v 15 ∨ ¬ v 71 ∨ v 83 ∨ v 90
  c4843 : ¬ v 60 ∨ v 22 ∨ v 76 ∨ v 83 ∨ v 90
  c4844 : ¬ v 60 ∨ v 22 ∨ v 76 ∨ v 83 ∨ ¬ v 85
  c4845 : ¬ v 60 ∨ v 22 ∨ v 76 ∨ v 83 ∨ v 43
  c4847 : ¬ v 60 ∨ v 22 ∨ v 76 ∨ ¬ v 78 ∨ ¬ v 85
  c4848 : ¬ v 60 ∨ v 22 ∨ v 76 ∨ ¬ v 78 ∨ v 43
  c4849 : ¬ v 60 ∨ v 22 ∨ v 76 ∨ v 36 ∨ v 90
  c4852 : ¬ v 60 ∨ v 22 ∨ ¬ v 71 ∨ v 83 ∨ v 90
  c4854 : ¬ v 60 ∨ v 22 ∨ ¬ v 71 ∨ v 83 ∨ v 43
  c4858 : ¬ v 60 ∨ v 22 ∨ ¬ v 71 ∨ v 36 ∨ v 90
  c4861 : ¬ v 60 ∨ v 22 ∨ v 29 ∨ v 83 ∨ v 90
  c4863 : ¬ v 60 ∨ v 22 ∨ v 29 ∨ v 83 ∨ v 43
  c4864 : ¬ v 60 ∨ v 22 ∨ v 29 ∨ ¬ v 78 ∨ v 90
  c4866 : ¬ v 60 ∨ v 22 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4867 : ¬ v 60 ∨ v 22 ∨ v 29 ∨ v 36 ∨ v 90
  c4870 : ¬ v 61 ∨ v 29 ∨ v 76 ∨ v 83 ∨ v 90
  c4871 : ¬ v 61 ∨ v 29 ∨ v 76 ∨ v 83 ∨ ¬ v 85
  c4872 : ¬ v 61 ∨ v 29 ∨ v 76 ∨ v 83 ∨ v 43
  c4873 : ¬ v 61 ∨ v 29 ∨ v 76 ∨ ¬ v 78 ∨ v 90
  c4874 : ¬ v 61 ∨ v 29 ∨ v 76 ∨ ¬ v 78 ∨ ¬ v 85
  c4879 : ¬ v 61 ∨ v 29 ∨ ¬ v 71 ∨ v 83 ∨ v 90
  c4882 : ¬ v 61 ∨ v 29 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 90
  c4885 : ¬ v 61 ∨ v 29 ∨ ¬ v 71 ∨ v 36 ∨ v 90
  c4888 : ¬ v 61 ∨ v 29 ∨ v 83 ∨ v 90
  c4889 : ¬ v 61 ∨ v 29 ∨ v 83 ∨ ¬ v 85
  c4890 : ¬ v 61 ∨ v 29 ∨ v 83 ∨ v 43
  c4891 : ¬ v 61 ∨ v 29 ∨ ¬ v 78 ∨ v 90
  c4892 : ¬ v 61 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4893 : ¬ v 61 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4894 : ¬ v 61 ∨ v 29 ∨ v 36 ∨ v 90
  c4895 : ¬ v 61 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4896 : ¬ v 61 ∨ v 29 ∨ v 36 ∨ v 43
  c4898 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ v 83 ∨ ¬ v 85
  c4899 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ v 83 ∨ v 43
  c4900 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ ¬ v 78 ∨ v 90
  c4901 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ ¬ v 78 ∨ ¬ v 85
  c4902 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ ¬ v 78 ∨ v 43
  c4903 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ v 90
  c4904 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ ¬ v 85
  c4905 : ¬ v 62 ∨ v 36 ∨ v 76 ∨ v 43
  c4908 : ¬ v 62 ∨ v 36 ∨ ¬ v 71 ∨ v 83 ∨ v 43
  c4912 : ¬ v 62 ∨ v 36 ∨ ¬ v 71 ∨ v 90

structure Input30 (v : Nat → Prop) : Prop where
  c4913 : ¬ v 62 ∨ v 36 ∨ ¬ v 71 ∨ ¬ v 85
  c4914 : ¬ v 62 ∨ v 36 ∨ ¬ v 71 ∨ v 43
  c4915 : ¬ v 62 ∨ v 36 ∨ v 29 ∨ v 83 ∨ v 90
  c4921 : ¬ v 62 ∨ v 36 ∨ v 29 ∨ v 90
  c4922 : ¬ v 62 ∨ v 36 ∨ v 29 ∨ ¬ v 85
  c4923 : ¬ v 62 ∨ v 36 ∨ v 29 ∨ v 43
  c4925 : ¬ v 63 ∨ v 43 ∨ v 76 ∨ v 83 ∨ ¬ v 85
  c4926 : ¬ v 63 ∨ v 43 ∨ v 76 ∨ v 83
  c4928 : ¬ v 63 ∨ v 43 ∨ v 76 ∨ ¬ v 78 ∨ ¬ v 85
  c4929 : ¬ v 63 ∨ v 43 ∨ v 76 ∨ ¬ v 78
  c4931 : ¬ v 63 ∨ v 43 ∨ v 76 ∨ v 36 ∨ ¬ v 85
  c4932 : ¬ v 63 ∨ v 43 ∨ v 76 ∨ v 36
  c4933 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ v 83 ∨ v 90
  c4934 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ v 83 ∨ ¬ v 85
  c4935 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ v 83
  c4937 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ ¬ v 78 ∨ ¬ v 85
  c4938 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ ¬ v 78
  c4939 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ v 36 ∨ v 90
  c4940 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4941 : ¬ v 63 ∨ v 43 ∨ ¬ v 71 ∨ v 36
  c4942 : ¬ v 63 ∨ v 43 ∨ v 29 ∨ v 83 ∨ v 90
  c4943 : ¬ v 63 ∨ v 43 ∨ v 29 ∨ v 83 ∨ ¬ v 85
  c4944 : ¬ v 63 ∨ v 43 ∨ v 29 ∨ v 83
  c4947 : ¬ v 63 ∨ v 43 ∨ v 29 ∨ ¬ v 78
  c4950 : ¬ v 63 ∨ v 43 ∨ v 29 ∨ v 36
  c4951 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ v 84 ∨ v 91
  c4952 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ v 84 ∨ ¬ v 85
  c4953 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ v 84 ∨ v 43
  c4954 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ ¬ v 78 ∨ v 91
  c4955 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ ¬ v 78 ∨ ¬ v 85
  c4956 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ ¬ v 78 ∨ v 43
  c4957 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ v 36 ∨ v 91
  c4958 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ v 36 ∨ ¬ v 85
  c4959 : ¬ v 64 ∨ v 1 ∨ v 77 ∨ v 36 ∨ v 43
  c4960 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ v 84 ∨ v 91
  c4961 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85
  c4962 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ v 84 ∨ v 43
  c4963 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 91
  c4965 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 43
  c4966 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ v 91
  c4967 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c4968 : ¬ v 64 ∨ v 1 ∨ ¬ v 71 ∨ v 36 ∨ v 43
  c4969 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ v 84 ∨ v 91
  c4970 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ v 84 ∨ ¬ v 85
  c4971 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ v 84 ∨ v 43
  c4972 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ v 91
  c4973 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ ¬ v 85
  c4974 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c4975 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ v 36 ∨ v 91
  c4976 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c4977 : ¬ v 64 ∨ v 1 ∨ v 29 ∨ v 36 ∨ v 43
  c4979 : ¬ v 65 ∨ v 8 ∨ v 77 ∨ v 84 ∨ ¬ v 85
  c4988 : ¬ v 65 ∨ v 8 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85
  c4996 : ¬ v 65 ∨ v 8 ∨ v 29 ∨ v 84 ∨ v 91
  c5005 : ¬ v 66 ∨ v 15 ∨ v 77 ∨ v 84 ∨ v 91
  c5007 : ¬ v 66 ∨ v 15 ∨ v 77 ∨ v 84 ∨ v 43
  c5008 : ¬ v 66 ∨ v 15 ∨ v 77 ∨ ¬ v 78 ∨ v 91
  c5011 : ¬ v 66 ∨ v 15 ∨ v 77 ∨ v 36 ∨ v 91
  c5012 : ¬ v 66 ∨ v 15 ∨ v 77 ∨ v 36 ∨ ¬ v 85
  c5014 : ¬ v 66 ∨ v 15 ∨ ¬ v 71 ∨ v 84 ∨ v 91
  c5017 : ¬ v 66 ∨ v 15 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 91
  c5023 : ¬ v 66 ∨ v 15 ∨ v 29 ∨ v 84 ∨ v 91
  c5026 : ¬ v 66 ∨ v 15 ∨ v 29 ∨ ¬ v 78 ∨ v 91
  c5033 : ¬ v 67 ∨ v 22 ∨ v 77 ∨ v 84 ∨ ¬ v 85
  c5034 : ¬ v 67 ∨ v 22 ∨ v 77 ∨ v 84 ∨ v 43
  c5037 : ¬ v 67 ∨ v 22 ∨ v 77 ∨ ¬ v 78 ∨ v 43
  c5038 : ¬ v 67 ∨ v 22 ∨ v 77 ∨ v 36 ∨ v 91
  c5039 : ¬ v 67 ∨ v 22 ∨ v 77 ∨ v 36 ∨ ¬ v 85
  c5040 : ¬ v 67 ∨ v 22 ∨ v 77 ∨ v 36 ∨ v 43
  c5042 : ¬ v 67 ∨ v 22 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85
  c5044 : ¬ v 67 ∨ v 22 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 91
  c5047 : ¬ v 67 ∨ v 22 ∨ ¬ v 71 ∨ v 36 ∨ v 91
  c5050 : ¬ v 67 ∨ v 22 ∨ v 29 ∨ v 84 ∨ v 91
  c5051 : ¬ v 67 ∨ v 22 ∨ v 29 ∨ v 84 ∨ ¬ v 85
  c5052 : ¬ v 67 ∨ v 22 ∨ v 29 ∨ v 84 ∨ v 43
  c5056 : ¬ v 67 ∨ v 22 ∨ v 29 ∨ v 36 ∨ v 91
  c5059 : ¬ v 68 ∨ v 29 ∨ v 77 ∨ v 84 ∨ v 91
  c5060 : ¬ v 68 ∨ v 29 ∨ v 77 ∨ v 84 ∨ ¬ v 85
  c5061 : ¬ v 68 ∨ v 29 ∨ v 77 ∨ v 84 ∨ v 43
  c5062 : ¬ v 68 ∨ v 29 ∨ v 77 ∨ ¬ v 78 ∨ v 91

structure Input31 (v : Nat → Prop) : Prop where
  c5064 : ¬ v 68 ∨ v 29 ∨ v 77 ∨ ¬ v 78 ∨ v 43
  c5068 : ¬ v 68 ∨ v 29 ∨ ¬ v 71 ∨ v 84 ∨ v 91
  c5069 : ¬ v 68 ∨ v 29 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85
  c5070 : ¬ v 68 ∨ v 29 ∨ ¬ v 71 ∨ v 84 ∨ v 43
  c5071 : ¬ v 68 ∨ v 29 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 91
  c5077 : ¬ v 68 ∨ v 29 ∨ v 84 ∨ v 91
  c5078 : ¬ v 68 ∨ v 29 ∨ v 84 ∨ ¬ v 85
  c5079 : ¬ v 68 ∨ v 29 ∨ v 84 ∨ v 43
  c5080 : ¬ v 68 ∨ v 29 ∨ ¬ v 78 ∨ v 91
  c5082 : ¬ v 68 ∨ v 29 ∨ ¬ v 78 ∨ v 43
  c5083 : ¬ v 68 ∨ v 29 ∨ v 36 ∨ v 91
  c5084 : ¬ v 68 ∨ v 29 ∨ v 36 ∨ ¬ v 85
  c5085 : ¬ v 68 ∨ v 29 ∨ v 36 ∨ v 43
  c5086 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ v 84 ∨ v 91
  c5087 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ v 84 ∨ ¬ v 85
  c5089 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ ¬ v 78 ∨ v 91
  c5090 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ ¬ v 78 ∨ ¬ v 85
  c5091 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ ¬ v 78 ∨ v 43
  c5092 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ v 91
  c5093 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ ¬ v 85
  c5094 : ¬ v 69 ∨ v 36 ∨ v 77 ∨ v 43
  c5095 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ v 84 ∨ v 91
  c5096 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85
  c5097 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ v 84 ∨ v 43
  c5098 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ ¬ v 78 ∨ v 91
  c5101 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ v 91
  c5102 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ ¬ v 85
  c5103 : ¬ v 69 ∨ v 36 ∨ ¬ v 71 ∨ v 43
  c5105 : ¬ v 69 ∨ v 36 ∨ v 29 ∨ v 84 ∨ ¬ v 85
  c5107 : ¬ v 69 ∨ v 36 ∨ v 29 ∨ ¬ v 78 ∨ v 91
  c5110 : ¬ v 69 ∨ v 36 ∨ v 29 ∨ v 91
  c5111 : ¬ v 69 ∨ v 36 ∨ v 29 ∨ ¬ v 85
  c5112 : ¬ v 69 ∨ v 36 ∨ v 29 ∨ v 43
  c5113 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ v 84 ∨ v 91
  c5114 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ v 84 ∨ ¬ v 85
  c5115 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ v 84
  c5116 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ ¬ v 78 ∨ v 91
  c5117 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ ¬ v 78 ∨ ¬ v 85
  c5118 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ ¬ v 78
  c5119 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ v 36 ∨ v 91
  c5120 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ v 36 ∨ ¬ v 85
  c5121 : ¬ v 70 ∨ v 43 ∨ v 77 ∨ v 36
  c5123 : ¬ v 70 ∨ v 43 ∨ ¬ v 71 ∨ v 84 ∨ ¬ v 85
  c5124 : ¬ v 70 ∨ v 43 ∨ ¬ v 71 ∨ v 84
  c5127 : ¬ v 70 ∨ v 43 ∨ ¬ v 71 ∨ ¬ v 78
  c5128 : ¬ v 70 ∨ v 43 ∨ ¬ v 71 ∨ v 36 ∨ v 91
  c5129 : ¬ v 70 ∨ v 43 ∨ ¬ v 71 ∨ v 36 ∨ ¬ v 85
  c5130 : ¬ v 70 ∨ v 43 ∨ ¬ v 71 ∨ v 36
  c5131 : ¬ v 70 ∨ v 43 ∨ v 29 ∨ v 84 ∨ v 91
  c5132 : ¬ v 70 ∨ v 43 ∨ v 29 ∨ v 84 ∨ ¬ v 85
  c5133 : ¬ v 70 ∨ v 43 ∨ v 29 ∨ v 84
  c5136 : ¬ v 70 ∨ v 43 ∨ v 29 ∨ ¬ v 78
  c5139 : ¬ v 70 ∨ v 43 ∨ v 29 ∨ v 36
  c5140 : v 2 ∨ v 71 ∨ v 78 ∨ v 85
  c5141 : v 2 ∨ v 71 ∨ v 78 ∨ ¬ v 86
  c5142 : v 2 ∨ v 71 ∨ v 78 ∨ v 44
  c5143 : v 2 ∨ v 71 ∨ ¬ v 79 ∨ v 85
  c5145 : v 2 ∨ v 71 ∨ ¬ v 79 ∨ v 44
  c5146 : v 2 ∨ v 71 ∨ v 37 ∨ v 85
  c5148 : v 2 ∨ v 71 ∨ v 37 ∨ v 44
  c5149 : v 2 ∨ ¬ v 72 ∨ v 78 ∨ v 85
  c5151 : v 2 ∨ ¬ v 72 ∨ v 78 ∨ v 44
  c5155 : v 2 ∨ ¬ v 72 ∨ v 37 ∨ v 85
  c5156 : v 2 ∨ ¬ v 72 ∨ v 37 ∨ ¬ v 86
  c5158 : v 2 ∨ v 30 ∨ v 78 ∨ v 85
  c5159 : v 2 ∨ v 30 ∨ v 78 ∨ ¬ v 86
  c5160 : v 2 ∨ v 30 ∨ v 78 ∨ v 44
  c5163 : v 2 ∨ v 30 ∨ ¬ v 79 ∨ v 44
  c5164 : v 2 ∨ v 30 ∨ v 37 ∨ v 85
  c5169 : v 16 ∨ v 73 ∨ v 80 ∨ v 44
  c5173 : v 16 ∨ v 73 ∨ v 37 ∨ v 87
  c5183 : v 16 ∨ ¬ v 72 ∨ v 37 ∨ ¬ v 86
  c5185 : v 16 ∨ v 30 ∨ v 80 ∨ v 87
  c5186 : v 16 ∨ v 30 ∨ v 80 ∨ ¬ v 86
  c5187 : v 16 ∨ v 30 ∨ v 80 ∨ v 44
  c5196 : v 23 ∨ v 74 ∨ v 81 ∨ v 44
  c5200 : v 23 ∨ v 74 ∨ v 37 ∨ v 88
  c5208 : v 23 ∨ ¬ v 72 ∨ ¬ v 79 ∨ v 44
  c5212 : v 23 ∨ v 30 ∨ v 81 ∨ v 88
  c5213 : v 23 ∨ v 30 ∨ v 81 ∨ ¬ v 86

structure Input32 (v : Nat → Prop) : Prop where
  c5214 : v 23 ∨ v 30 ∨ v 81 ∨ v 44
  c5218 : v 23 ∨ v 30 ∨ v 37 ∨ v 88
  c5222 : ¬ v 50 ∨ v 2 ∨ v 75 ∨ v 82 ∨ ¬ v 86
  c5223 : ¬ v 50 ∨ v 2 ∨ v 75 ∨ v 82 ∨ v 44
  c5228 : ¬ v 50 ∨ v 2 ∨ v 75 ∨ v 37 ∨ ¬ v 86
  c5232 : ¬ v 50 ∨ v 2 ∨ ¬ v 72 ∨ v 82 ∨ v 44
  c5239 : ¬ v 50 ∨ v 2 ∨ v 30 ∨ v 82 ∨ v 89
  c5245 : ¬ v 50 ∨ v 2 ∨ v 30 ∨ v 37 ∨ v 89
  c5271 : ¬ v 51 ∨ v 9 ∨ v 30 ∨ ¬ v 79 ∨ v 44
  c5332 : ¬ v 54 ∨ v 30 ∨ v 75 ∨ ¬ v 79 ∨ v 89
  c5344 : ¬ v 54 ∨ v 30 ∨ ¬ v 72 ∨ v 37 ∨ v 89
  c5347 : ¬ v 54 ∨ v 30 ∨ v 82 ∨ v 89
  c5348 : ¬ v 54 ∨ v 30 ∨ v 82 ∨ ¬ v 86
  c5349 : ¬ v 54 ∨ v 30 ∨ v 82 ∨ v 44
  c5352 : ¬ v 54 ∨ v 30 ∨ ¬ v 79 ∨ v 44
  c5353 : ¬ v 54 ∨ v 30 ∨ v 37 ∨ v 89
  c5355 : ¬ v 54 ∨ v 30 ∨ v 37 ∨ v 44
  c5362 : ¬ v 55 ∨ v 37 ∨ v 75 ∨ v 89
  c5364 : ¬ v 55 ∨ v 37 ∨ v 75 ∨ v 44
  c5371 : ¬ v 55 ∨ v 37 ∨ ¬ v 72 ∨ v 89
  c5372 : ¬ v 55 ∨ v 37 ∨ ¬ v 72 ∨ ¬ v 86
  c5380 : ¬ v 55 ∨ v 37 ∨ v 30 ∨ v 89
  c5392 : ¬ v 56 ∨ v 44 ∨ ¬ v 72 ∨ v 82 ∨ v 89
  c5394 : ¬ v 56 ∨ v 44 ∨ ¬ v 72 ∨ v 82
  c5403 : ¬ v 56 ∨ v 44 ∨ v 30 ∨ v 82
  c5406 : ¬ v 56 ∨ v 44 ∨ v 30 ∨ ¬ v 79
  c5412 : ¬ v 57 ∨ v 2 ∨ v 76 ∨ v 83 ∨ v 44
  c5419 : ¬ v 57 ∨ v 2 ∨ ¬ v 72 ∨ v 83 ∨ v 90
  c5420 : ¬ v 57 ∨ v 2 ∨ ¬ v 72 ∨ v 83 ∨ ¬ v 86
  c5421 : ¬ v 57 ∨ v 2 ∨ ¬ v 72 ∨ v 83 ∨ v 44
  c5428 : ¬ v 57 ∨ v 2 ∨ v 30 ∨ v 83 ∨ v 90
  c5430 : ¬ v 57 ∨ v 2 ∨ v 30 ∨ v 83 ∨ v 44
  c5435 : ¬ v 57 ∨ v 2 ∨ v 30 ∨ v 37 ∨ ¬ v 86
  c5446 : ¬ v 58 ∨ v 9 ∨ ¬ v 72 ∨ v 83 ∨ v 90
  c5470 : ¬ v 59 ∨ v 16 ∨ v 76 ∨ v 37 ∨ v 90
  c5527 : ¬ v 61 ∨ v 30 ∨ ¬ v 72 ∨ v 83 ∨ v 90
  c5533 : ¬ v 61 ∨ v 30 ∨ ¬ v 72 ∨ v 37 ∨ v 90
  c5536 : ¬ v 61 ∨ v 30 ∨ v 83 ∨ v 90
  c5538 : ¬ v 61 ∨ v 30 ∨ v 83 ∨ v 44
  c5542 : ¬ v 61 ∨ v 30 ∨ v 37 ∨ v 90
  c5551 : ¬ v 62 ∨ v 37 ∨ v 76 ∨ v 90
  c5552 : ¬ v 62 ∨ v 37 ∨ v 76 ∨ ¬ v 86
  c5553 : ¬ v 62 ∨ v 37 ∨ v 76 ∨ v 44
  c5559 : ¬ v 62 ∨ v 37 ∨ ¬ v 72 ∨ ¬ v 79 ∨ v 44
  c5560 : ¬ v 62 ∨ v 37 ∨ ¬ v 72 ∨ v 90
  c5561 : ¬ v 62 ∨ v 37 ∨ ¬ v 72 ∨ ¬ v 86
  c5562 : ¬ v 62 ∨ v 37 ∨ ¬ v 72 ∨ v 44
  c5563 : ¬ v 62 ∨ v 37 ∨ v 30 ∨ v 83 ∨ v 90
  c5569 : ¬ v 62 ∨ v 37 ∨ v 30 ∨ v 90
  c5570 : ¬ v 62 ∨ v 37 ∨ v 30 ∨ ¬ v 86
  c5571 : ¬ v 62 ∨ v 37 ∨ v 30 ∨ v 44
  c5574 : ¬ v 63 ∨ v 44 ∨ v 76 ∨ v 83
  c5583 : ¬ v 63 ∨ v 44 ∨ ¬ v 72 ∨ v 83
  c5592 : ¬ v 63 ∨ v 44 ∨ v 30 ∨ v 83
  c5602 : ¬ v 64 ∨ v 2 ∨ v 77 ∨ ¬ v 79 ∨ v 91
  c5603 : ¬ v 64 ∨ v 2 ∨ v 77 ∨ ¬ v 79 ∨ ¬ v 86
  c5610 : ¬ v 64 ∨ v 2 ∨ ¬ v 72 ∨ v 84 ∨ v 44
  c5614 : ¬ v 64 ∨ v 2 ∨ ¬ v 72 ∨ v 37 ∨ v 91
  c5620 : ¬ v 64 ∨ v 2 ∨ v 30 ∨ ¬ v 79 ∨ v 91
  c5637 : ¬ v 65 ∨ v 9 ∨ ¬ v 72 ∨ v 84 ∨ v 44
  c5656 : ¬ v 66 ∨ v 16 ∨ v 77 ∨ ¬ v 79 ∨ v 91
  c5682 : ¬ v 67 ∨ v 23 ∨ v 77 ∨ v 84 ∨ v 44
  c5709 : ¬ v 68 ∨ v 30 ∨ v 77 ∨ v 84 ∨ v 44
  c5725 : ¬ v 68 ∨ v 30 ∨ v 84 ∨ v 91
  c5727 : ¬ v 68 ∨ v 30 ∨ v 84 ∨ v 44
  c5730 : ¬ v 68 ∨ v 30 ∨ ¬ v 79 ∨ v 44
  c5731 : ¬ v 68 ∨ v 30 ∨ v 37 ∨ v 91
  c5741 : ¬ v 69 ∨ v 37 ∨ v 77 ∨ ¬ v 86
  c5742 : ¬ v 69 ∨ v 37 ∨ v 77 ∨ v 44
  c5743 : ¬ v 69 ∨ v 37 ∨ ¬ v 72 ∨ v 84 ∨ v 91
  c5744 : ¬ v 69 ∨ v 37 ∨ ¬ v 72 ∨ v 84 ∨ ¬ v 86
  c5745 : ¬ v 69 ∨ v 37 ∨ ¬ v 72 ∨ v 84 ∨ v 44
  c5749 : ¬ v 69 ∨ v 37 ∨ ¬ v 72 ∨ v 91
  c5763 : ¬ v 70 ∨ v 44 ∨ v 77 ∨ v 84
  c5764 : ¬ v 70 ∨ v 44 ∨ v 77 ∨ ¬ v 79 ∨ v 91
  c5766 : ¬ v 70 ∨ v 44 ∨ v 77 ∨ ¬ v 79
  c5772 : ¬ v 70 ∨ v 44 ∨ ¬ v 72 ∨ v 84
  c5781 : ¬ v 70 ∨ v 44 ∨ v 30 ∨ v 84
  c5788 : v 3 ∨ v 71 ∨ v 78 ∨ v 85
  c5789 : v 3 ∨ v 71 ∨ v 78 ∨ ¬ v 87

structure Input33 (v : Nat → Prop) : Prop where
  c5790 : v 3 ∨ v 71 ∨ v 78 ∨ v 45
  c5791 : v 3 ∨ v 71 ∨ ¬ v 80 ∨ v 85
  c5794 : v 3 ∨ v 71 ∨ v 38 ∨ v 85
  c5795 : v 3 ∨ v 71 ∨ v 38 ∨ ¬ v 87
  c5796 : v 3 ∨ v 71 ∨ v 38 ∨ v 45
  c5797 : v 3 ∨ ¬ v 73 ∨ v 78 ∨ v 85
  c5798 : v 3 ∨ ¬ v 73 ∨ v 78 ∨ ¬ v 87
  c5799 : v 3 ∨ ¬ v 73 ∨ v 78 ∨ v 45
  c5800 : v 3 ∨ ¬ v 73 ∨ ¬ v 80 ∨ v 85
  c5803 : v 3 ∨ ¬ v 73 ∨ v 38 ∨ v 85
  c5805 : v 3 ∨ ¬ v 73 ∨ v 38 ∨ v 45
  c5806 : v 3 ∨ v 31 ∨ v 78 ∨ v 85
  c5808 : v 3 ∨ v 31 ∨ v 78 ∨ v 45
  c5812 : v 3 ∨ v 31 ∨ v 38 ∨ v 85
  c5813 : v 3 ∨ v 31 ∨ v 38 ∨ ¬ v 87
  c5817 : v 10 ∨ v 72 ∨ v 79 ∨ v 45
  c5821 : v 10 ∨ v 72 ∨ v 38 ∨ v 86
  c5823 : v 10 ∨ v 72 ∨ v 38 ∨ v 45
  c5830 : v 10 ∨ ¬ v 73 ∨ v 38 ∨ v 86
  c5831 : v 10 ∨ ¬ v 73 ∨ v 38 ∨ ¬ v 87
  c5834 : v 10 ∨ v 31 ∨ v 79 ∨ ¬ v 87
  c5835 : v 10 ∨ v 31 ∨ v 79 ∨ v 45
  c5843 : v 24 ∨ v 74 ∨ v 81 ∨ ¬ v 87
  c5844 : v 24 ∨ v 74 ∨ v 81 ∨ v 45
  c5848 : v 24 ∨ v 74 ∨ v 38 ∨ v 88
  c5850 : v 24 ∨ v 74 ∨ v 38 ∨ v 45
  c5852 : v 24 ∨ ¬ v 73 ∨ v 81 ∨ ¬ v 87
  c5853 : v 24 ∨ ¬ v 73 ∨ v 81 ∨ v 45
  c5860 : v 24 ∨ v 31 ∨ v 81 ∨ v 88
  c5861 : v 24 ∨ v 31 ∨ v 81 ∨ ¬ v 87
  c5862 : v 24 ∨ v 31 ∨ v 81 ∨ v 45
  c5866 : v 24 ∨ v 31 ∨ v 38 ∨ v 88
  c5870 : ¬ v 50 ∨ v 3 ∨ v 75 ∨ v 82 ∨ ¬ v 87
  c5871 : ¬ v 50 ∨ v 3 ∨ v 75 ∨ v 82 ∨ v 45
  c5872 : ¬ v 50 ∨ v 3 ∨ v 75 ∨ ¬ v 80 ∨ v 89
  c5875 : ¬ v 50 ∨ v 3 ∨ v 75 ∨ v 38 ∨ v 89
  c5877 : ¬ v 50 ∨ v 3 ∨ v 75 ∨ v 38 ∨ v 45
  c5879 : ¬ v 50 ∨ v 3 ∨ ¬ v 73 ∨ v 82 ∨ ¬ v 87
  c5888 : ¬ v 50 ∨ v 3 ∨ v 31 ∨ v 82 ∨ ¬ v 87
  c5889 : ¬ v 50 ∨ v 3 ∨ v 31 ∨ v 82 ∨ v 45
  c5931 : ¬ v 52 ∨ v 17 ∨ v 75 ∨ v 38 ∨ v 45
  c5943 : ¬ v 52 ∨ v 17 ∨ v 31 ∨ v 82 ∨ v 45
  c5944 : ¬ v 52 ∨ v 17 ∨ v 31 ∨ ¬ v 80 ∨ v 89
  c5970 : ¬ v 53 ∨ v 24 ∨ v 31 ∨ v 82 ∨ v 45
  c5978 : ¬ v 54 ∨ v 31 ∨ v 75 ∨ v 82 ∨ ¬ v 87
  c5979 : ¬ v 54 ∨ v 31 ∨ v 75 ∨ v 82 ∨ v 45
  c5981 : ¬ v 54 ∨ v 31 ∨ v 75 ∨ ¬ v 80 ∨ ¬ v 87
  c5986 : ¬ v 54 ∨ v 31 ∨ ¬ v 73 ∨ v 82 ∨ v 89
  c5988 : ¬ v 54 ∨ v 31 ∨ ¬ v 73 ∨ v 82 ∨ v 45
  c5995 : ¬ v 54 ∨ v 31 ∨ v 82 ∨ v 89
  c5996 : ¬ v 54 ∨ v 31 ∨ v 82 ∨ ¬ v 87
  c5997 : ¬ v 54 ∨ v 31 ∨ v 82 ∨ v 45
  c5998 : ¬ v 54 ∨ v 31 ∨ ¬ v 80 ∨ v 89
  c5999 : ¬ v 54 ∨ v 31 ∨ ¬ v 80 ∨ ¬ v 87
  c6000 : ¬ v 54 ∨ v 31 ∨ ¬ v 80 ∨ v 45
  c6001 : ¬ v 54 ∨ v 31 ∨ v 38 ∨ v 89
  c6003 : ¬ v 54 ∨ v 31 ∨ v 38 ∨ v 45
  c6004 : ¬ v 55 ∨ v 38 ∨ v 75 ∨ v 82 ∨ v 89
  c6010 : ¬ v 55 ∨ v 38 ∨ v 75 ∨ v 89
  c6011 : ¬ v 55 ∨ v 38 ∨ v 75 ∨ ¬ v 87
  c6012 : ¬ v 55 ∨ v 38 ∨ v 75 ∨ v 45
  c6019 : ¬ v 55 ∨ v 38 ∨ ¬ v 73 ∨ v 89
  c6021 : ¬ v 55 ∨ v 38 ∨ ¬ v 73 ∨ v 45
  c6028 : ¬ v 55 ∨ v 38 ∨ v 31 ∨ v 89
  c6030 : ¬ v 55 ∨ v 38 ∨ v 31 ∨ v 45
  c6033 : ¬ v 56 ∨ v 45 ∨ v 75 ∨ v 82
  c6036 : ¬ v 56 ∨ v 45 ∨ v 75 ∨ ¬ v 80
  c6039 : ¬ v 56 ∨ v 45 ∨ v 75 ∨ v 38
  c6042 : ¬ v 56 ∨ v 45 ∨ ¬ v 73 ∨ v 82
  c6051 : ¬ v 56 ∨ v 45 ∨ v 31 ∨ v 82
  c6056 : ¬ v 56 ∨ v 45 ∨ v 31 ∨ v 38 ∨ ¬ v 87
  c6057 : ¬ v 56 ∨ v 45 ∨ v 31 ∨ v 38
  c6059 : ¬ v 57 ∨ v 3 ∨ v 76 ∨ v 83 ∨ ¬ v 87
  c6060 : ¬ v 57 ∨ v 3 ∨ v 76 ∨ v 83 ∨ v 45
  c6063 : ¬ v 57 ∨ v 3 ∨ v 76 ∨ ¬ v 80 ∨ v 45
  c6064 : ¬ v 57 ∨ v 3 ∨ v 76 ∨ v 38 ∨ v 90
  c6065 : ¬ v 57 ∨ v 3 ∨ v 76 ∨ v 38 ∨ ¬ v 87
  c6066 : ¬ v 57 ∨ v 3 ∨ v 76 ∨ v 38 ∨ v 45
  c6067 : ¬ v 57 ∨ v 3 ∨ ¬ v 73 ∨ v 83 ∨ v 90
  c6076 : ¬ v 57 ∨ v 3 ∨ v 31 ∨ v 83 ∨ v 90

structure Input34 (v : Nat → Prop) : Prop where
  c6079 : ¬ v 57 ∨ v 3 ∨ v 31 ∨ ¬ v 80 ∨ v 90
  c6082 : ¬ v 57 ∨ v 3 ∨ v 31 ∨ v 38 ∨ v 90
  c6123 : ¬ v 59 ∨ v 17 ∨ ¬ v 73 ∨ v 83 ∨ v 45
  c6172 : ¬ v 61 ∨ v 31 ∨ v 76 ∨ v 38 ∨ v 90
  c6178 : ¬ v 61 ∨ v 31 ∨ ¬ v 73 ∨ ¬ v 80 ∨ v 90
  c6183 : ¬ v 61 ∨ v 31 ∨ ¬ v 73 ∨ v 38 ∨ v 45
  c6184 : ¬ v 61 ∨ v 31 ∨ v 83 ∨ v 90
  c6185 : ¬ v 61 ∨ v 31 ∨ v 83 ∨ ¬ v 87
  c6186 : ¬ v 61 ∨ v 31 ∨ v 83 ∨ v 45
  c6187 : ¬ v 61 ∨ v 31 ∨ ¬ v 80 ∨ v 90
  c6190 : ¬ v 61 ∨ v 31 ∨ v 38 ∨ v 90
  c6196 : ¬ v 62 ∨ v 38 ∨ v 76 ∨ ¬ v 80 ∨ v 90
  c6199 : ¬ v 62 ∨ v 38 ∨ v 76 ∨ v 90
  c6200 : ¬ v 62 ∨ v 38 ∨ v 76 ∨ ¬ v 87
  c6201 : ¬ v 62 ∨ v 38 ∨ v 76 ∨ v 45
  c6208 : ¬ v 62 ∨ v 38 ∨ ¬ v 73 ∨ v 90
  c6210 : ¬ v 62 ∨ v 38 ∨ ¬ v 73 ∨ v 45
  c6211 : ¬ v 62 ∨ v 38 ∨ v 31 ∨ v 83 ∨ v 90
  c6217 : ¬ v 62 ∨ v 38 ∨ v 31 ∨ v 90
  c6220 : ¬ v 63 ∨ v 45 ∨ v 76 ∨ v 83 ∨ v 90
  c6221 : ¬ v 63 ∨ v 45 ∨ v 76 ∨ v 83 ∨ ¬ v 87
  c6222 : ¬ v 63 ∨ v 45 ∨ v 76 ∨ v 83
  c6225 : ¬ v 63 ∨ v 45 ∨ v 76 ∨ ¬ v 80
  c6226 : ¬ v 63 ∨ v 45 ∨ v 76 ∨ v 38 ∨ v 90
  c6228 : ¬ v 63 ∨ v 45 ∨ v 76 ∨ v 38
  c6231 : ¬ v 63 ∨ v 45 ∨ ¬ v 73 ∨ v 83
  c6238 : ¬ v 63 ∨ v 45 ∨ v 31 ∨ v 83 ∨ v 90
  c6239 : ¬ v 63 ∨ v 45 ∨ v 31 ∨ v 83 ∨ ¬ v 87
  c6240 : ¬ v 63 ∨ v 45 ∨ v 31 ∨ v 83
  c6243 : ¬ v 63 ∨ v 45 ∨ v 31 ∨ ¬ v 80
  c6248 : ¬ v 64 ∨ v 3 ∨ v 77 ∨ v 84 ∨ ¬ v 87
  c6249 : ¬ v 64 ∨ v 3 ∨ v 77 ∨ v 84 ∨ v 45
  c6253 : ¬ v 64 ∨ v 3 ∨ v 77 ∨ v 38 ∨ v 91
  c6255 : ¬ v 64 ∨ v 3 ∨ v 77 ∨ v 38 ∨ v 45
  c6256 : ¬ v 64 ∨ v 3 ∨ ¬ v 73 ∨ v 84 ∨ v 91
  c6265 : ¬ v 64 ∨ v 3 ∨ v 31 ∨ v 84 ∨ v 91
  c6267 : ¬ v 64 ∨ v 3 ∨ v 31 ∨ v 84 ∨ v 45
  c6271 : ¬ v 64 ∨ v 3 ∨ v 31 ∨ v 38 ∨ v 91
  c6280 : ¬ v 65 ∨ v 10 ∨ v 77 ∨ v 38 ∨ v 91
  c6306 : ¬ v 66 ∨ v 17 ∨ v 77 ∨ ¬ v 80 ∨ v 45
  c6309 : ¬ v 66 ∨ v 17 ∨ v 77 ∨ v 38 ∨ v 45
  c6312 : ¬ v 66 ∨ v 17 ∨ ¬ v 73 ∨ v 84 ∨ v 45
  c6319 : ¬ v 66 ∨ v 17 ∨ v 31 ∨ v 84 ∨ v 91
  c6321 : ¬ v 66 ∨ v 17 ∨ v 31 ∨ v 84 ∨ v 45
  c6329 : ¬ v 67 ∨ v 24 ∨ v 77 ∨ v 84 ∨ ¬ v 87
  c6357 : ¬ v 68 ∨ v 31 ∨ v 77 ∨ v 84 ∨ v 45
  c6361 : ¬ v 68 ∨ v 31 ∨ v 77 ∨ v 38 ∨ v 91
  c6373 : ¬ v 68 ∨ v 31 ∨ v 84 ∨ v 91
  c6374 : ¬ v 68 ∨ v 31 ∨ v 84 ∨ ¬ v 87
  c6375 : ¬ v 68 ∨ v 31 ∨ v 84 ∨ v 45
  c6376 : ¬ v 68 ∨ v 31 ∨ ¬ v 80 ∨ v 91
  c6378 : ¬ v 68 ∨ v 31 ∨ ¬ v 80 ∨ v 45
  c6379 : ¬ v 68 ∨ v 31 ∨ v 38 ∨ v 91
  c6381 : ¬ v 68 ∨ v 31 ∨ v 38 ∨ v 45
  c6388 : ¬ v 69 ∨ v 38 ∨ v 77 ∨ v 91
  c6389 : ¬ v 69 ∨ v 38 ∨ v 77 ∨ ¬ v 87
  c6390 : ¬ v 69 ∨ v 38 ∨ v 77 ∨ v 45
  c6397 : ¬ v 69 ∨ v 38 ∨ ¬ v 73 ∨ v 91
  c6399 : ¬ v 69 ∨ v 38 ∨ ¬ v 73 ∨ v 45
  c6406 : ¬ v 69 ∨ v 38 ∨ v 31 ∨ v 91
  c6408 : ¬ v 69 ∨ v 38 ∨ v 31 ∨ v 45
  c6411 : ¬ v 70 ∨ v 45 ∨ v 77 ∨ v 84
  c6414 : ¬ v 70 ∨ v 45 ∨ v 77 ∨ ¬ v 80
  c6417 : ¬ v 70 ∨ v 45 ∨ v 77 ∨ v 38
  c6420 : ¬ v 70 ∨ v 45 ∨ ¬ v 73 ∨ v 84
  c6429 : ¬ v 70 ∨ v 45 ∨ v 31 ∨ v 84
  c6436 : v 4 ∨ v 71 ∨ v 78 ∨ v 85
  c6437 : v 4 ∨ v 71 ∨ v 78 ∨ ¬ v 88
  c6438 : v 4 ∨ v 71 ∨ v 78 ∨ v 46
  c6439 : v 4 ∨ v 71 ∨ ¬ v 81 ∨ v 85
  c6440 : v 4 ∨ v 71 ∨ ¬ v 81 ∨ ¬ v 88
  c6441 : v 4 ∨ v 71 ∨ ¬ v 81 ∨ v 46
  c6442 : v 4 ∨ v 71 ∨ v 39 ∨ v 85
  c6443 : v 4 ∨ v 71 ∨ v 39 ∨ ¬ v 88
  c6444 : v 4 ∨ v 71 ∨ v 39 ∨ v 46
  c6445 : v 4 ∨ ¬ v 74 ∨ v 78 ∨ v 85
  c6446 : v 4 ∨ ¬ v 74 ∨ v 78 ∨ ¬ v 88
  c6447 : v 4 ∨ ¬ v 74 ∨ v 78 ∨ v 46
  c6448 : v 4 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 85
  c6449 : v 4 ∨ ¬ v 74 ∨ ¬ v 81 ∨ ¬ v 88

structure Input35 (v : Nat → Prop) : Prop where
  c6450 : v 4 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 46
  c6451 : v 4 ∨ ¬ v 74 ∨ v 39 ∨ v 85
  c6452 : v 4 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 88
  c6453 : v 4 ∨ ¬ v 74 ∨ v 39 ∨ v 46
  c6454 : v 4 ∨ v 32 ∨ v 78 ∨ v 85
  c6455 : v 4 ∨ v 32 ∨ v 78 ∨ ¬ v 88
  c6456 : v 4 ∨ v 32 ∨ v 78 ∨ v 46
  c6457 : v 4 ∨ v 32 ∨ ¬ v 81 ∨ v 85
  c6458 : v 4 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6459 : v 4 ∨ v 32 ∨ ¬ v 81 ∨ v 46
  c6460 : v 4 ∨ v 32 ∨ v 39 ∨ v 85
  c6461 : v 4 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c6462 : v 4 ∨ v 32 ∨ v 39 ∨ v 46
  c6464 : v 11 ∨ v 72 ∨ v 79 ∨ ¬ v 88
  c6467 : v 11 ∨ v 72 ∨ ¬ v 81 ∨ ¬ v 88
  c6469 : v 11 ∨ v 72 ∨ v 39 ∨ v 86
  c6470 : v 11 ∨ v 72 ∨ v 39 ∨ ¬ v 88
  c6471 : v 11 ∨ v 72 ∨ v 39 ∨ v 46
  c6476 : v 11 ∨ ¬ v 74 ∨ ¬ v 81 ∨ ¬ v 88
  c6481 : v 11 ∨ v 32 ∨ v 79 ∨ v 86
  c6482 : v 11 ∨ v 32 ∨ v 79 ∨ ¬ v 88
  c6483 : v 11 ∨ v 32 ∨ v 79 ∨ v 46
  c6485 : v 11 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6488 : v 11 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c6489 : v 11 ∨ v 32 ∨ v 39 ∨ v 46
  c6491 : v 18 ∨ v 73 ∨ v 80 ∨ ¬ v 88
  c6492 : v 18 ∨ v 73 ∨ v 80 ∨ v 46
  c6494 : v 18 ∨ v 73 ∨ ¬ v 81 ∨ ¬ v 88
  c6496 : v 18 ∨ v 73 ∨ v 39 ∨ v 87
  c6497 : v 18 ∨ v 73 ∨ v 39 ∨ ¬ v 88
  c6498 : v 18 ∨ v 73 ∨ v 39 ∨ v 46
  c6500 : v 18 ∨ ¬ v 74 ∨ v 80 ∨ ¬ v 88
  c6503 : v 18 ∨ ¬ v 74 ∨ ¬ v 81 ∨ ¬ v 88
  c6506 : v 18 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 88
  c6509 : v 18 ∨ v 32 ∨ v 80 ∨ ¬ v 88
  c6510 : v 18 ∨ v 32 ∨ v 80 ∨ v 46
  c6511 : v 18 ∨ v 32 ∨ ¬ v 81 ∨ v 87
  c6512 : v 18 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6515 : v 18 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c6518 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ v 82 ∨ ¬ v 88
  c6519 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ v 82 ∨ v 46
  c6520 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ ¬ v 81 ∨ v 89
  c6521 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ ¬ v 81 ∨ ¬ v 88
  c6522 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ ¬ v 81 ∨ v 46
  c6523 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ v 39 ∨ v 89
  c6525 : ¬ v 50 ∨ v 4 ∨ v 75 ∨ v 39 ∨ v 46
  c6526 : ¬ v 50 ∨ v 4 ∨ ¬ v 74 ∨ v 82 ∨ v 89
  c6527 : ¬ v 50 ∨ v 4 ∨ ¬ v 74 ∨ v 82 ∨ ¬ v 88
  c6528 : ¬ v 50 ∨ v 4 ∨ ¬ v 74 ∨ v 82 ∨ v 46
  c6529 : ¬ v 50 ∨ v 4 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 89
  c6532 : ¬ v 50 ∨ v 4 ∨ ¬ v 74 ∨ v 39 ∨ v 89
  c6535 : ¬ v 50 ∨ v 4 ∨ v 32 ∨ v 82 ∨ v 89
  c6536 : ¬ v 50 ∨ v 4 ∨ v 32 ∨ v 82 ∨ ¬ v 88
  c6537 : ¬ v 50 ∨ v 4 ∨ v 32 ∨ v 82 ∨ v 46
  c6538 : ¬ v 50 ∨ v 4 ∨ v 32 ∨ ¬ v 81 ∨ v 89
  c6541 : ¬ v 50 ∨ v 4 ∨ v 32 ∨ v 39 ∨ v 89
  c6562 : ¬ v 51 ∨ v 11 ∨ v 32 ∨ v 82 ∨ v 89
  c6564 : ¬ v 51 ∨ v 11 ∨ v 32 ∨ v 82 ∨ v 46
  c6595 : ¬ v 52 ∨ v 18 ∨ v 32 ∨ v 39 ∨ v 89
  c6599 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ v 82 ∨ ¬ v 88
  c6600 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ v 82 ∨ v 46
  c6601 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ ¬ v 81 ∨ v 89
  c6603 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ ¬ v 81 ∨ v 46
  c6604 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ v 39 ∨ v 89
  c6605 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ v 39 ∨ ¬ v 88
  c6606 : ¬ v 53 ∨ v 25 ∨ v 75 ∨ v 39 ∨ v 46
  c6608 : ¬ v 53 ∨ v 25 ∨ ¬ v 74 ∨ v 82 ∨ ¬ v 88
  c6609 : ¬ v 53 ∨ v 25 ∨ ¬ v 74 ∨ v 82 ∨ v 46
  c6613 : ¬ v 53 ∨ v 25 ∨ ¬ v 74 ∨ v 39 ∨ v 89
  c6616 : ¬ v 53 ∨ v 25 ∨ v 32 ∨ v 82 ∨ v 89
  c6617 : ¬ v 53 ∨ v 25 ∨ v 32 ∨ v 82 ∨ ¬ v 88
  c6622 : ¬ v 53 ∨ v 25 ∨ v 32 ∨ v 39 ∨ v 89
  c6624 : ¬ v 53 ∨ v 25 ∨ v 32 ∨ v 39 ∨ v 46
  c6625 : ¬ v 54 ∨ v 32 ∨ v 75 ∨ v 82 ∨ v 89
  c6627 : ¬ v 54 ∨ v 32 ∨ v 75 ∨ v 82 ∨ v 46
  c6628 : ¬ v 54 ∨ v 32 ∨ v 75 ∨ ¬ v 81 ∨ v 89
  c6631 : ¬ v 54 ∨ v 32 ∨ v 75 ∨ v 39 ∨ v 89
  c6637 : ¬ v 54 ∨ v 32 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 89
  c6643 : ¬ v 54 ∨ v 32 ∨ v 82 ∨ v 89
  c6644 : ¬ v 54 ∨ v 32 ∨ v 82 ∨ ¬ v 88

structure Input36 (v : Nat → Prop) : Prop where
  c6645 : ¬ v 54 ∨ v 32 ∨ v 82 ∨ v 46
  c6646 : ¬ v 54 ∨ v 32 ∨ ¬ v 81 ∨ v 89
  c6647 : ¬ v 54 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6649 : ¬ v 54 ∨ v 32 ∨ v 39 ∨ v 89
  c6650 : ¬ v 54 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c6651 : ¬ v 54 ∨ v 32 ∨ v 39 ∨ v 46
  c6652 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ v 82 ∨ v 89
  c6654 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ v 82 ∨ v 46
  c6655 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ ¬ v 81 ∨ v 89
  c6656 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ ¬ v 81 ∨ ¬ v 88
  c6657 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ ¬ v 81 ∨ v 46
  c6658 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ v 89
  c6659 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ ¬ v 88
  c6660 : ¬ v 55 ∨ v 39 ∨ v 75 ∨ v 46
  c6665 : ¬ v 55 ∨ v 39 ∨ ¬ v 74 ∨ ¬ v 81 ∨ ¬ v 88
  c6667 : ¬ v 55 ∨ v 39 ∨ ¬ v 74 ∨ v 89
  c6668 : ¬ v 55 ∨ v 39 ∨ ¬ v 74 ∨ ¬ v 88
  c6669 : ¬ v 55 ∨ v 39 ∨ ¬ v 74 ∨ v 46
  c6670 : ¬ v 55 ∨ v 39 ∨ v 32 ∨ v 82 ∨ v 89
  c6673 : ¬ v 55 ∨ v 39 ∨ v 32 ∨ ¬ v 81 ∨ v 89
  c6674 : ¬ v 55 ∨ v 39 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6676 : ¬ v 55 ∨ v 39 ∨ v 32 ∨ v 89
  c6677 : ¬ v 55 ∨ v 39 ∨ v 32 ∨ ¬ v 88
  c6678 : ¬ v 55 ∨ v 39 ∨ v 32 ∨ v 46
  c6679 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ v 82 ∨ v 89
  c6680 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ v 82 ∨ ¬ v 88
  c6681 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ v 82
  c6682 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ ¬ v 81 ∨ v 89
  c6683 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ ¬ v 81 ∨ ¬ v 88
  c6684 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ ¬ v 81
  c6685 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ v 39 ∨ v 89
  c6686 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ v 39 ∨ ¬ v 88
  c6687 : ¬ v 56 ∨ v 46 ∨ v 75 ∨ v 39
  c6689 : ¬ v 56 ∨ v 46 ∨ ¬ v 74 ∨ v 82 ∨ ¬ v 88
  c6690 : ¬ v 56 ∨ v 46 ∨ ¬ v 74 ∨ v 82
  c6691 : ¬ v 56 ∨ v 46 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 89
  c6695 : ¬ v 56 ∨ v 46 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 88
  c6697 : ¬ v 56 ∨ v 46 ∨ v 32 ∨ v 82 ∨ v 89
  c6698 : ¬ v 56 ∨ v 46 ∨ v 32 ∨ v 82 ∨ ¬ v 88
  c6699 : ¬ v 56 ∨ v 46 ∨ v 32 ∨ v 82
  c6700 : ¬ v 56 ∨ v 46 ∨ v 32 ∨ ¬ v 81 ∨ v 89
  c6705 : ¬ v 56 ∨ v 46 ∨ v 32 ∨ v 39
  c6707 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ v 83 ∨ ¬ v 88
  c6708 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ v 83 ∨ v 46
  c6709 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ ¬ v 81 ∨ v 90
  c6710 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ ¬ v 81 ∨ ¬ v 88
  c6711 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ ¬ v 81 ∨ v 46
  c6712 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ v 39 ∨ v 90
  c6713 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ v 39 ∨ ¬ v 88
  c6714 : ¬ v 57 ∨ v 4 ∨ v 76 ∨ v 39 ∨ v 46
  c6715 : ¬ v 57 ∨ v 4 ∨ ¬ v 74 ∨ v 83 ∨ v 90
  c6716 : ¬ v 57 ∨ v 4 ∨ ¬ v 74 ∨ v 83 ∨ ¬ v 88
  c6718 : ¬ v 57 ∨ v 4 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 90
  c6721 : ¬ v 57 ∨ v 4 ∨ ¬ v 74 ∨ v 39 ∨ v 90
  c6724 : ¬ v 57 ∨ v 4 ∨ v 32 ∨ v 83 ∨ v 90
  c6726 : ¬ v 57 ∨ v 4 ∨ v 32 ∨ v 83 ∨ v 46
  c6727 : ¬ v 57 ∨ v 4 ∨ v 32 ∨ ¬ v 81 ∨ v 90
  c6730 : ¬ v 57 ∨ v 4 ∨ v 32 ∨ v 39 ∨ v 90
  c6779 : ¬ v 59 ∨ v 18 ∨ v 32 ∨ v 83 ∨ ¬ v 88
  c6787 : ¬ v 60 ∨ v 25 ∨ v 76 ∨ v 83 ∨ v 90
  c6788 : ¬ v 60 ∨ v 25 ∨ v 76 ∨ v 83 ∨ ¬ v 88
  c6789 : ¬ v 60 ∨ v 25 ∨ v 76 ∨ v 83 ∨ v 46
  c6790 : ¬ v 60 ∨ v 25 ∨ v 76 ∨ ¬ v 81 ∨ v 90
  c6791 : ¬ v 60 ∨ v 25 ∨ v 76 ∨ ¬ v 81 ∨ ¬ v 88
  c6794 : ¬ v 60 ∨ v 25 ∨ v 76 ∨ v 39 ∨ ¬ v 88
  c6799 : ¬ v 60 ∨ v 25 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 90
  c6805 : ¬ v 60 ∨ v 25 ∨ v 32 ∨ v 83 ∨ v 90
  c6807 : ¬ v 60 ∨ v 25 ∨ v 32 ∨ v 83 ∨ v 46
  c6811 : ¬ v 60 ∨ v 25 ∨ v 32 ∨ v 39 ∨ v 90
  c6813 : ¬ v 60 ∨ v 25 ∨ v 32 ∨ v 39 ∨ v 46
  c6814 : ¬ v 61 ∨ v 32 ∨ v 76 ∨ v 83 ∨ v 90
  c6815 : ¬ v 61 ∨ v 32 ∨ v 76 ∨ v 83 ∨ ¬ v 88
  c6816 : ¬ v 61 ∨ v 32 ∨ v 76 ∨ v 83 ∨ v 46
  c6820 : ¬ v 61 ∨ v 32 ∨ v 76 ∨ v 39 ∨ v 90
  c6821 : ¬ v 61 ∨ v 32 ∨ v 76 ∨ v 39 ∨ ¬ v 88
  c6822 : ¬ v 61 ∨ v 32 ∨ v 76 ∨ v 39 ∨ v 46
  c6829 : ¬ v 61 ∨ v 32 ∨ ¬ v 74 ∨ v 39 ∨ v 90
  c6832 : ¬ v 61 ∨ v 32 ∨ v 83 ∨ v 90
  c6833 : ¬ v 61 ∨ v 32 ∨ v 83 ∨ ¬ v 88
  c6834 : ¬ v 61 ∨ v 32 ∨ v 83 ∨ v 46

structure Input37 (v : Nat → Prop) : Prop where
  c6835 : ¬ v 61 ∨ v 32 ∨ ¬ v 81 ∨ v 90
  c6836 : ¬ v 61 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6838 : ¬ v 61 ∨ v 32 ∨ v 39 ∨ v 90
  c6839 : ¬ v 61 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c6840 : ¬ v 61 ∨ v 32 ∨ v 39 ∨ v 46
  c6841 : ¬ v 62 ∨ v 39 ∨ v 76 ∨ v 83 ∨ v 90
  c6843 : ¬ v 62 ∨ v 39 ∨ v 76 ∨ v 83 ∨ v 46
  c6844 : ¬ v 62 ∨ v 39 ∨ v 76 ∨ ¬ v 81 ∨ v 90
  c6847 : ¬ v 62 ∨ v 39 ∨ v 76 ∨ v 90
  c6848 : ¬ v 62 ∨ v 39 ∨ v 76 ∨ ¬ v 88
  c6849 : ¬ v 62 ∨ v 39 ∨ v 76 ∨ v 46
  c6854 : ¬ v 62 ∨ v 39 ∨ ¬ v 74 ∨ ¬ v 81 ∨ ¬ v 88
  c6856 : ¬ v 62 ∨ v 39 ∨ ¬ v 74 ∨ v 90
  c6857 : ¬ v 62 ∨ v 39 ∨ ¬ v 74 ∨ ¬ v 88
  c6859 : ¬ v 62 ∨ v 39 ∨ v 32 ∨ v 83 ∨ v 90
  c6861 : ¬ v 62 ∨ v 39 ∨ v 32 ∨ v 83 ∨ v 46
  c6862 : ¬ v 62 ∨ v 39 ∨ v 32 ∨ ¬ v 81 ∨ v 90
  c6865 : ¬ v 62 ∨ v 39 ∨ v 32 ∨ v 90
  c6866 : ¬ v 62 ∨ v 39 ∨ v 32 ∨ ¬ v 88
  c6867 : ¬ v 62 ∨ v 39 ∨ v 32 ∨ v 46
  c6868 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ v 83 ∨ v 90
  c6869 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ v 83 ∨ ¬ v 88
  c6870 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ v 83
  c6872 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ ¬ v 81 ∨ ¬ v 88
  c6873 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ ¬ v 81
  c6874 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ v 39 ∨ v 90
  c6875 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ v 39 ∨ ¬ v 88
  c6876 : ¬ v 63 ∨ v 46 ∨ v 76 ∨ v 39
  c6878 : ¬ v 63 ∨ v 46 ∨ ¬ v 74 ∨ v 83 ∨ ¬ v 88
  c6879 : ¬ v 63 ∨ v 46 ∨ ¬ v 74 ∨ v 83
  c6886 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ v 83 ∨ v 90
  c6887 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ v 83 ∨ ¬ v 88
  c6888 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ v 83
  c6890 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c6891 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ ¬ v 81
  c6893 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c6894 : ¬ v 63 ∨ v 46 ∨ v 32 ∨ v 39
  c6896 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ v 84 ∨ ¬ v 88
  c6897 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ v 84 ∨ v 46
  c6898 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ ¬ v 81 ∨ v 91
  c6899 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ ¬ v 81 ∨ ¬ v 88
  c6900 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ ¬ v 81 ∨ v 46
  c6901 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ v 39 ∨ v 91
  c6903 : ¬ v 64 ∨ v 4 ∨ v 77 ∨ v 39 ∨ v 46
  c6904 : ¬ v 64 ∨ v 4 ∨ ¬ v 74 ∨ v 84 ∨ v 91
  c6905 : ¬ v 64 ∨ v 4 ∨ ¬ v 74 ∨ v 84 ∨ ¬ v 88
  c6906 : ¬ v 64 ∨ v 4 ∨ ¬ v 74 ∨ v 84 ∨ v 46
  c6907 : ¬ v 64 ∨ v 4 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 91
  c6910 : ¬ v 64 ∨ v 4 ∨ ¬ v 74 ∨ v 39 ∨ v 91
  c6913 : ¬ v 64 ∨ v 4 ∨ v 32 ∨ v 84 ∨ v 91
  c6914 : ¬ v 64 ∨ v 4 ∨ v 32 ∨ v 84 ∨ ¬ v 88
  c6915 : ¬ v 64 ∨ v 4 ∨ v 32 ∨ v 84 ∨ v 46
  c6916 : ¬ v 64 ∨ v 4 ∨ v 32 ∨ ¬ v 81 ∨ v 91
  c6955 : ¬ v 66 ∨ v 18 ∨ v 77 ∨ v 39 ∨ v 91
  c6976 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ v 84 ∨ v 91
  c6977 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ v 84 ∨ ¬ v 88
  c6978 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ v 84 ∨ v 46
  c6981 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ ¬ v 81 ∨ v 46
  c6982 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ v 39 ∨ v 91
  c6983 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ v 39 ∨ ¬ v 88
  c6984 : ¬ v 67 ∨ v 25 ∨ v 77 ∨ v 39 ∨ v 46
  c6986 : ¬ v 67 ∨ v 25 ∨ ¬ v 74 ∨ v 84 ∨ ¬ v 88
  c6995 : ¬ v 67 ∨ v 25 ∨ v 32 ∨ v 84 ∨ ¬ v 88
  c6996 : ¬ v 67 ∨ v 25 ∨ v 32 ∨ v 84 ∨ v 46
  c7002 : ¬ v 67 ∨ v 25 ∨ v 32 ∨ v 39 ∨ v 46
  c7003 : ¬ v 68 ∨ v 32 ∨ v 77 ∨ v 84 ∨ v 91
  c7005 : ¬ v 68 ∨ v 32 ∨ v 77 ∨ v 84 ∨ v 46
  c7006 : ¬ v 68 ∨ v 32 ∨ v 77 ∨ ¬ v 81 ∨ v 91
  c7010 : ¬ v 68 ∨ v 32 ∨ v 77 ∨ v 39 ∨ ¬ v 88
  c7012 : ¬ v 68 ∨ v 32 ∨ ¬ v 74 ∨ v 84 ∨ v 91
  c7013 : ¬ v 68 ∨ v 32 ∨ ¬ v 74 ∨ v 84 ∨ ¬ v 88
  c7017 : ¬ v 68 ∨ v 32 ∨ ¬ v 74 ∨ ¬ v 81 ∨ v 46
  c7021 : ¬ v 68 ∨ v 32 ∨ v 84 ∨ v 91
  c7022 : ¬ v 68 ∨ v 32 ∨ v 84 ∨ ¬ v 88
  c7023 : ¬ v 68 ∨ v 32 ∨ v 84 ∨ v 46
  c7025 : ¬ v 68 ∨ v 32 ∨ ¬ v 81 ∨ ¬ v 88
  c7027 : ¬ v 68 ∨ v 32 ∨ v 39 ∨ v 91
  c7028 : ¬ v 68 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c7029 : ¬ v 68 ∨ v 32 ∨ v 39 ∨ v 46
  c7032 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ v 84 ∨ v 46

structure Input38 (v : Nat → Prop) : Prop where
  c7033 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ ¬ v 81 ∨ v 91
  c7034 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ ¬ v 81 ∨ ¬ v 88
  c7035 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ ¬ v 81 ∨ v 46
  c7036 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ v 91
  c7037 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ ¬ v 88
  c7038 : ¬ v 69 ∨ v 39 ∨ v 77 ∨ v 46
  c7040 : ¬ v 69 ∨ v 39 ∨ ¬ v 74 ∨ v 84 ∨ ¬ v 88
  c7045 : ¬ v 69 ∨ v 39 ∨ ¬ v 74 ∨ v 91
  c7046 : ¬ v 69 ∨ v 39 ∨ ¬ v 74 ∨ ¬ v 88
  c7054 : ¬ v 69 ∨ v 39 ∨ v 32 ∨ v 91
  c7055 : ¬ v 69 ∨ v 39 ∨ v 32 ∨ ¬ v 88
  c7056 : ¬ v 69 ∨ v 39 ∨ v 32 ∨ v 46
  c7057 : ¬ v 70 ∨ v 46 ∨ v 77 ∨ v 84 ∨ v 91
  c7058 : ¬ v 70 ∨ v 46 ∨ v 77 ∨ v 84 ∨ ¬ v 88
  c7059 : ¬ v 70 ∨ v 46 ∨ v 77 ∨ v 84
  c7062 : ¬ v 70 ∨ v 46 ∨ v 77 ∨ ¬ v 81
  c7064 : ¬ v 70 ∨ v 46 ∨ v 77 ∨ v 39 ∨ ¬ v 88
  c7065 : ¬ v 70 ∨ v 46 ∨ v 77 ∨ v 39
  c7067 : ¬ v 70 ∨ v 46 ∨ ¬ v 74 ∨ v 84 ∨ ¬ v 88
  c7068 : ¬ v 70 ∨ v 46 ∨ ¬ v 74 ∨ v 84
  c7071 : ¬ v 70 ∨ v 46 ∨ ¬ v 74 ∨ ¬ v 81
  c7073 : ¬ v 70 ∨ v 46 ∨ ¬ v 74 ∨ v 39 ∨ ¬ v 88
  c7074 : ¬ v 70 ∨ v 46 ∨ ¬ v 74 ∨ v 39
  c7076 : ¬ v 70 ∨ v 46 ∨ v 32 ∨ v 84 ∨ ¬ v 88
  c7077 : ¬ v 70 ∨ v 46 ∨ v 32 ∨ v 84
  c7080 : ¬ v 70 ∨ v 46 ∨ v 32 ∨ ¬ v 81
  c7081 : ¬ v 70 ∨ v 46 ∨ v 32 ∨ v 39 ∨ v 91
  c7082 : ¬ v 70 ∨ v 46 ∨ v 32 ∨ v 39 ∨ ¬ v 88
  c7083 : ¬ v 70 ∨ v 46 ∨ v 32 ∨ v 39
  c7084 : v 5 ∨ v 71 ∨ v 78 ∨ v 85
  c7085 : v 5 ∨ v 71 ∨ v 78 ∨ ¬ v 89
  c7086 : v 5 ∨ v 71 ∨ v 78 ∨ v 47
  c7087 : v 5 ∨ v 71 ∨ ¬ v 82 ∨ v 85
  c7088 : v 5 ∨ v 71 ∨ ¬ v 82 ∨ ¬ v 89
  c7089 : v 5 ∨ v 71 ∨ ¬ v 82 ∨ v 47
  c7090 : v 5 ∨ v 71 ∨ v 40 ∨ v 85
  c7091 : v 5 ∨ v 71 ∨ v 40 ∨ ¬ v 89
  c7092 : v 5 ∨ v 71 ∨ v 40 ∨ v 47
  c7093 : v 5 ∨ ¬ v 75 ∨ v 78 ∨ v 85
  c7094 : v 5 ∨ ¬ v 75 ∨ v 78 ∨ ¬ v 89
  c7095 : v 5 ∨ ¬ v 75 ∨ v 78 ∨ v 47
  c7096 : v 5 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 85
  c7097 : v 5 ∨ ¬ v 75 ∨ ¬ v 82 ∨ ¬ v 89
  c7098 : v 5 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7099 : v 5 ∨ ¬ v 75 ∨ v 40 ∨ v 85
  c7100 : v 5 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7101 : v 5 ∨ ¬ v 75 ∨ v 40 ∨ v 47
  c7102 : v 5 ∨ v 33 ∨ v 78 ∨ v 85
  c7103 : v 5 ∨ v 33 ∨ v 78 ∨ ¬ v 89
  c7104 : v 5 ∨ v 33 ∨ v 78 ∨ v 47
  c7105 : v 5 ∨ v 33 ∨ ¬ v 82 ∨ v 85
  c7106 : v 5 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7107 : v 5 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7108 : v 5 ∨ v 33 ∨ v 40 ∨ v 85
  c7109 : v 5 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7110 : v 5 ∨ v 33 ∨ v 40 ∨ v 47
  c7114 : v 12 ∨ v 72 ∨ ¬ v 82 ∨ v 86
  c7117 : v 12 ∨ v 72 ∨ v 40 ∨ v 86
  c7119 : v 12 ∨ v 72 ∨ v 40 ∨ v 47
  c7120 : v 12 ∨ ¬ v 75 ∨ v 79 ∨ v 86
  c7121 : v 12 ∨ ¬ v 75 ∨ v 79 ∨ ¬ v 89
  c7124 : v 12 ∨ ¬ v 75 ∨ ¬ v 82 ∨ ¬ v 89
  c7125 : v 12 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7126 : v 12 ∨ ¬ v 75 ∨ v 40 ∨ v 86
  c7127 : v 12 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7128 : v 12 ∨ ¬ v 75 ∨ v 40 ∨ v 47
  c7129 : v 12 ∨ v 33 ∨ v 79 ∨ v 86
  c7130 : v 12 ∨ v 33 ∨ v 79 ∨ ¬ v 89
  c7131 : v 12 ∨ v 33 ∨ v 79 ∨ v 47
  c7132 : v 12 ∨ v 33 ∨ ¬ v 82 ∨ v 86
  c7133 : v 12 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7134 : v 12 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7135 : v 12 ∨ v 33 ∨ v 40 ∨ v 86
  c7136 : v 12 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7138 : v 19 ∨ v 73 ∨ v 80 ∨ v 87
  c7139 : v 19 ∨ v 73 ∨ v 80 ∨ ¬ v 89
  c7140 : v 19 ∨ v 73 ∨ v 80 ∨ v 47
  c7142 : v 19 ∨ v 73 ∨ ¬ v 82 ∨ ¬ v 89
  c7143 : v 19 ∨ v 73 ∨ ¬ v 82 ∨ v 47
  c7145 : v 19 ∨ v 73 ∨ v 40 ∨ ¬ v 89

structure Input39 (v : Nat → Prop) : Prop where
  c7146 : v 19 ∨ v 73 ∨ v 40 ∨ v 47
  c7147 : v 19 ∨ ¬ v 75 ∨ v 80 ∨ v 87
  c7150 : v 19 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 87
  c7151 : v 19 ∨ ¬ v 75 ∨ ¬ v 82 ∨ ¬ v 89
  c7152 : v 19 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7154 : v 19 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7155 : v 19 ∨ ¬ v 75 ∨ v 40 ∨ v 47
  c7157 : v 19 ∨ v 33 ∨ v 80 ∨ ¬ v 89
  c7158 : v 19 ∨ v 33 ∨ v 80 ∨ v 47
  c7159 : v 19 ∨ v 33 ∨ ¬ v 82 ∨ v 87
  c7160 : v 19 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7161 : v 19 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7162 : v 19 ∨ v 33 ∨ v 40 ∨ v 87
  c7163 : v 19 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7164 : v 19 ∨ v 33 ∨ v 40 ∨ v 47
  c7165 : v 26 ∨ v 74 ∨ v 81 ∨ v 88
  c7166 : v 26 ∨ v 74 ∨ v 81 ∨ ¬ v 89
  c7167 : v 26 ∨ v 74 ∨ v 81 ∨ v 47
  c7168 : v 26 ∨ v 74 ∨ ¬ v 82 ∨ v 88
  c7170 : v 26 ∨ v 74 ∨ ¬ v 82 ∨ v 47
  c7171 : v 26 ∨ v 74 ∨ v 40 ∨ v 88
  c7172 : v 26 ∨ v 74 ∨ v 40 ∨ ¬ v 89
  c7173 : v 26 ∨ v 74 ∨ v 40 ∨ v 47
  c7174 : v 26 ∨ ¬ v 75 ∨ v 81 ∨ v 88
  c7175 : v 26 ∨ ¬ v 75 ∨ v 81 ∨ ¬ v 89
  c7176 : v 26 ∨ ¬ v 75 ∨ v 81 ∨ v 47
  c7177 : v 26 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 88
  c7178 : v 26 ∨ ¬ v 75 ∨ ¬ v 82 ∨ ¬ v 89
  c7179 : v 26 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7180 : v 26 ∨ ¬ v 75 ∨ v 40 ∨ v 88
  c7181 : v 26 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7182 : v 26 ∨ ¬ v 75 ∨ v 40 ∨ v 47
  c7183 : v 26 ∨ v 33 ∨ v 81 ∨ v 88
  c7184 : v 26 ∨ v 33 ∨ v 81 ∨ ¬ v 89
  c7185 : v 26 ∨ v 33 ∨ v 81 ∨ v 47
  c7186 : v 26 ∨ v 33 ∨ ¬ v 82 ∨ v 88
  c7187 : v 26 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7188 : v 26 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7189 : v 26 ∨ v 33 ∨ v 40 ∨ v 88
  c7190 : v 26 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7191 : v 26 ∨ v 33 ∨ v 40 ∨ v 47
  c7192 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ v 83 ∨ v 90
  c7193 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ v 83 ∨ ¬ v 89
  c7194 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ v 83 ∨ v 47
  c7195 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ ¬ v 82 ∨ v 90
  c7196 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ ¬ v 82 ∨ ¬ v 89
  c7197 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ ¬ v 82 ∨ v 47
  c7198 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ v 40 ∨ v 90
  c7199 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ v 40 ∨ ¬ v 89
  c7200 : ¬ v 57 ∨ v 5 ∨ v 76 ∨ v 40 ∨ v 47
  c7201 : ¬ v 57 ∨ v 5 ∨ ¬ v 75 ∨ v 83 ∨ v 90
  c7202 : ¬ v 57 ∨ v 5 ∨ ¬ v 75 ∨ v 83 ∨ ¬ v 89
  c7203 : ¬ v 57 ∨ v 5 ∨ ¬ v 75 ∨ v 83 ∨ v 47
  c7204 : ¬ v 57 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 90
  c7207 : ¬ v 57 ∨ v 5 ∨ ¬ v 75 ∨ v 40 ∨ v 90
  c7210 : ¬ v 57 ∨ v 5 ∨ v 33 ∨ v 83 ∨ v 90
  c7211 : ¬ v 57 ∨ v 5 ∨ v 33 ∨ v 83 ∨ ¬ v 89
  c7212 : ¬ v 57 ∨ v 5 ∨ v 33 ∨ v 83 ∨ v 47
  c7213 : ¬ v 57 ∨ v 5 ∨ v 33 ∨ ¬ v 82 ∨ v 90
  c7215 : ¬ v 57 ∨ v 5 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7216 : ¬ v 57 ∨ v 5 ∨ v 33 ∨ v 40 ∨ v 90
  c7225 : ¬ v 58 ∨ v 12 ∨ v 76 ∨ v 40 ∨ v 90
  c7228 : ¬ v 58 ∨ v 12 ∨ ¬ v 75 ∨ v 83 ∨ v 90
  c7248 : ¬ v 59 ∨ v 19 ∨ v 76 ∨ v 83 ∨ v 47
  c7251 : ¬ v 59 ∨ v 19 ∨ v 76 ∨ ¬ v 82 ∨ v 47
  c7253 : ¬ v 59 ∨ v 19 ∨ v 76 ∨ v 40 ∨ ¬ v 89
  c7257 : ¬ v 59 ∨ v 19 ∨ ¬ v 75 ∨ v 83 ∨ v 47
  c7265 : ¬ v 59 ∨ v 19 ∨ v 33 ∨ v 83 ∨ ¬ v 89
  c7267 : ¬ v 59 ∨ v 19 ∨ v 33 ∨ ¬ v 82 ∨ v 90
  c7275 : ¬ v 60 ∨ v 26 ∨ v 76 ∨ v 83 ∨ v 47
  c7277 : ¬ v 60 ∨ v 26 ∨ v 76 ∨ ¬ v 82 ∨ ¬ v 89
  c7278 : ¬ v 60 ∨ v 26 ∨ v 76 ∨ ¬ v 82 ∨ v 47
  c7279 : ¬ v 60 ∨ v 26 ∨ v 76 ∨ v 40 ∨ v 90
  c7280 : ¬ v 60 ∨ v 26 ∨ v 76 ∨ v 40 ∨ ¬ v 89
  c7281 : ¬ v 60 ∨ v 26 ∨ v 76 ∨ v 40 ∨ v 47
  c7282 : ¬ v 60 ∨ v 26 ∨ ¬ v 75 ∨ v 83 ∨ v 90
  c7284 : ¬ v 60 ∨ v 26 ∨ ¬ v 75 ∨ v 83 ∨ v 47
  c7288 : ¬ v 60 ∨ v 26 ∨ ¬ v 75 ∨ v 40 ∨ v 90
  c7291 : ¬ v 60 ∨ v 26 ∨ v 33 ∨ v 83 ∨ v 90
  c7292 : ¬ v 60 ∨ v 26 ∨ v 33 ∨ v 83 ∨ ¬ v 89

structure Input40 (v : Nat → Prop) : Prop where
  c7293 : ¬ v 60 ∨ v 26 ∨ v 33 ∨ v 83 ∨ v 47
  c7294 : ¬ v 60 ∨ v 26 ∨ v 33 ∨ ¬ v 82 ∨ v 90
  c7297 : ¬ v 60 ∨ v 26 ∨ v 33 ∨ v 40 ∨ v 90
  c7301 : ¬ v 61 ∨ v 33 ∨ v 76 ∨ v 83 ∨ ¬ v 89
  c7303 : ¬ v 61 ∨ v 33 ∨ v 76 ∨ ¬ v 82 ∨ v 90
  c7306 : ¬ v 61 ∨ v 33 ∨ v 76 ∨ v 40 ∨ v 90
  c7309 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ v 83 ∨ v 90
  c7310 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ v 83 ∨ ¬ v 89
  c7311 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ v 83 ∨ v 47
  c7312 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 90
  c7313 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ ¬ v 82 ∨ ¬ v 89
  c7314 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7315 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ v 40 ∨ v 90
  c7316 : ¬ v 61 ∨ v 33 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7318 : ¬ v 61 ∨ v 33 ∨ v 83 ∨ v 90
  c7319 : ¬ v 61 ∨ v 33 ∨ v 83 ∨ ¬ v 89
  c7320 : ¬ v 61 ∨ v 33 ∨ v 83 ∨ v 47
  c7321 : ¬ v 61 ∨ v 33 ∨ ¬ v 82 ∨ v 90
  c7322 : ¬ v 61 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7323 : ¬ v 61 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7324 : ¬ v 61 ∨ v 33 ∨ v 40 ∨ v 90
  c7325 : ¬ v 61 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7326 : ¬ v 61 ∨ v 33 ∨ v 40 ∨ v 47
  c7327 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ v 83 ∨ v 90
  c7329 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ v 83 ∨ v 47
  c7330 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ ¬ v 82 ∨ v 90
  c7331 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ ¬ v 82 ∨ ¬ v 89
  c7332 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ ¬ v 82 ∨ v 47
  c7333 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ v 90
  c7334 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ ¬ v 89
  c7335 : ¬ v 62 ∨ v 40 ∨ v 76 ∨ v 47
  c7337 : ¬ v 62 ∨ v 40 ∨ ¬ v 75 ∨ v 83 ∨ ¬ v 89
  c7339 : ¬ v 62 ∨ v 40 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 90
  c7341 : ¬ v 62 ∨ v 40 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7342 : ¬ v 62 ∨ v 40 ∨ ¬ v 75 ∨ v 90
  c7343 : ¬ v 62 ∨ v 40 ∨ ¬ v 75 ∨ ¬ v 89
  c7344 : ¬ v 62 ∨ v 40 ∨ ¬ v 75 ∨ v 47
  c7345 : ¬ v 62 ∨ v 40 ∨ v 33 ∨ v 83 ∨ v 90
  c7348 : ¬ v 62 ∨ v 40 ∨ v 33 ∨ ¬ v 82 ∨ v 90
  c7349 : ¬ v 62 ∨ v 40 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7351 : ¬ v 62 ∨ v 40 ∨ v 33 ∨ v 90
  c7352 : ¬ v 62 ∨ v 40 ∨ v 33 ∨ ¬ v 89
  c7353 : ¬ v 62 ∨ v 40 ∨ v 33 ∨ v 47
  c7354 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ v 83 ∨ v 90
  c7355 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ v 83 ∨ ¬ v 89
  c7356 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ v 83
  c7358 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ ¬ v 82 ∨ ¬ v 89
  c7359 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ ¬ v 82
  c7361 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ v 40 ∨ ¬ v 89
  c7362 : ¬ v 63 ∨ v 47 ∨ v 76 ∨ v 40
  c7364 : ¬ v 63 ∨ v 47 ∨ ¬ v 75 ∨ v 83 ∨ ¬ v 89
  c7365 : ¬ v 63 ∨ v 47 ∨ ¬ v 75 ∨ v 83
  c7366 : ¬ v 63 ∨ v 47 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 90
  c7368 : ¬ v 63 ∨ v 47 ∨ ¬ v 75 ∨ ¬ v 82
  c7370 : ¬ v 63 ∨ v 47 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7371 : ¬ v 63 ∨ v 47 ∨ ¬ v 75 ∨ v 40
  c7372 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ v 83 ∨ v 90
  c7373 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ v 83 ∨ ¬ v 89
  c7374 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ v 83
  c7376 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7377 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ ¬ v 82
  c7378 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ v 40 ∨ v 90
  c7380 : ¬ v 63 ∨ v 47 ∨ v 33 ∨ v 40
  c7381 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 84 ∨ v 91
  c7382 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 84 ∨ ¬ v 89
  c7383 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 84 ∨ v 47
  c7384 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ ¬ v 82 ∨ v 91
  c7385 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ ¬ v 82 ∨ ¬ v 89
  c7386 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ ¬ v 82 ∨ v 47
  c7387 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 40 ∨ v 91
  c7388 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 40 ∨ ¬ v 89
  c7389 : ¬ v 64 ∨ v 5 ∨ v 77 ∨ v 40 ∨ v 47
  c7390 : ¬ v 64 ∨ v 5 ∨ ¬ v 75 ∨ v 84 ∨ v 91
  c7391 : ¬ v 64 ∨ v 5 ∨ ¬ v 75 ∨ v 84 ∨ ¬ v 89
  c7392 : ¬ v 64 ∨ v 5 ∨ ¬ v 75 ∨ v 84 ∨ v 47
  c7393 : ¬ v 64 ∨ v 5 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 91
  c7396 : ¬ v 64 ∨ v 5 ∨ ¬ v 75 ∨ v 40 ∨ v 91
  c7399 : ¬ v 64 ∨ v 5 ∨ v 33 ∨ v 84 ∨ v 91
  c7400 : ¬ v 64 ∨ v 5 ∨ v 33 ∨ v 84 ∨ ¬ v 89
  c7401 : ¬ v 64 ∨ v 5 ∨ v 33 ∨ v 84 ∨ v 47

structure Input41 (v : Nat → Prop) : Prop where
  c7402 : ¬ v 64 ∨ v 5 ∨ v 33 ∨ ¬ v 82 ∨ v 91
  c7405 : ¬ v 64 ∨ v 5 ∨ v 33 ∨ v 40 ∨ v 91
  c7406 : ¬ v 64 ∨ v 5 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7423 : ¬ v 65 ∨ v 12 ∨ ¬ v 75 ∨ v 40 ∨ v 91
  c7426 : ¬ v 65 ∨ v 12 ∨ v 33 ∨ v 84 ∨ v 91
  c7427 : ¬ v 65 ∨ v 12 ∨ v 33 ∨ v 84 ∨ ¬ v 89
  c7438 : ¬ v 66 ∨ v 19 ∨ v 77 ∨ ¬ v 82 ∨ v 91
  c7440 : ¬ v 66 ∨ v 19 ∨ v 77 ∨ ¬ v 82 ∨ v 47
  c7444 : ¬ v 66 ∨ v 19 ∨ ¬ v 75 ∨ v 84 ∨ v 91
  c7453 : ¬ v 66 ∨ v 19 ∨ v 33 ∨ v 84 ∨ v 91
  c7456 : ¬ v 66 ∨ v 19 ∨ v 33 ∨ ¬ v 82 ∨ v 91
  c7459 : ¬ v 66 ∨ v 19 ∨ v 33 ∨ v 40 ∨ v 91
  c7462 : ¬ v 67 ∨ v 26 ∨ v 77 ∨ v 84 ∨ v 91
  c7464 : ¬ v 67 ∨ v 26 ∨ v 77 ∨ v 84 ∨ v 47
  c7465 : ¬ v 67 ∨ v 26 ∨ v 77 ∨ ¬ v 82 ∨ v 91
  c7468 : ¬ v 67 ∨ v 26 ∨ v 77 ∨ v 40 ∨ v 91
  c7469 : ¬ v 67 ∨ v 26 ∨ v 77 ∨ v 40 ∨ ¬ v 89
  c7470 : ¬ v 67 ∨ v 26 ∨ v 77 ∨ v 40 ∨ v 47
  c7471 : ¬ v 67 ∨ v 26 ∨ ¬ v 75 ∨ v 84 ∨ v 91
  c7473 : ¬ v 67 ∨ v 26 ∨ ¬ v 75 ∨ v 84 ∨ v 47
  c7474 : ¬ v 67 ∨ v 26 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 91
  c7476 : ¬ v 67 ∨ v 26 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7480 : ¬ v 67 ∨ v 26 ∨ v 33 ∨ v 84 ∨ v 91
  c7481 : ¬ v 67 ∨ v 26 ∨ v 33 ∨ v 84 ∨ ¬ v 89
  c7482 : ¬ v 67 ∨ v 26 ∨ v 33 ∨ v 84 ∨ v 47
  c7483 : ¬ v 67 ∨ v 26 ∨ v 33 ∨ ¬ v 82 ∨ v 91
  c7486 : ¬ v 67 ∨ v 26 ∨ v 33 ∨ v 40 ∨ v 91
  c7489 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ v 84 ∨ v 91
  c7490 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ v 84 ∨ ¬ v 89
  c7491 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ v 84 ∨ v 47
  c7492 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ ¬ v 82 ∨ v 91
  c7494 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ ¬ v 82 ∨ v 47
  c7495 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ v 40 ∨ v 91
  c7496 : ¬ v 68 ∨ v 33 ∨ v 77 ∨ v 40 ∨ ¬ v 89
  c7498 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ v 84 ∨ v 91
  c7499 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ v 84 ∨ ¬ v 89
  c7500 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ v 84 ∨ v 47
  c7501 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 91
  c7503 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7504 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ v 40 ∨ v 91
  c7505 : ¬ v 68 ∨ v 33 ∨ ¬ v 75 ∨ v 40 ∨ ¬ v 89
  c7507 : ¬ v 68 ∨ v 33 ∨ v 84 ∨ v 91
  c7508 : ¬ v 68 ∨ v 33 ∨ v 84 ∨ ¬ v 89
  c7509 : ¬ v 68 ∨ v 33 ∨ v 84 ∨ v 47
  c7510 : ¬ v 68 ∨ v 33 ∨ ¬ v 82 ∨ v 91
  c7511 : ¬ v 68 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7512 : ¬ v 68 ∨ v 33 ∨ ¬ v 82 ∨ v 47
  c7513 : ¬ v 68 ∨ v 33 ∨ v 40 ∨ v 91
  c7514 : ¬ v 68 ∨ v 33 ∨ v 40 ∨ ¬ v 89
  c7515 : ¬ v 68 ∨ v 33 ∨ v 40 ∨ v 47
  c7516 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ v 84 ∨ v 91
  c7517 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ v 84 ∨ ¬ v 89
  c7518 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ v 84 ∨ v 47
  c7519 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ ¬ v 82 ∨ v 91
  c7520 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ ¬ v 82 ∨ ¬ v 89
  c7521 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ ¬ v 82 ∨ v 47
  c7522 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ v 91
  c7523 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ ¬ v 89
  c7524 : ¬ v 69 ∨ v 40 ∨ v 77 ∨ v 47
  c7525 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ v 84 ∨ v 91
  c7526 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ v 84 ∨ ¬ v 89
  c7528 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 91
  c7530 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 47
  c7531 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ v 91
  c7532 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ ¬ v 89
  c7533 : ¬ v 69 ∨ v 40 ∨ ¬ v 75 ∨ v 47
  c7534 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ v 84 ∨ v 91
  c7535 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ v 84 ∨ ¬ v 89
  c7537 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ ¬ v 82 ∨ v 91
  c7538 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7540 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ v 91
  c7541 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ ¬ v 89
  c7542 : ¬ v 69 ∨ v 40 ∨ v 33 ∨ v 47
  c7544 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ v 84 ∨ ¬ v 89
  c7545 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ v 84
  c7546 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ ¬ v 82 ∨ v 91
  c7547 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ ¬ v 82 ∨ ¬ v 89
  c7548 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ ¬ v 82
  c7549 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ v 40 ∨ v 91
  c7551 : ¬ v 70 ∨ v 47 ∨ v 77 ∨ v 40

structure Input42 (v : Nat → Prop) : Prop where
  c7552 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ v 84 ∨ v 91
  c7553 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ v 84 ∨ ¬ v 89
  c7554 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ v 84
  c7555 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ ¬ v 82 ∨ v 91
  c7557 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ ¬ v 82
  c7558 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ v 40 ∨ v 91
  c7560 : ¬ v 70 ∨ v 47 ∨ ¬ v 75 ∨ v 40
  c7561 : ¬ v 70 ∨ v 47 ∨ v 33 ∨ v 84 ∨ v 91
  c7562 : ¬ v 70 ∨ v 47 ∨ v 33 ∨ v 84 ∨ ¬ v 89
  c7563 : ¬ v 70 ∨ v 47 ∨ v 33 ∨ v 84
  c7565 : ¬ v 70 ∨ v 47 ∨ v 33 ∨ ¬ v 82 ∨ ¬ v 89
  c7566 : ¬ v 70 ∨ v 47 ∨ v 33 ∨ ¬ v 82
  c7569 : ¬ v 70 ∨ v 47 ∨ v 33 ∨ v 40
  c7570 : v 6 ∨ v 71 ∨ v 78 ∨ v 85
  c7571 : v 6 ∨ v 71 ∨ v 78 ∨ ¬ v 90
  c7572 : v 6 ∨ v 71 ∨ v 78 ∨ v 48
  c7573 : v 6 ∨ v 71 ∨ ¬ v 83 ∨ v 85
  c7574 : v 6 ∨ v 71 ∨ ¬ v 83 ∨ ¬ v 90
  c7575 : v 6 ∨ v 71 ∨ ¬ v 83 ∨ v 48
  c7576 : v 6 ∨ v 71 ∨ v 41 ∨ v 85
  c7577 : v 6 ∨ v 71 ∨ v 41 ∨ ¬ v 90
  c7578 : v 6 ∨ v 71 ∨ v 41 ∨ v 48
  c7579 : v 6 ∨ ¬ v 76 ∨ v 78 ∨ v 85
  c7580 : v 6 ∨ ¬ v 76 ∨ v 78 ∨ ¬ v 90
  c7581 : v 6 ∨ ¬ v 76 ∨ v 78 ∨ v 48
  c7582 : v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 85
  c7583 : v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ ¬ v 90
  c7584 : v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7585 : v 6 ∨ ¬ v 76 ∨ v 41 ∨ v 85
  c7586 : v 6 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7587 : v 6 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7588 : v 6 ∨ v 34 ∨ v 78 ∨ v 85
  c7589 : v 6 ∨ v 34 ∨ v 78 ∨ ¬ v 90
  c7590 : v 6 ∨ v 34 ∨ v 78 ∨ v 48
  c7591 : v 6 ∨ v 34 ∨ ¬ v 83 ∨ v 85
  c7592 : v 6 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c7593 : v 6 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7594 : v 6 ∨ v 34 ∨ v 41 ∨ v 85
  c7595 : v 6 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7596 : v 6 ∨ v 34 ∨ v 41 ∨ v 48
  c7605 : v 13 ∨ v 72 ∨ v 41 ∨ v 48
  c7606 : v 13 ∨ ¬ v 76 ∨ v 79 ∨ v 86
  c7608 : v 13 ∨ ¬ v 76 ∨ v 79 ∨ v 48
  c7611 : v 13 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7612 : v 13 ∨ ¬ v 76 ∨ v 41 ∨ v 86
  c7614 : v 13 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7615 : v 13 ∨ v 34 ∨ v 79 ∨ v 86
  c7616 : v 13 ∨ v 34 ∨ v 79 ∨ ¬ v 90
  c7617 : v 13 ∨ v 34 ∨ v 79 ∨ v 48
  c7618 : v 13 ∨ v 34 ∨ ¬ v 83 ∨ v 86
  c7620 : v 13 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7621 : v 13 ∨ v 34 ∨ v 41 ∨ v 86
  c7622 : v 13 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7623 : v 13 ∨ v 34 ∨ v 41 ∨ v 48
  c7625 : v 20 ∨ v 73 ∨ v 80 ∨ ¬ v 90
  c7626 : v 20 ∨ v 73 ∨ v 80 ∨ v 48
  c7627 : v 20 ∨ v 73 ∨ ¬ v 83 ∨ v 87
  c7629 : v 20 ∨ v 73 ∨ ¬ v 83 ∨ v 48
  c7631 : v 20 ∨ v 73 ∨ v 41 ∨ ¬ v 90
  c7632 : v 20 ∨ v 73 ∨ v 41 ∨ v 48
  c7633 : v 20 ∨ ¬ v 76 ∨ v 80 ∨ v 87
  c7635 : v 20 ∨ ¬ v 76 ∨ v 80 ∨ v 48
  c7638 : v 20 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7640 : v 20 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7641 : v 20 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7642 : v 20 ∨ v 34 ∨ v 80 ∨ v 87
  c7643 : v 20 ∨ v 34 ∨ v 80 ∨ ¬ v 90
  c7644 : v 20 ∨ v 34 ∨ v 80 ∨ v 48
  c7645 : v 20 ∨ v 34 ∨ ¬ v 83 ∨ v 87
  c7646 : v 20 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c7647 : v 20 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7648 : v 20 ∨ v 34 ∨ v 41 ∨ v 87
  c7649 : v 20 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7650 : v 20 ∨ v 34 ∨ v 41 ∨ v 48
  c7651 : v 27 ∨ v 74 ∨ v 81 ∨ v 88
  c7652 : v 27 ∨ v 74 ∨ v 81 ∨ ¬ v 90
  c7653 : v 27 ∨ v 74 ∨ v 81 ∨ v 48
  c7654 : v 27 ∨ v 74 ∨ ¬ v 83 ∨ v 88
  c7655 : v 27 ∨ v 74 ∨ ¬ v 83 ∨ ¬ v 90
  c7656 : v 27 ∨ v 74 ∨ ¬ v 83 ∨ v 48

structure Input43 (v : Nat → Prop) : Prop where
  c7657 : v 27 ∨ v 74 ∨ v 41 ∨ v 88
  c7658 : v 27 ∨ v 74 ∨ v 41 ∨ ¬ v 90
  c7659 : v 27 ∨ v 74 ∨ v 41 ∨ v 48
  c7660 : v 27 ∨ ¬ v 76 ∨ v 81 ∨ v 88
  c7661 : v 27 ∨ ¬ v 76 ∨ v 81 ∨ ¬ v 90
  c7662 : v 27 ∨ ¬ v 76 ∨ v 81 ∨ v 48
  c7663 : v 27 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 88
  c7664 : v 27 ∨ ¬ v 76 ∨ ¬ v 83 ∨ ¬ v 90
  c7665 : v 27 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7666 : v 27 ∨ ¬ v 76 ∨ v 41 ∨ v 88
  c7667 : v 27 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7668 : v 27 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7669 : v 27 ∨ v 34 ∨ v 81 ∨ v 88
  c7670 : v 27 ∨ v 34 ∨ v 81 ∨ ¬ v 90
  c7671 : v 27 ∨ v 34 ∨ v 81 ∨ v 48
  c7672 : v 27 ∨ v 34 ∨ ¬ v 83 ∨ v 88
  c7674 : v 27 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7675 : v 27 ∨ v 34 ∨ v 41 ∨ v 88
  c7676 : v 27 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7677 : v 27 ∨ v 34 ∨ v 41 ∨ v 48
  c7678 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ v 82 ∨ v 89
  c7679 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ v 82 ∨ ¬ v 90
  c7680 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ v 82 ∨ v 48
  c7681 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ ¬ v 83 ∨ v 89
  c7682 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ ¬ v 83 ∨ ¬ v 90
  c7683 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ ¬ v 83 ∨ v 48
  c7684 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ v 41 ∨ v 89
  c7685 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ v 41 ∨ ¬ v 90
  c7686 : ¬ v 50 ∨ v 6 ∨ v 75 ∨ v 41 ∨ v 48
  c7687 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ v 82 ∨ v 89
  c7688 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ v 82 ∨ ¬ v 90
  c7689 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ v 82 ∨ v 48
  c7690 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 89
  c7692 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7693 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ v 41 ∨ v 89
  c7694 : ¬ v 50 ∨ v 6 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7696 : ¬ v 50 ∨ v 6 ∨ v 34 ∨ v 82 ∨ v 89
  c7697 : ¬ v 50 ∨ v 6 ∨ v 34 ∨ v 82 ∨ ¬ v 90
  c7698 : ¬ v 50 ∨ v 6 ∨ v 34 ∨ v 82 ∨ v 48
  c7699 : ¬ v 50 ∨ v 6 ∨ v 34 ∨ ¬ v 83 ∨ v 89
  c7701 : ¬ v 50 ∨ v 6 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7702 : ¬ v 50 ∨ v 6 ∨ v 34 ∨ v 41 ∨ v 89
  c7724 : ¬ v 51 ∨ v 13 ∨ v 34 ∨ v 82 ∨ ¬ v 90
  c7725 : ¬ v 51 ∨ v 13 ∨ v 34 ∨ v 82 ∨ v 48
  c7734 : ¬ v 52 ∨ v 20 ∨ v 75 ∨ v 82 ∨ v 48
  c7740 : ¬ v 52 ∨ v 20 ∨ v 75 ∨ v 41 ∨ v 48
  c7741 : ¬ v 52 ∨ v 20 ∨ ¬ v 76 ∨ v 82 ∨ v 89
  c7749 : ¬ v 52 ∨ v 20 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7750 : ¬ v 52 ∨ v 20 ∨ v 34 ∨ v 82 ∨ v 89
  c7752 : ¬ v 52 ∨ v 20 ∨ v 34 ∨ v 82 ∨ v 48
  c7761 : ¬ v 53 ∨ v 27 ∨ v 75 ∨ v 82 ∨ v 48
  c7765 : ¬ v 53 ∨ v 27 ∨ v 75 ∨ v 41 ∨ v 89
  c7766 : ¬ v 53 ∨ v 27 ∨ v 75 ∨ v 41 ∨ ¬ v 90
  c7770 : ¬ v 53 ∨ v 27 ∨ ¬ v 76 ∨ v 82 ∨ v 48
  c7771 : ¬ v 53 ∨ v 27 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 89
  c7774 : ¬ v 53 ∨ v 27 ∨ ¬ v 76 ∨ v 41 ∨ v 89
  c7777 : ¬ v 53 ∨ v 27 ∨ v 34 ∨ v 82 ∨ v 89
  c7778 : ¬ v 53 ∨ v 27 ∨ v 34 ∨ v 82 ∨ ¬ v 90
  c7779 : ¬ v 53 ∨ v 27 ∨ v 34 ∨ v 82 ∨ v 48
  c7780 : ¬ v 53 ∨ v 27 ∨ v 34 ∨ ¬ v 83 ∨ v 89
  c7783 : ¬ v 53 ∨ v 27 ∨ v 34 ∨ v 41 ∨ v 89
  c7792 : ¬ v 54 ∨ v 34 ∨ v 75 ∨ v 41 ∨ v 89
  c7794 : ¬ v 54 ∨ v 34 ∨ v 75 ∨ v 41 ∨ v 48
  c7795 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ v 82 ∨ v 89
  c7796 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ v 82 ∨ ¬ v 90
  c7797 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ v 82 ∨ v 48
  c7800 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7801 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ v 41 ∨ v 89
  c7802 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7803 : ¬ v 54 ∨ v 34 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7804 : ¬ v 54 ∨ v 34 ∨ v 82 ∨ v 89
  c7805 : ¬ v 54 ∨ v 34 ∨ v 82 ∨ ¬ v 90
  c7806 : ¬ v 54 ∨ v 34 ∨ v 82 ∨ v 48
  c7807 : ¬ v 54 ∨ v 34 ∨ ¬ v 83 ∨ v 89
  c7808 : ¬ v 54 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c7809 : ¬ v 54 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7810 : ¬ v 54 ∨ v 34 ∨ v 41 ∨ v 89
  c7811 : ¬ v 54 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7812 : ¬ v 54 ∨ v 34 ∨ v 41 ∨ v 48
  c7815 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ v 82 ∨ v 48

structure Input44 (v : Nat → Prop) : Prop where
  c7816 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ ¬ v 83 ∨ v 89
  c7817 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ ¬ v 83 ∨ ¬ v 90
  c7818 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ ¬ v 83 ∨ v 48
  c7819 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ v 89
  c7820 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ ¬ v 90
  c7821 : ¬ v 55 ∨ v 41 ∨ v 75 ∨ v 48
  c7822 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ v 82 ∨ v 89
  c7823 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ v 82 ∨ ¬ v 90
  c7824 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ v 82 ∨ v 48
  c7825 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 89
  c7826 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 83 ∨ ¬ v 90
  c7827 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c7828 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ v 89
  c7829 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 90
  c7830 : ¬ v 55 ∨ v 41 ∨ ¬ v 76 ∨ v 48
  c7831 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ v 82 ∨ v 89
  c7832 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ v 82 ∨ ¬ v 90
  c7834 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ ¬ v 83 ∨ v 89
  c7835 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c7836 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7837 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ v 89
  c7838 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ ¬ v 90
  c7839 : ¬ v 55 ∨ v 41 ∨ v 34 ∨ v 48
  c7840 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ v 82 ∨ v 89
  c7841 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ v 82 ∨ ¬ v 90
  c7842 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ v 82
  c7843 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ ¬ v 83 ∨ v 89
  c7844 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ ¬ v 83 ∨ ¬ v 90
  c7845 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ ¬ v 83
  c7846 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ v 41 ∨ v 89
  c7847 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ v 41 ∨ ¬ v 90
  c7848 : ¬ v 56 ∨ v 48 ∨ v 75 ∨ v 41
  c7850 : ¬ v 56 ∨ v 48 ∨ ¬ v 76 ∨ v 82 ∨ ¬ v 90
  c7851 : ¬ v 56 ∨ v 48 ∨ ¬ v 76 ∨ v 82
  c7854 : ¬ v 56 ∨ v 48 ∨ ¬ v 76 ∨ ¬ v 83
  c7856 : ¬ v 56 ∨ v 48 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7857 : ¬ v 56 ∨ v 48 ∨ ¬ v 76 ∨ v 41
  c7858 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ v 82 ∨ v 89
  c7859 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ v 82 ∨ ¬ v 90
  c7860 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ v 82
  c7862 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c7863 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ ¬ v 83
  c7865 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7866 : ¬ v 56 ∨ v 48 ∨ v 34 ∨ v 41
  c7867 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ v 84 ∨ v 91
  c7868 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ v 84 ∨ ¬ v 90
  c7869 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ v 84 ∨ v 48
  c7870 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ ¬ v 83 ∨ v 91
  c7871 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ ¬ v 83 ∨ ¬ v 90
  c7872 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ ¬ v 83 ∨ v 48
  c7873 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ v 41 ∨ v 91
  c7874 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ v 41 ∨ ¬ v 90
  c7875 : ¬ v 64 ∨ v 6 ∨ v 77 ∨ v 41 ∨ v 48
  c7876 : ¬ v 64 ∨ v 6 ∨ ¬ v 76 ∨ v 84 ∨ v 91
  c7877 : ¬ v 64 ∨ v 6 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 90
  c7878 : ¬ v 64 ∨ v 6 ∨ ¬ v 76 ∨ v 84 ∨ v 48
  c7879 : ¬ v 64 ∨ v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 91
  c7880 : ¬ v 64 ∨ v 6 ∨ ¬ v 76 ∨ ¬ v 83 ∨ ¬ v 90
  c7882 : ¬ v 64 ∨ v 6 ∨ ¬ v 76 ∨ v 41 ∨ v 91
  c7885 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ v 84 ∨ v 91
  c7886 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ v 84 ∨ ¬ v 90
  c7887 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ v 84 ∨ v 48
  c7888 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ ¬ v 83 ∨ v 91
  c7891 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ v 41 ∨ v 91
  c7892 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c7893 : ¬ v 64 ∨ v 6 ∨ v 34 ∨ v 41 ∨ v 48
  c7899 : ¬ v 65 ∨ v 13 ∨ v 77 ∨ ¬ v 83 ∨ v 48
  c7904 : ¬ v 65 ∨ v 13 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 90
  c7914 : ¬ v 65 ∨ v 13 ∨ v 34 ∨ v 84 ∨ v 48
  c7918 : ¬ v 65 ∨ v 13 ∨ v 34 ∨ v 41 ∨ v 91
  c7922 : ¬ v 66 ∨ v 20 ∨ v 77 ∨ v 84 ∨ ¬ v 90
  c7923 : ¬ v 66 ∨ v 20 ∨ v 77 ∨ v 84 ∨ v 48
  c7927 : ¬ v 66 ∨ v 20 ∨ v 77 ∨ v 41 ∨ v 91
  c7928 : ¬ v 66 ∨ v 20 ∨ v 77 ∨ v 41 ∨ ¬ v 90
  c7932 : ¬ v 66 ∨ v 20 ∨ ¬ v 76 ∨ v 84 ∨ v 48
  c7939 : ¬ v 66 ∨ v 20 ∨ v 34 ∨ v 84 ∨ v 91
  c7942 : ¬ v 66 ∨ v 20 ∨ v 34 ∨ ¬ v 83 ∨ v 91
  c7952 : ¬ v 67 ∨ v 27 ∨ v 77 ∨ ¬ v 83 ∨ ¬ v 90
  c7954 : ¬ v 67 ∨ v 27 ∨ v 77 ∨ v 41 ∨ v 91
  c7956 : ¬ v 67 ∨ v 27 ∨ v 77 ∨ v 41 ∨ v 48

structure Input45 (v : Nat → Prop) : Prop where
  c7959 : ¬ v 67 ∨ v 27 ∨ ¬ v 76 ∨ v 84 ∨ v 48
  c7963 : ¬ v 67 ∨ v 27 ∨ ¬ v 76 ∨ v 41 ∨ v 91
  c7966 : ¬ v 67 ∨ v 27 ∨ v 34 ∨ v 84 ∨ v 91
  c7968 : ¬ v 67 ∨ v 27 ∨ v 34 ∨ v 84 ∨ v 48
  c7969 : ¬ v 67 ∨ v 27 ∨ v 34 ∨ ¬ v 83 ∨ v 91
  c7972 : ¬ v 67 ∨ v 27 ∨ v 34 ∨ v 41 ∨ v 91
  c7981 : ¬ v 68 ∨ v 34 ∨ v 77 ∨ v 41 ∨ v 91
  c7984 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ v 84 ∨ v 91
  c7985 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 90
  c7986 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ v 84 ∨ v 48
  c7987 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 91
  c7990 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ v 41 ∨ v 91
  c7991 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c7992 : ¬ v 68 ∨ v 34 ∨ ¬ v 76 ∨ v 41 ∨ v 48
  c7993 : ¬ v 68 ∨ v 34 ∨ v 84 ∨ v 91
  c7994 : ¬ v 68 ∨ v 34 ∨ v 84 ∨ ¬ v 90
  c7995 : ¬ v 68 ∨ v 34 ∨ v 84 ∨ v 48
  c7996 : ¬ v 68 ∨ v 34 ∨ ¬ v 83 ∨ v 91
  c7997 : ¬ v 68 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c7998 : ¬ v 68 ∨ v 34 ∨ ¬ v 83 ∨ v 48
  c7999 : ¬ v 68 ∨ v 34 ∨ v 41 ∨ v 91
  c8000 : ¬ v 68 ∨ v 34 ∨ v 41 ∨ ¬ v 90
  c8001 : ¬ v 68 ∨ v 34 ∨ v 41 ∨ v 48
  c8003 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ v 84 ∨ ¬ v 90
  c8004 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ v 84 ∨ v 48
  c8005 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ ¬ v 83 ∨ v 91
  c8006 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ ¬ v 83 ∨ ¬ v 90
  c8007 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ ¬ v 83 ∨ v 48
  c8008 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ v 91
  c8009 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ ¬ v 90
  c8010 : ¬ v 69 ∨ v 41 ∨ v 77 ∨ v 48
  c8011 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ v 84 ∨ v 91
  c8012 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 90
  c8014 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 91
  c8015 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 83 ∨ ¬ v 90
  c8016 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 83 ∨ v 48
  c8017 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ v 91
  c8018 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ ¬ v 90
  c8019 : ¬ v 69 ∨ v 41 ∨ ¬ v 76 ∨ v 48
  c8020 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ v 84 ∨ v 91
  c8021 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ v 84 ∨ ¬ v 90
  c8023 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ ¬ v 83 ∨ v 91
  c8024 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c8026 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ v 91
  c8027 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ ¬ v 90
  c8028 : ¬ v 69 ∨ v 41 ∨ v 34 ∨ v 48
  c8029 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ v 84 ∨ v 91
  c8030 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ v 84 ∨ ¬ v 90
  c8031 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ v 84
  c8033 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ ¬ v 83 ∨ ¬ v 90
  c8034 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ ¬ v 83
  c8035 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ v 41 ∨ v 91
  c8037 : ¬ v 70 ∨ v 48 ∨ v 77 ∨ v 41
  c8038 : ¬ v 70 ∨ v 48 ∨ ¬ v 76 ∨ v 84 ∨ v 91
  c8039 : ¬ v 70 ∨ v 48 ∨ ¬ v 76 ∨ v 84 ∨ ¬ v 90
  c8040 : ¬ v 70 ∨ v 48 ∨ ¬ v 76 ∨ v 84
  c8043 : ¬ v 70 ∨ v 48 ∨ ¬ v 76 ∨ ¬ v 83
  c8045 : ¬ v 70 ∨ v 48 ∨ ¬ v 76 ∨ v 41 ∨ ¬ v 90
  c8046 : ¬ v 70 ∨ v 48 ∨ ¬ v 76 ∨ v 41
  c8048 : ¬ v 70 ∨ v 48 ∨ v 34 ∨ v 84 ∨ ¬ v 90
  c8049 : ¬ v 70 ∨ v 48 ∨ v 34 ∨ v 84
  c8050 : ¬ v 70 ∨ v 48 ∨ v 34 ∨ ¬ v 83 ∨ v 91
  c8051 : ¬ v 70 ∨ v 48 ∨ v 34 ∨ ¬ v 83 ∨ ¬ v 90
  c8052 : ¬ v 70 ∨ v 48 ∨ v 34 ∨ ¬ v 83
  c8055 : ¬ v 70 ∨ v 48 ∨ v 34 ∨ v 41
  c8056 : v 7 ∨ v 71 ∨ v 78 ∨ v 85
  c8057 : v 7 ∨ v 71 ∨ v 78 ∨ ¬ v 91
  c8058 : v 7 ∨ v 71 ∨ v 78 ∨ v 49
  c8059 : v 7 ∨ v 71 ∨ ¬ v 84 ∨ v 85
  c8060 : v 7 ∨ v 71 ∨ ¬ v 84 ∨ ¬ v 91
  c8061 : v 7 ∨ v 71 ∨ ¬ v 84 ∨ v 49
  c8062 : v 7 ∨ v 71 ∨ v 42 ∨ v 85
  c8063 : v 7 ∨ v 71 ∨ v 42 ∨ ¬ v 91
  c8064 : v 7 ∨ v 71 ∨ v 42 ∨ v 49
  c8065 : v 7 ∨ ¬ v 77 ∨ v 78 ∨ v 85
  c8066 : v 7 ∨ ¬ v 77 ∨ v 78 ∨ ¬ v 91
  c8067 : v 7 ∨ ¬ v 77 ∨ v 78 ∨ v 49
  c8068 : v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 85
  c8069 : v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ ¬ v 91
  c8070 : v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49

structure Input46 (v : Nat → Prop) : Prop where
  c8071 : v 7 ∨ ¬ v 77 ∨ v 42 ∨ v 85
  c8072 : v 7 ∨ ¬ v 77 ∨ v 42 ∨ ¬ v 91
  c8073 : v 7 ∨ ¬ v 77 ∨ v 42 ∨ v 49
  c8074 : v 7 ∨ v 35 ∨ v 78 ∨ v 85
  c8075 : v 7 ∨ v 35 ∨ v 78 ∨ ¬ v 91
  c8076 : v 7 ∨ v 35 ∨ v 78 ∨ v 49
  c8077 : v 7 ∨ v 35 ∨ ¬ v 84 ∨ v 85
  c8078 : v 7 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8079 : v 7 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8080 : v 7 ∨ v 35 ∨ v 42 ∨ v 85
  c8081 : v 7 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8082 : v 7 ∨ v 35 ∨ v 42 ∨ v 49
  c8087 : v 14 ∨ v 72 ∨ ¬ v 84 ∨ ¬ v 91
  c8088 : v 14 ∨ v 72 ∨ ¬ v 84 ∨ v 49
  c8091 : v 14 ∨ v 72 ∨ v 42 ∨ v 49
  c8094 : v 14 ∨ ¬ v 77 ∨ v 79 ∨ v 49
  c8095 : v 14 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 86
  c8097 : v 14 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8100 : v 14 ∨ ¬ v 77 ∨ v 42 ∨ v 49
  c8102 : v 14 ∨ v 35 ∨ v 79 ∨ ¬ v 91
  c8103 : v 14 ∨ v 35 ∨ v 79 ∨ v 49
  c8106 : v 14 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8107 : v 14 ∨ v 35 ∨ v 42 ∨ v 86
  c8108 : v 14 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8109 : v 14 ∨ v 35 ∨ v 42 ∨ v 49
  c8114 : v 21 ∨ v 73 ∨ ¬ v 84 ∨ ¬ v 91
  c8115 : v 21 ∨ v 73 ∨ ¬ v 84 ∨ v 49
  c8116 : v 21 ∨ v 73 ∨ v 42 ∨ v 87
  c8117 : v 21 ∨ v 73 ∨ v 42 ∨ ¬ v 91
  c8118 : v 21 ∨ v 73 ∨ v 42 ∨ v 49
  c8119 : v 21 ∨ ¬ v 77 ∨ v 80 ∨ v 87
  c8120 : v 21 ∨ ¬ v 77 ∨ v 80 ∨ ¬ v 91
  c8121 : v 21 ∨ ¬ v 77 ∨ v 80 ∨ v 49
  c8124 : v 21 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8125 : v 21 ∨ ¬ v 77 ∨ v 42 ∨ v 87
  c8127 : v 21 ∨ ¬ v 77 ∨ v 42 ∨ v 49
  c8129 : v 21 ∨ v 35 ∨ v 80 ∨ ¬ v 91
  c8130 : v 21 ∨ v 35 ∨ v 80 ∨ v 49
  c8131 : v 21 ∨ v 35 ∨ ¬ v 84 ∨ v 87
  c8132 : v 21 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8133 : v 21 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8134 : v 21 ∨ v 35 ∨ v 42 ∨ v 87
  c8135 : v 21 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8136 : v 21 ∨ v 35 ∨ v 42 ∨ v 49
  c8137 : v 28 ∨ v 74 ∨ v 81 ∨ v 88
  c8138 : v 28 ∨ v 74 ∨ v 81 ∨ ¬ v 91
  c8139 : v 28 ∨ v 74 ∨ v 81 ∨ v 49
  c8140 : v 28 ∨ v 74 ∨ ¬ v 84 ∨ v 88
  c8141 : v 28 ∨ v 74 ∨ ¬ v 84 ∨ ¬ v 91
  c8142 : v 28 ∨ v 74 ∨ ¬ v 84 ∨ v 49
  c8143 : v 28 ∨ v 74 ∨ v 42 ∨ v 88
  c8144 : v 28 ∨ v 74 ∨ v 42 ∨ ¬ v 91
  c8145 : v 28 ∨ v 74 ∨ v 42 ∨ v 49
  c8146 : v 28 ∨ ¬ v 77 ∨ v 81 ∨ v 88
  c8147 : v 28 ∨ ¬ v 77 ∨ v 81 ∨ ¬ v 91
  c8148 : v 28 ∨ ¬ v 77 ∨ v 81 ∨ v 49
  c8149 : v 28 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 88
  c8150 : v 28 ∨ ¬ v 77 ∨ ¬ v 84 ∨ ¬ v 91
  c8151 : v 28 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8152 : v 28 ∨ ¬ v 77 ∨ v 42 ∨ v 88
  c8153 : v 28 ∨ ¬ v 77 ∨ v 42 ∨ ¬ v 91
  c8154 : v 28 ∨ ¬ v 77 ∨ v 42 ∨ v 49
  c8155 : v 28 ∨ v 35 ∨ v 81 ∨ v 88
  c8156 : v 28 ∨ v 35 ∨ v 81 ∨ ¬ v 91
  c8157 : v 28 ∨ v 35 ∨ v 81 ∨ v 49
  c8158 : v 28 ∨ v 35 ∨ ¬ v 84 ∨ v 88
  c8160 : v 28 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8161 : v 28 ∨ v 35 ∨ v 42 ∨ v 88
  c8162 : v 28 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8163 : v 28 ∨ v 35 ∨ v 42 ∨ v 49
  c8164 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ v 82 ∨ v 89
  c8165 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ v 82 ∨ ¬ v 91
  c8166 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ v 82 ∨ v 49
  c8167 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ ¬ v 84 ∨ v 89
  c8168 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ ¬ v 84 ∨ ¬ v 91
  c8169 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ ¬ v 84 ∨ v 49
  c8170 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ v 42 ∨ v 89
  c8171 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ v 42 ∨ ¬ v 91
  c8172 : ¬ v 50 ∨ v 7 ∨ v 75 ∨ v 42 ∨ v 49
  c8173 : ¬ v 50 ∨ v 7 ∨ ¬ v 77 ∨ v 82 ∨ v 89

structure Input47 (v : Nat → Prop) : Prop where
  c8174 : ¬ v 50 ∨ v 7 ∨ ¬ v 77 ∨ v 82 ∨ ¬ v 91
  c8175 : ¬ v 50 ∨ v 7 ∨ ¬ v 77 ∨ v 82 ∨ v 49
  c8176 : ¬ v 50 ∨ v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 89
  c8178 : ¬ v 50 ∨ v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8179 : ¬ v 50 ∨ v 7 ∨ ¬ v 77 ∨ v 42 ∨ v 89
  c8182 : ¬ v 50 ∨ v 7 ∨ v 35 ∨ v 82 ∨ v 89
  c8183 : ¬ v 50 ∨ v 7 ∨ v 35 ∨ v 82 ∨ ¬ v 91
  c8184 : ¬ v 50 ∨ v 7 ∨ v 35 ∨ v 82 ∨ v 49
  c8185 : ¬ v 50 ∨ v 7 ∨ v 35 ∨ ¬ v 84 ∨ v 89
  c8188 : ¬ v 50 ∨ v 7 ∨ v 35 ∨ v 42 ∨ v 89
  c8196 : ¬ v 51 ∨ v 14 ∨ v 75 ∨ ¬ v 84 ∨ v 49
  c8209 : ¬ v 51 ∨ v 14 ∨ v 35 ∨ v 82 ∨ v 89
  c8220 : ¬ v 52 ∨ v 21 ∨ v 75 ∨ v 82 ∨ v 49
  c8224 : ¬ v 52 ∨ v 21 ∨ v 75 ∨ v 42 ∨ v 89
  c8236 : ¬ v 52 ∨ v 21 ∨ v 35 ∨ v 82 ∨ v 89
  c8238 : ¬ v 52 ∨ v 21 ∨ v 35 ∨ v 82 ∨ v 49
  c8242 : ¬ v 52 ∨ v 21 ∨ v 35 ∨ v 42 ∨ v 89
  c8245 : ¬ v 53 ∨ v 28 ∨ v 75 ∨ v 82 ∨ v 89
  c8250 : ¬ v 53 ∨ v 28 ∨ v 75 ∨ ¬ v 84 ∨ v 49
  c8251 : ¬ v 53 ∨ v 28 ∨ v 75 ∨ v 42 ∨ v 89
  c8253 : ¬ v 53 ∨ v 28 ∨ v 75 ∨ v 42 ∨ v 49
  c8256 : ¬ v 53 ∨ v 28 ∨ ¬ v 77 ∨ v 82 ∨ v 49
  c8260 : ¬ v 53 ∨ v 28 ∨ ¬ v 77 ∨ v 42 ∨ v 89
  c8263 : ¬ v 53 ∨ v 28 ∨ v 35 ∨ v 82 ∨ v 89
  c8269 : ¬ v 53 ∨ v 28 ∨ v 35 ∨ v 42 ∨ v 89
  c8274 : ¬ v 54 ∨ v 35 ∨ v 75 ∨ v 82 ∨ v 49
  c8277 : ¬ v 54 ∨ v 35 ∨ v 75 ∨ ¬ v 84 ∨ v 49
  c8281 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ v 82 ∨ v 89
  c8282 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ v 82 ∨ ¬ v 91
  c8283 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ v 82 ∨ v 49
  c8284 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 89
  c8286 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8287 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ v 42 ∨ v 89
  c8288 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ v 42 ∨ ¬ v 91
  c8289 : ¬ v 54 ∨ v 35 ∨ ¬ v 77 ∨ v 42 ∨ v 49
  c8290 : ¬ v 54 ∨ v 35 ∨ v 82 ∨ v 89
  c8291 : ¬ v 54 ∨ v 35 ∨ v 82 ∨ ¬ v 91
  c8292 : ¬ v 54 ∨ v 35 ∨ v 82 ∨ v 49
  c8293 : ¬ v 54 ∨ v 35 ∨ ¬ v 84 ∨ v 89
  c8294 : ¬ v 54 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8295 : ¬ v 54 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8296 : ¬ v 54 ∨ v 35 ∨ v 42 ∨ v 89
  c8297 : ¬ v 54 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8298 : ¬ v 54 ∨ v 35 ∨ v 42 ∨ v 49
  c8301 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ v 82 ∨ v 49
  c8302 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ ¬ v 84 ∨ v 89
  c8303 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ ¬ v 84 ∨ ¬ v 91
  c8304 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ ¬ v 84 ∨ v 49
  c8305 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ v 89
  c8306 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ ¬ v 91
  c8307 : ¬ v 55 ∨ v 42 ∨ v 75 ∨ v 49
  c8311 : ¬ v 55 ∨ v 42 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 89
  c8313 : ¬ v 55 ∨ v 42 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8314 : ¬ v 55 ∨ v 42 ∨ ¬ v 77 ∨ v 89
  c8315 : ¬ v 55 ∨ v 42 ∨ ¬ v 77 ∨ ¬ v 91
  c8316 : ¬ v 55 ∨ v 42 ∨ ¬ v 77 ∨ v 49
  c8317 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ v 82 ∨ v 89
  c8319 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ v 82 ∨ v 49
  c8320 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ ¬ v 84 ∨ v 89
  c8321 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8322 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8323 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ v 89
  c8324 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ ¬ v 91
  c8325 : ¬ v 55 ∨ v 42 ∨ v 35 ∨ v 49
  c8327 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ v 82 ∨ ¬ v 91
  c8328 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ v 82
  c8329 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ ¬ v 84 ∨ v 89
  c8331 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ ¬ v 84
  c8332 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ v 42 ∨ v 89
  c8333 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ v 42 ∨ ¬ v 91
  c8334 : ¬ v 56 ∨ v 49 ∨ v 75 ∨ v 42
  c8335 : ¬ v 56 ∨ v 49 ∨ ¬ v 77 ∨ v 82 ∨ v 89
  c8336 : ¬ v 56 ∨ v 49 ∨ ¬ v 77 ∨ v 82 ∨ ¬ v 91
  c8337 : ¬ v 56 ∨ v 49 ∨ ¬ v 77 ∨ v 82
  c8340 : ¬ v 56 ∨ v 49 ∨ ¬ v 77 ∨ ¬ v 84
  c8341 : ¬ v 56 ∨ v 49 ∨ ¬ v 77 ∨ v 42 ∨ v 89
  c8343 : ¬ v 56 ∨ v 49 ∨ ¬ v 77 ∨ v 42
  c8344 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ v 82 ∨ v 89
  c8345 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ v 82 ∨ ¬ v 91
  c8346 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ v 82

structure Input48 (v : Nat → Prop) : Prop where
  c8347 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ ¬ v 84 ∨ v 89
  c8348 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8349 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ ¬ v 84
  c8350 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ v 42 ∨ v 89
  c8351 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8352 : ¬ v 56 ∨ v 49 ∨ v 35 ∨ v 42
  c8353 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ v 83 ∨ v 90
  c8354 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ v 83 ∨ ¬ v 91
  c8355 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ v 83 ∨ v 49
  c8356 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ ¬ v 84 ∨ v 90
  c8357 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ ¬ v 84 ∨ ¬ v 91
  c8358 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ ¬ v 84 ∨ v 49
  c8359 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ v 42 ∨ v 90
  c8360 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ v 42 ∨ ¬ v 91
  c8361 : ¬ v 57 ∨ v 7 ∨ v 76 ∨ v 42 ∨ v 49
  c8362 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ v 83 ∨ v 90
  c8363 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ v 83 ∨ ¬ v 91
  c8364 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ v 83 ∨ v 49
  c8365 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 90
  c8367 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8368 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ v 42 ∨ v 90
  c8369 : ¬ v 57 ∨ v 7 ∨ ¬ v 77 ∨ v 42 ∨ ¬ v 91
  c8371 : ¬ v 57 ∨ v 7 ∨ v 35 ∨ v 83 ∨ v 90
  c8372 : ¬ v 57 ∨ v 7 ∨ v 35 ∨ v 83 ∨ ¬ v 91
  c8373 : ¬ v 57 ∨ v 7 ∨ v 35 ∨ v 83 ∨ v 49
  c8374 : ¬ v 57 ∨ v 7 ∨ v 35 ∨ ¬ v 84 ∨ v 90
  c8377 : ¬ v 57 ∨ v 7 ∨ v 35 ∨ v 42 ∨ v 90
  c8398 : ¬ v 58 ∨ v 14 ∨ v 35 ∨ v 83 ∨ v 90
  c8412 : ¬ v 59 ∨ v 21 ∨ v 76 ∨ ¬ v 84 ∨ v 49
  c8413 : ¬ v 59 ∨ v 21 ∨ v 76 ∨ v 42 ∨ v 90
  c8416 : ¬ v 59 ∨ v 21 ∨ ¬ v 77 ∨ v 83 ∨ v 90
  c8419 : ¬ v 59 ∨ v 21 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 90
  c8426 : ¬ v 59 ∨ v 21 ∨ v 35 ∨ v 83 ∨ ¬ v 91
  c8427 : ¬ v 59 ∨ v 21 ∨ v 35 ∨ v 83 ∨ v 49
  c8431 : ¬ v 59 ∨ v 21 ∨ v 35 ∨ v 42 ∨ v 90
  c8434 : ¬ v 60 ∨ v 28 ∨ v 76 ∨ v 83 ∨ v 90
  c8436 : ¬ v 60 ∨ v 28 ∨ v 76 ∨ v 83 ∨ v 49
  c8440 : ¬ v 60 ∨ v 28 ∨ v 76 ∨ v 42 ∨ v 90
  c8442 : ¬ v 60 ∨ v 28 ∨ v 76 ∨ v 42 ∨ v 49
  c8443 : ¬ v 60 ∨ v 28 ∨ ¬ v 77 ∨ v 83 ∨ v 90
  c8445 : ¬ v 60 ∨ v 28 ∨ ¬ v 77 ∨ v 83 ∨ v 49
  c8449 : ¬ v 60 ∨ v 28 ∨ ¬ v 77 ∨ v 42 ∨ v 90
  c8452 : ¬ v 60 ∨ v 28 ∨ v 35 ∨ v 83 ∨ v 90
  c8454 : ¬ v 60 ∨ v 28 ∨ v 35 ∨ v 83 ∨ v 49
  c8455 : ¬ v 60 ∨ v 28 ∨ v 35 ∨ ¬ v 84 ∨ v 90
  c8458 : ¬ v 60 ∨ v 28 ∨ v 35 ∨ v 42 ∨ v 90
  c8461 : ¬ v 61 ∨ v 35 ∨ v 76 ∨ v 83 ∨ v 90
  c8463 : ¬ v 61 ∨ v 35 ∨ v 76 ∨ v 83 ∨ v 49
  c8464 : ¬ v 61 ∨ v 35 ∨ v 76 ∨ ¬ v 84 ∨ v 90
  c8467 : ¬ v 61 ∨ v 35 ∨ v 76 ∨ v 42 ∨ v 90
  c8469 : ¬ v 61 ∨ v 35 ∨ v 76 ∨ v 42 ∨ v 49
  c8470 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ v 83 ∨ v 90
  c8471 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ v 83 ∨ ¬ v 91
  c8472 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ v 83 ∨ v 49
  c8473 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 90
  c8474 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ ¬ v 84 ∨ ¬ v 91
  c8476 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ v 42 ∨ v 90
  c8477 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ v 42 ∨ ¬ v 91
  c8478 : ¬ v 61 ∨ v 35 ∨ ¬ v 77 ∨ v 42 ∨ v 49
  c8479 : ¬ v 61 ∨ v 35 ∨ v 83 ∨ v 90
  c8480 : ¬ v 61 ∨ v 35 ∨ v 83 ∨ ¬ v 91
  c8481 : ¬ v 61 ∨ v 35 ∨ v 83 ∨ v 49
  c8482 : ¬ v 61 ∨ v 35 ∨ ¬ v 84 ∨ v 90
  c8483 : ¬ v 61 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8484 : ¬ v 61 ∨ v 35 ∨ ¬ v 84 ∨ v 49
  c8485 : ¬ v 61 ∨ v 35 ∨ v 42 ∨ v 90
  c8486 : ¬ v 61 ∨ v 35 ∨ v 42 ∨ ¬ v 91
  c8487 : ¬ v 61 ∨ v 35 ∨ v 42 ∨ v 49
  c8491 : ¬ v 62 ∨ v 42 ∨ v 76 ∨ ¬ v 84 ∨ v 90
  c8492 : ¬ v 62 ∨ v 42 ∨ v 76 ∨ ¬ v 84 ∨ ¬ v 91
  c8493 : ¬ v 62 ∨ v 42 ∨ v 76 ∨ ¬ v 84 ∨ v 49
  c8494 : ¬ v 62 ∨ v 42 ∨ v 76 ∨ v 90
  c8495 : ¬ v 62 ∨ v 42 ∨ v 76 ∨ ¬ v 91
  c8496 : ¬ v 62 ∨ v 42 ∨ v 76 ∨ v 49
  c8500 : ¬ v 62 ∨ v 42 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 90
  c8502 : ¬ v 62 ∨ v 42 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 49
  c8503 : ¬ v 62 ∨ v 42 ∨ ¬ v 77 ∨ v 90
  c8504 : ¬ v 62 ∨ v 42 ∨ ¬ v 77 ∨ ¬ v 91
  c8505 : ¬ v 62 ∨ v 42 ∨ ¬ v 77 ∨ v 49
  c8506 : ¬ v 62 ∨ v 42 ∨ v 35 ∨ v 83 ∨ v 90

structure Input49 (v : Nat → Prop) : Prop where
  c8507 : ¬ v 62 ∨ v 42 ∨ v 35 ∨ v 83 ∨ ¬ v 91
  c8510 : ¬ v 62 ∨ v 42 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8512 : ¬ v 62 ∨ v 42 ∨ v 35 ∨ v 90
  c8513 : ¬ v 62 ∨ v 42 ∨ v 35 ∨ ¬ v 91
  c8514 : ¬ v 62 ∨ v 42 ∨ v 35 ∨ v 49
  c8515 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ v 83 ∨ v 90
  c8516 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ v 83 ∨ ¬ v 91
  c8517 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ v 83
  c8518 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ ¬ v 84 ∨ v 90
  c8519 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ ¬ v 84 ∨ ¬ v 91
  c8520 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ ¬ v 84
  c8522 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ v 42 ∨ ¬ v 91
  c8523 : ¬ v 63 ∨ v 49 ∨ v 76 ∨ v 42
  c8525 : ¬ v 63 ∨ v 49 ∨ ¬ v 77 ∨ v 83 ∨ ¬ v 91
  c8526 : ¬ v 63 ∨ v 49 ∨ ¬ v 77 ∨ v 83
  c8527 : ¬ v 63 ∨ v 49 ∨ ¬ v 77 ∨ ¬ v 84 ∨ v 90
  c8529 : ¬ v 63 ∨ v 49 ∨ ¬ v 77 ∨ ¬ v 84
  c8531 : ¬ v 63 ∨ v 49 ∨ ¬ v 77 ∨ v 42 ∨ ¬ v 91
  c8532 : ¬ v 63 ∨ v 49 ∨ ¬ v 77 ∨ v 42
  c8534 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ v 83 ∨ ¬ v 91
  c8535 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ v 83
  c8536 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ ¬ v 84 ∨ v 90
  c8537 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ ¬ v 84 ∨ ¬ v 91
  c8538 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ ¬ v 84
  c8539 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ v 42 ∨ v 90
  c8541 : ¬ v 63 ∨ v 49 ∨ v 35 ∨ v 42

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

end Cached8101.SevenCore
