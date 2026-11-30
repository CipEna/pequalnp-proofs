import PEqualNP.Defs

namespace Cached8101.FiveSquare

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

theorem u11x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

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

theorem u12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (n11 rest)))))))))))))))))))))))

theorem u13x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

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

theorem u15x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c4 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10
  c5 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12
  c6 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 14
  c7 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6
  c8 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8
  c9 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10
  c10 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12
  c11 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 14
  c12 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c13 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c14 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c15 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c16 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10
  c18 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 14
  c19 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12
  c21 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 12 ∨ ¬ v 14
  c22 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16
  c23 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 17
  c24 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 18
  c25 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 19
  c28 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 16 ∨ ¬ v 17
  c29 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18
  c30 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 19
  c31 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20
  c32 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 21
  c35 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 20
  c37 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 19
  c39 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 21
  c43 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 23
  c44 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 24
  c46 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 26
  c47 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 27
  c48 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 28
  c49 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24
  c51 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 26
  c52 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 27
  c53 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 28
  c55 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 26
  c56 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 24 ∨ ¬ v 27
  c58 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 26
  c61 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 27
  c62 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 26 ∨ ¬ v 28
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
  c74 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 35
  c75 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32
  c77 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34
  c79 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 33
  c80 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34
  c81 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 35
  c82 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 34
  c83 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 35
  c84 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 34 ∨ ¬ v 35
  c85 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 37
  c86 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 38
  c87 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 39
  c88 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 36 ∨ ¬ v 40
  c89 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 36 ∨ ¬ v 41
  c90 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 36 ∨ ¬ v 42
  c91 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 38
  c92 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 39
  c93 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 40
  c94 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 41
  c95 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 37 ∨ ¬ v 42
  c96 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 39
  c97 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 40
  c105 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 42
  c106 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 44
  c107 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45

structure Input1 (v : Nat → Prop) : Prop where
  c109 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 43 ∨ ¬ v 47
  c110 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 48
  c111 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 43 ∨ ¬ v 49
  c112 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45
  c113 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46
  c114 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 47
  c115 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 48
  c116 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 49
  c118 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 45 ∨ ¬ v 47
  c121 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 47
  c124 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 48
  c126 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 49
  c127 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 15 ∨ ¬ v 16
  c128 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 15 ∨ ¬ v 17
  c129 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18
  c130 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 19
  c131 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20
  c132 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21
  c133 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 17
  c134 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 18
  c135 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 19
  c136 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 20
  c137 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 21
  c138 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 18
  c139 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 17 ∨ ¬ v 19
  c141 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 21
  c142 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 19
  c143 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20
  c144 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 21
  c146 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 21
  c147 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 21
  c148 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 22 ∨ ¬ v 23
  c149 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24
  c150 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 25
  c151 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 26
  c152 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27
  c153 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 28
  c154 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 24
  c156 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 23 ∨ ¬ v 26
  c157 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 27
  c159 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 24 ∨ ¬ v 25
  c160 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 26
  c161 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 24 ∨ ¬ v 27
  c162 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28
  c163 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 25 ∨ ¬ v 26
  c165 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 28
  c166 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 27
  c167 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 26 ∨ ¬ v 28
  c169 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 29 ∨ ¬ v 30
  c170 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31
  c171 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32
  c172 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 33
  c173 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34
  c174 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 35
  c175 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 30 ∨ ¬ v 31
  c176 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 30 ∨ ¬ v 32
  c178 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 30 ∨ ¬ v 34
  c179 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 35
  c180 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32
  c181 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 33
  c182 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 34
  c183 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 35
  c184 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 33
  c185 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34
  c186 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 35
  c190 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 37
  c191 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38
  c192 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 39
  c193 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 40
  c194 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 41
  c195 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 36 ∨ ¬ v 42
  c196 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 38
  c200 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 42
  c201 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 39
  c202 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 40
  c204 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 42
  c210 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 42
  c211 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ ¬ v 44
  c212 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45
  c213 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46

structure Input2 (v : Nat → Prop) : Prop where
  c214 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 43 ∨ ¬ v 47
  c215 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 48
  c216 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 43 ∨ ¬ v 49
  c217 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 44 ∨ ¬ v 45
  c221 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 44 ∨ ¬ v 49
  c222 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46
  c223 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 45 ∨ ¬ v 47
  c225 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 45 ∨ ¬ v 49
  c226 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 47
  c232 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 23
  c233 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 24
  c234 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 25
  c235 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 26
  c237 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 28
  c238 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 24
  c239 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 25
  c240 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 26
  c241 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 27
  c242 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 28
  c244 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 26
  c245 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 27
  c246 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 28
  c247 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 26
  c249 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 28
  c250 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 27
  c251 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 28
  c253 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30
  c254 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 31
  c255 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32
  c256 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 33
  c258 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 35
  c259 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 30 ∨ ¬ v 31
  c260 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32
  c261 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 30 ∨ ¬ v 33
  c263 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 30 ∨ ¬ v 35
  c264 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 32
  c267 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 31 ∨ ¬ v 35
  c268 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 32 ∨ ¬ v 33
  c269 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34
  c270 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35
  c272 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 33 ∨ ¬ v 35
  c274 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 37
  c275 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 36 ∨ ¬ v 38
  c276 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 39
  c277 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 40
  c279 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 42
  c280 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 37 ∨ ¬ v 38
  c281 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 39
  c282 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 37 ∨ ¬ v 40
  c283 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 41
  c284 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 42
  c285 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 39
  c286 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 38 ∨ ¬ v 40
  c289 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 39 ∨ ¬ v 40
  c295 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44
  c296 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 43 ∨ ¬ v 45
  c297 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 46
  c298 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 43 ∨ ¬ v 47
  c301 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45
  c302 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 46
  c303 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 44 ∨ ¬ v 47
  c305 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 49
  c306 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 45 ∨ ¬ v 46
  c307 : ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 45 ∨ ¬ v 47
  c309 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 45 ∨ ¬ v 49
  c310 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 47
  c312 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 46 ∨ ¬ v 49
  c316 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 30
  c317 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 31
  c318 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 32
  c319 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 33
  c320 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 34
  c321 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 35
  c322 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 31
  c323 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 32
  c324 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 33
  c325 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 34
  c327 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 32
  c328 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 33
  c329 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 34

structure Input3 (v : Nat → Prop) : Prop where
  c330 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 35
  c331 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 33
  c332 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 34
  c333 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 35
  c334 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 34
  c335 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 35
  c336 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 35
  c337 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 37
  c338 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 38
  c339 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 36 ∨ ¬ v 39
  c340 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 36 ∨ ¬ v 40
  c342 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 42
  c343 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 38
  c345 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 40
  c346 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 41
  c348 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 39
  c349 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 40
  c352 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 40
  c355 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 41
  c356 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 40 ∨ ¬ v 42
  c358 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 44
  c359 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 45
  c360 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 43 ∨ ¬ v 46
  c361 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 47
  c363 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 43 ∨ ¬ v 49
  c364 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 45
  c366 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 47
  c369 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 45 ∨ ¬ v 46
  c370 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 47
  c372 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 49
  c373 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 47
  c376 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 47 ∨ ¬ v 48
  c379 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 37
  c380 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 38
  c381 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 39
  c382 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 40
  c383 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41
  c385 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 38
  c386 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 39
  c390 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39
  c391 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 40
  c392 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 41
  c394 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 40
  c395 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 41
  c396 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 42
  c397 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 41
  c398 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42
  c400 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 44
  c401 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 45
  c402 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 46
  c403 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 43 ∨ ¬ v 47
  c406 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 45
  c407 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 46
  c411 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 46
  c412 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 45 ∨ ¬ v 47
  c413 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 48
  c415 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 47
  c416 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 48
  c418 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 48
  c421 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 44
  c422 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 45
  c423 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 46
  c424 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 47
  c426 : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 49
  c427 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 45
  c431 : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 49
  c432 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46
  c433 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 47
  c436 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 47
  c439 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 48
  c451 : v 59 ∨ v 60 ∨ v 61 ∨ v 62
  c453 : ¬ v 59
  c460 : ¬ v 60 ∨ v 51
  c461 : ¬ v 60 ∨ ¬ v 52
  c462 : ¬ v 60 ∨ ¬ v 69 ∨ v 3
  c463 : ¬ v 60 ∨ ¬ v 70 ∨ v 15
  c466 : ¬ v 60 ∨ ¬ v 73 ∨ v 36
  c467 : ¬ v 60 ∨ ¬ v 74 ∨ v 43
  c468 : ¬ v 61 ∨ v 75
  c469 : ¬ v 61 ∨ ¬ v 76 ∨ v 3

structure Input4 (v : Nat → Prop) : Prop where
  c470 : ¬ v 61 ∨ ¬ v 77 ∨ v 15
  c471 : ¬ v 61 ∨ ¬ v 78 ∨ v 22
  c472 : ¬ v 61 ∨ ¬ v 79 ∨ v 29
  c473 : ¬ v 61 ∨ ¬ v 80 ∨ v 36
  c474 : ¬ v 61 ∨ ¬ v 81 ∨ v 43
  c477 : ¬ v 62 ∨ ¬ v 84 ∨ v 15
  c478 : ¬ v 62 ∨ ¬ v 85 ∨ v 22
  c479 : ¬ v 62 ∨ ¬ v 86 ∨ v 29
  c491 : v 89 ∨ v 90 ∨ v 91 ∨ v 92
  c493 : ¬ v 89
  c500 : ¬ v 90 ∨ v 69
  c501 : ¬ v 90 ∨ ¬ v 53
  c502 : ¬ v 90 ∨ ¬ v 51 ∨ v 2
  c503 : ¬ v 90 ∨ ¬ v 70 ∨ v 16
  c506 : ¬ v 90 ∨ ¬ v 73 ∨ v 37
  c507 : ¬ v 90 ∨ ¬ v 74 ∨ v 44
  c508 : ¬ v 91 ∨ v 76
  c509 : ¬ v 91 ∨ ¬ v 75 ∨ v 2
  c510 : ¬ v 91 ∨ ¬ v 77 ∨ v 16
  c511 : ¬ v 91 ∨ ¬ v 78 ∨ v 23
  c512 : ¬ v 91 ∨ ¬ v 79 ∨ v 30
  c513 : ¬ v 91 ∨ ¬ v 80 ∨ v 37
  c514 : ¬ v 91 ∨ ¬ v 81 ∨ v 44
  c515 : ¬ v 92 ∨ v 83
  c531 : v 93 ∨ v 94 ∨ v 95 ∨ v 96
  c533 : ¬ v 93
  c540 : ¬ v 94 ∨ v 70
  c541 : ¬ v 94 ∨ ¬ v 54
  c542 : ¬ v 94 ∨ ¬ v 51 ∨ v 5
  c543 : ¬ v 94 ∨ ¬ v 69 ∨ v 6
  c545 : ¬ v 94 ∨ ¬ v 72 ∨ v 31
  c548 : ¬ v 95 ∨ v 77
  c549 : ¬ v 95 ∨ ¬ v 75 ∨ v 5
  c550 : ¬ v 95 ∨ ¬ v 76 ∨ v 6
  c551 : ¬ v 95 ∨ ¬ v 78 ∨ v 24
  c552 : ¬ v 95 ∨ ¬ v 79 ∨ v 31
  c553 : ¬ v 95 ∨ ¬ v 80 ∨ v 38
  c554 : ¬ v 95 ∨ ¬ v 81 ∨ v 45
  c555 : ¬ v 96 ∨ v 84
  c558 : ¬ v 96 ∨ ¬ v 85 ∨ v 24
  c559 : ¬ v 96 ∨ ¬ v 86 ∨ v 31
  c560 : ¬ v 96 ∨ ¬ v 87 ∨ v 38
  c561 : ¬ v 96 ∨ ¬ v 88 ∨ v 45
  c571 : v 97 ∨ v 98 ∨ v 99 ∨ v 100
  c573 : ¬ v 97
  c581 : ¬ v 98 ∨ ¬ v 55
  c582 : ¬ v 98 ∨ ¬ v 51 ∨ v 7
  c583 : ¬ v 98 ∨ ¬ v 69 ∨ v 8
  c586 : ¬ v 98 ∨ ¬ v 73 ∨ v 39
  c588 : ¬ v 99 ∨ v 78
  c590 : ¬ v 99 ∨ ¬ v 76 ∨ v 8
  c591 : ¬ v 99 ∨ ¬ v 77 ∨ v 18
  c592 : ¬ v 99 ∨ ¬ v 79 ∨ v 32
  c593 : ¬ v 99 ∨ ¬ v 80 ∨ v 39
  c594 : ¬ v 99 ∨ ¬ v 81 ∨ v 46
  c595 : ¬ v 100 ∨ v 85
  c597 : ¬ v 100 ∨ ¬ v 83 ∨ v 8
  c598 : ¬ v 100 ∨ ¬ v 84 ∨ v 18
  c599 : ¬ v 100 ∨ ¬ v 86 ∨ v 32
  c600 : ¬ v 100 ∨ ¬ v 87 ∨ v 39
  c601 : ¬ v 100 ∨ ¬ v 88 ∨ v 46
  c611 : v 101 ∨ v 102 ∨ v 103 ∨ v 104
  c613 : ¬ v 101
  c620 : ¬ v 102 ∨ v 72
  c622 : ¬ v 102 ∨ ¬ v 51 ∨ v 9
  c628 : ¬ v 103 ∨ v 79
  c631 : ¬ v 103 ∨ ¬ v 77 ∨ v 19
  c632 : ¬ v 103 ∨ ¬ v 78 ∨ v 26
  c633 : ¬ v 103 ∨ ¬ v 80 ∨ v 40
  c634 : ¬ v 103 ∨ ¬ v 81 ∨ v 47
  c635 : ¬ v 104 ∨ v 86
  c637 : ¬ v 104 ∨ ¬ v 83 ∨ v 10
  c638 : ¬ v 104 ∨ ¬ v 84 ∨ v 19
  c639 : ¬ v 104 ∨ ¬ v 85 ∨ v 26
  c640 : ¬ v 104 ∨ ¬ v 87 ∨ v 40
  c641 : ¬ v 104 ∨ ¬ v 88 ∨ v 47
  c651 : ¬ v 105 ∨ v 106 ∨ v 107 ∨ v 108 ∨ v 109
  c653 : ¬ v 106
  c660 : ¬ v 107 ∨ v 73
  c661 : ¬ v 107 ∨ ¬ v 52

structure Input5 (v : Nat → Prop) : Prop where
  c662 : ¬ v 107 ∨ ¬ v 51 ∨ v 1
  c663 : ¬ v 107 ∨ ¬ v 69 ∨ v 3
  c667 : ¬ v 107 ∨ ¬ v 74 ∨ v 43
  c668 : ¬ v 108 ∨ v 80
  c669 : ¬ v 108 ∨ ¬ v 75 ∨ v 1
  c670 : ¬ v 108 ∨ ¬ v 76 ∨ v 3
  c671 : ¬ v 108 ∨ ¬ v 77 ∨ v 15
  c672 : ¬ v 108 ∨ ¬ v 78 ∨ v 22
  c673 : ¬ v 108 ∨ ¬ v 79 ∨ v 29
  c674 : ¬ v 108 ∨ ¬ v 81 ∨ v 43
  c675 : ¬ v 109 ∨ v 87
  c678 : ¬ v 109 ∨ ¬ v 84 ∨ v 15
  c679 : ¬ v 109 ∨ ¬ v 85 ∨ v 22
  c680 : ¬ v 109 ∨ ¬ v 86 ∨ v 29
  c681 : ¬ v 109 ∨ ¬ v 88 ∨ v 43
  c682 : ¬ v 110 ∨ v 111 ∨ v 112 ∨ v 113 ∨ v 114
  c684 : ¬ v 111
  c691 : ¬ v 112 ∨ v 73
  c692 : ¬ v 112 ∨ ¬ v 53
  c693 : ¬ v 112 ∨ ¬ v 51 ∨ v 2
  c694 : ¬ v 112 ∨ ¬ v 69 ∨ v 4
  c698 : ¬ v 112 ∨ ¬ v 74 ∨ v 44
  c699 : ¬ v 113 ∨ v 80
  c701 : ¬ v 113 ∨ ¬ v 76 ∨ v 4
  c702 : ¬ v 113 ∨ ¬ v 77 ∨ v 16
  c703 : ¬ v 113 ∨ ¬ v 78 ∨ v 23
  c704 : ¬ v 113 ∨ ¬ v 79 ∨ v 30
  c705 : ¬ v 113 ∨ ¬ v 81 ∨ v 44
  c706 : ¬ v 114 ∨ v 87
  c709 : ¬ v 114 ∨ ¬ v 84 ∨ v 16
  c710 : ¬ v 114 ∨ ¬ v 85 ∨ v 23
  c711 : ¬ v 114 ∨ ¬ v 86 ∨ v 30
  c712 : ¬ v 114 ∨ ¬ v 88 ∨ v 44
  c713 : ¬ v 115 ∨ v 116 ∨ v 117 ∨ v 118 ∨ v 119
  c715 : ¬ v 116
  c722 : ¬ v 117 ∨ v 73
  c723 : ¬ v 117 ∨ ¬ v 54
  c724 : ¬ v 117 ∨ ¬ v 51 ∨ v 5
  c725 : ¬ v 117 ∨ ¬ v 69 ∨ v 6
  c729 : ¬ v 117 ∨ ¬ v 74 ∨ v 45
  c730 : ¬ v 118 ∨ v 80
  c731 : ¬ v 118 ∨ ¬ v 75 ∨ v 5
  c732 : ¬ v 118 ∨ ¬ v 76 ∨ v 6
  c733 : ¬ v 118 ∨ ¬ v 77 ∨ v 17
  c734 : ¬ v 118 ∨ ¬ v 78 ∨ v 24
  c735 : ¬ v 118 ∨ ¬ v 79 ∨ v 31
  c736 : ¬ v 118 ∨ ¬ v 81 ∨ v 45
  c737 : ¬ v 119 ∨ v 87
  c740 : ¬ v 119 ∨ ¬ v 84 ∨ v 17
  c741 : ¬ v 119 ∨ ¬ v 85 ∨ v 24
  c742 : ¬ v 119 ∨ ¬ v 86 ∨ v 31
  c743 : ¬ v 119 ∨ ¬ v 88 ∨ v 45
  c744 : ¬ v 120 ∨ v 121 ∨ v 122 ∨ v 123 ∨ v 124
  c746 : ¬ v 121
  c753 : ¬ v 122 ∨ v 73
  c754 : ¬ v 122 ∨ ¬ v 55
  c755 : ¬ v 122 ∨ ¬ v 51 ∨ v 7
  c756 : ¬ v 122 ∨ ¬ v 69 ∨ v 8
  c757 : ¬ v 122 ∨ ¬ v 70 ∨ v 18
  c760 : ¬ v 122 ∨ ¬ v 74 ∨ v 46
  c761 : ¬ v 123 ∨ v 80
  c762 : ¬ v 123 ∨ ¬ v 75 ∨ v 7
  c763 : ¬ v 123 ∨ ¬ v 76 ∨ v 8
  c764 : ¬ v 123 ∨ ¬ v 77 ∨ v 18
  c765 : ¬ v 123 ∨ ¬ v 78 ∨ v 25
  c767 : ¬ v 123 ∨ ¬ v 81 ∨ v 46
  c768 : ¬ v 124 ∨ v 87
  c772 : ¬ v 124 ∨ ¬ v 85 ∨ v 25
  c773 : ¬ v 124 ∨ ¬ v 86 ∨ v 32
  c774 : ¬ v 124 ∨ ¬ v 88 ∨ v 46
  c775 : ¬ v 125 ∨ v 126 ∨ v 127 ∨ v 128 ∨ v 129
  c777 : ¬ v 126
  c784 : ¬ v 127 ∨ v 73
  c786 : ¬ v 127 ∨ ¬ v 51 ∨ v 9
  c787 : ¬ v 127 ∨ ¬ v 69 ∨ v 10
  c791 : ¬ v 127 ∨ ¬ v 74 ∨ v 47
  c792 : ¬ v 128 ∨ v 80
  c794 : ¬ v 128 ∨ ¬ v 76 ∨ v 10
  c795 : ¬ v 128 ∨ ¬ v 77 ∨ v 19
  c796 : ¬ v 128 ∨ ¬ v 78 ∨ v 26

structure Input6 (v : Nat → Prop) : Prop where
  c798 : ¬ v 128 ∨ ¬ v 81 ∨ v 47
  c799 : ¬ v 129 ∨ v 87
  c804 : ¬ v 129 ∨ ¬ v 86 ∨ v 33
  c805 : ¬ v 129 ∨ ¬ v 88 ∨ v 47
  c806 : ¬ v 130 ∨ v 131 ∨ v 132 ∨ v 133 ∨ v 134
  c808 : ¬ v 131
  c815 : ¬ v 132 ∨ v 73
  c816 : ¬ v 132 ∨ ¬ v 57
  c817 : ¬ v 132 ∨ ¬ v 51 ∨ v 11
  c818 : ¬ v 132 ∨ ¬ v 69 ∨ v 12
  c822 : ¬ v 132 ∨ ¬ v 74 ∨ v 48
  c824 : ¬ v 133
  c831 : ¬ v 134 ∨ v 87
  c834 : ¬ v 134 ∨ ¬ v 84 ∨ v 20
  c835 : ¬ v 134 ∨ ¬ v 85 ∨ v 27
  c836 : ¬ v 134 ∨ ¬ v 86 ∨ v 34
  c837 : ¬ v 134 ∨ ¬ v 88 ∨ v 48
  c838 : ¬ v 135 ∨ v 136 ∨ v 137 ∨ v 138 ∨ v 139
  c840 : ¬ v 136
  c847 : ¬ v 137 ∨ v 73
  c848 : ¬ v 137 ∨ ¬ v 58
  c849 : ¬ v 137 ∨ ¬ v 51 ∨ v 13
  c850 : ¬ v 137 ∨ ¬ v 69 ∨ v 14
  c854 : ¬ v 137 ∨ ¬ v 74 ∨ v 49
  c855 : ¬ v 138 ∨ v 80
  c856 : ¬ v 138 ∨ ¬ v 75 ∨ v 13
  c857 : ¬ v 138 ∨ ¬ v 76 ∨ v 14
  c858 : ¬ v 138 ∨ ¬ v 77 ∨ v 21
  c859 : ¬ v 138 ∨ ¬ v 78 ∨ v 28
  c860 : ¬ v 138 ∨ ¬ v 79 ∨ v 35
  c861 : ¬ v 138 ∨ ¬ v 81 ∨ v 49
  c863 : ¬ v 139
  c879 : ¬ v 140 ∨ v 141 ∨ v 142 ∨ v 143 ∨ v 144
  c881 : ¬ v 141
  c888 : ¬ v 142 ∨ v 74
  c889 : ¬ v 142 ∨ ¬ v 52
  c890 : ¬ v 142 ∨ ¬ v 51 ∨ v 1
  c895 : ¬ v 142 ∨ ¬ v 73 ∨ v 36
  c896 : ¬ v 143 ∨ v 81
  c897 : ¬ v 143 ∨ ¬ v 75 ∨ v 1
  c898 : ¬ v 143 ∨ ¬ v 76 ∨ v 3
  c899 : ¬ v 143 ∨ ¬ v 77 ∨ v 15
  c900 : ¬ v 143 ∨ ¬ v 78 ∨ v 22
  c901 : ¬ v 143 ∨ ¬ v 79 ∨ v 29
  c902 : ¬ v 143 ∨ ¬ v 80 ∨ v 36
  c903 : ¬ v 144 ∨ v 88
  c906 : ¬ v 144 ∨ ¬ v 84 ∨ v 15
  c907 : ¬ v 144 ∨ ¬ v 85 ∨ v 22
  c908 : ¬ v 144 ∨ ¬ v 86 ∨ v 29
  c909 : ¬ v 144 ∨ ¬ v 87 ∨ v 36
  c910 : ¬ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149
  c912 : ¬ v 146
  c919 : ¬ v 147 ∨ v 74
  c921 : ¬ v 147 ∨ ¬ v 51 ∨ v 2
  c922 : ¬ v 147 ∨ ¬ v 69 ∨ v 4
  c926 : ¬ v 147 ∨ ¬ v 73 ∨ v 37
  c927 : ¬ v 148 ∨ v 81
  c929 : ¬ v 148 ∨ ¬ v 76 ∨ v 4
  c930 : ¬ v 148 ∨ ¬ v 77 ∨ v 16
  c931 : ¬ v 148 ∨ ¬ v 78 ∨ v 23
  c932 : ¬ v 148 ∨ ¬ v 79 ∨ v 30
  c933 : ¬ v 148 ∨ ¬ v 80 ∨ v 37
  c934 : ¬ v 149 ∨ v 88
  c937 : ¬ v 149 ∨ ¬ v 84 ∨ v 16
  c938 : ¬ v 149 ∨ ¬ v 85 ∨ v 23
  c939 : ¬ v 149 ∨ ¬ v 86 ∨ v 30
  c940 : ¬ v 149 ∨ ¬ v 87 ∨ v 37
  c941 : ¬ v 150 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154
  c943 : ¬ v 151
  c950 : ¬ v 152 ∨ v 74
  c951 : ¬ v 152 ∨ ¬ v 54
  c952 : ¬ v 152 ∨ ¬ v 51 ∨ v 5
  c953 : ¬ v 152 ∨ ¬ v 69 ∨ v 6
  c954 : ¬ v 152 ∨ ¬ v 70 ∨ v 17
  c957 : ¬ v 152 ∨ ¬ v 73 ∨ v 38
  c958 : ¬ v 153 ∨ v 81
  c959 : ¬ v 153 ∨ ¬ v 75 ∨ v 5
  c960 : ¬ v 153 ∨ ¬ v 76 ∨ v 6
  c961 : ¬ v 153 ∨ ¬ v 77 ∨ v 17
  c962 : ¬ v 153 ∨ ¬ v 78 ∨ v 24

structure Input7 (v : Nat → Prop) : Prop where
  c963 : ¬ v 153 ∨ ¬ v 79 ∨ v 31
  c964 : ¬ v 153 ∨ ¬ v 80 ∨ v 38
  c965 : ¬ v 154 ∨ v 88
  c968 : ¬ v 154 ∨ ¬ v 84 ∨ v 17
  c969 : ¬ v 154 ∨ ¬ v 85 ∨ v 24
  c970 : ¬ v 154 ∨ ¬ v 86 ∨ v 31
  c971 : ¬ v 154 ∨ ¬ v 87 ∨ v 38
  c972 : ¬ v 155 ∨ v 156 ∨ v 157 ∨ v 158 ∨ v 159
  c974 : ¬ v 156
  c981 : ¬ v 157 ∨ v 74
  c982 : ¬ v 157 ∨ ¬ v 55
  c983 : ¬ v 157 ∨ ¬ v 51 ∨ v 7
  c984 : ¬ v 157 ∨ ¬ v 69 ∨ v 8
  c985 : ¬ v 157 ∨ ¬ v 70 ∨ v 18
  c988 : ¬ v 157 ∨ ¬ v 73 ∨ v 39
  c989 : ¬ v 158 ∨ v 81
  c990 : ¬ v 158 ∨ ¬ v 75 ∨ v 7
  c991 : ¬ v 158 ∨ ¬ v 76 ∨ v 8
  c992 : ¬ v 158 ∨ ¬ v 77 ∨ v 18
  c993 : ¬ v 158 ∨ ¬ v 78 ∨ v 25
  c995 : ¬ v 158 ∨ ¬ v 80 ∨ v 39
  c996 : ¬ v 159 ∨ v 88
  c1000 : ¬ v 159 ∨ ¬ v 85 ∨ v 25
  c1001 : ¬ v 159 ∨ ¬ v 86 ∨ v 32
  c1002 : ¬ v 159 ∨ ¬ v 87 ∨ v 39
  c1003 : ¬ v 160 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164
  c1005 : ¬ v 161
  c1012 : ¬ v 162 ∨ v 74
  c1013 : ¬ v 162 ∨ ¬ v 56
  c1014 : ¬ v 162 ∨ ¬ v 51 ∨ v 9
  c1015 : ¬ v 162 ∨ ¬ v 69 ∨ v 10
  c1019 : ¬ v 162 ∨ ¬ v 73 ∨ v 40
  c1020 : ¬ v 163 ∨ v 81
  c1021 : ¬ v 163 ∨ ¬ v 75 ∨ v 9
  c1022 : ¬ v 163 ∨ ¬ v 76 ∨ v 10
  c1023 : ¬ v 163 ∨ ¬ v 77 ∨ v 19
  c1024 : ¬ v 163 ∨ ¬ v 78 ∨ v 26
  c1025 : ¬ v 163 ∨ ¬ v 79 ∨ v 33
  c1026 : ¬ v 163 ∨ ¬ v 80 ∨ v 40
  c1027 : ¬ v 164 ∨ v 88
  c1032 : ¬ v 164 ∨ ¬ v 86 ∨ v 33
  c1033 : ¬ v 164 ∨ ¬ v 87 ∨ v 40
  c1034 : ¬ v 165 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169
  c1036 : ¬ v 166
  c1043 : ¬ v 167 ∨ v 74
  c1044 : ¬ v 167 ∨ ¬ v 57
  c1045 : ¬ v 167 ∨ ¬ v 51 ∨ v 11
  c1046 : ¬ v 167 ∨ ¬ v 69 ∨ v 12
  c1047 : ¬ v 167 ∨ ¬ v 70 ∨ v 20
  c1050 : ¬ v 167 ∨ ¬ v 73 ∨ v 41
  c1052 : ¬ v 168
  c1059 : ¬ v 169 ∨ v 88
  c1063 : ¬ v 169 ∨ ¬ v 85 ∨ v 27
  c1064 : ¬ v 169 ∨ ¬ v 86 ∨ v 34
  c1065 : ¬ v 169 ∨ ¬ v 87 ∨ v 41
  c1066 : ¬ v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174
  c1068 : ¬ v 171
  c1075 : ¬ v 172 ∨ v 74
  c1076 : ¬ v 172 ∨ ¬ v 58
  c1077 : ¬ v 172 ∨ ¬ v 51 ∨ v 13
  c1078 : ¬ v 172 ∨ ¬ v 69 ∨ v 14
  c1082 : ¬ v 172 ∨ ¬ v 73 ∨ v 42
  c1083 : ¬ v 173 ∨ v 81
  c1084 : ¬ v 173 ∨ ¬ v 75 ∨ v 13
  c1085 : ¬ v 173 ∨ ¬ v 76 ∨ v 14
  c1086 : ¬ v 173 ∨ ¬ v 77 ∨ v 21
  c1087 : ¬ v 173 ∨ ¬ v 78 ∨ v 28
  c1088 : ¬ v 173 ∨ ¬ v 79 ∨ v 35
  c1089 : ¬ v 173 ∨ ¬ v 80 ∨ v 42
  c1091 : ¬ v 174
  c1098 : v 175 ∨ v 52
  c1106 : v 176 ∨ v 177 ∨ v 178 ∨ v 179
  c1107 : ¬ v 176 ∨ v 175
  c1108 : ¬ v 176 ∨ ¬ v 51
  c1109 : ¬ v 176 ∨ ¬ v 69
  c1110 : ¬ v 176 ∨ ¬ v 70
  c1113 : ¬ v 176 ∨ ¬ v 73
  c1114 : ¬ v 176 ∨ ¬ v 74
  c1116 : ¬ v 176 ∨ ¬ v 181 ∨ v 5
  c1117 : ¬ v 176 ∨ ¬ v 182 ∨ v 7

structure Input8 (v : Nat → Prop) : Prop where
  c1118 : ¬ v 176 ∨ ¬ v 183 ∨ v 9
  c1121 : ¬ v 177 ∨ v 52
  c1122 : ¬ v 177 ∨ ¬ v 51
  c1124 : ¬ v 177 ∨ ¬ v 54 ∨ v 5
  c1125 : ¬ v 177 ∨ ¬ v 55 ∨ v 7
  c1127 : ¬ v 177 ∨ ¬ v 57 ∨ v 11
  c1128 : ¬ v 177 ∨ ¬ v 58 ∨ v 13
  c1129 : ¬ v 178 ∨ v 105
  c1130 : ¬ v 178 ∨ ¬ v 110 ∨ v 2
  c1131 : ¬ v 178 ∨ ¬ v 115 ∨ v 5
  c1132 : ¬ v 178 ∨ ¬ v 120 ∨ v 7
  c1133 : ¬ v 178 ∨ ¬ v 125 ∨ v 9
  c1134 : ¬ v 178 ∨ ¬ v 130 ∨ v 11
  c1135 : ¬ v 178 ∨ ¬ v 135 ∨ v 13
  c1136 : ¬ v 179 ∨ v 140
  c1137 : ¬ v 179 ∨ ¬ v 145 ∨ v 2
  c1138 : ¬ v 179 ∨ ¬ v 150 ∨ v 5
  c1139 : ¬ v 179 ∨ ¬ v 155 ∨ v 7
  c1140 : ¬ v 179 ∨ ¬ v 160 ∨ v 9
  c1141 : ¬ v 179 ∨ ¬ v 165 ∨ v 11
  c1142 : ¬ v 179 ∨ ¬ v 170 ∨ v 13
  c1151 : v 186 ∨ v 187 ∨ v 188 ∨ v 189
  c1152 : ¬ v 186 ∨ v 180
  c1153 : ¬ v 186 ∨ ¬ v 51
  c1154 : ¬ v 186 ∨ ¬ v 69
  c1155 : ¬ v 186 ∨ ¬ v 70
  c1158 : ¬ v 186 ∨ ¬ v 73
  c1159 : ¬ v 186 ∨ ¬ v 74
  c1161 : ¬ v 186 ∨ ¬ v 181 ∨ v 6
  c1162 : ¬ v 186 ∨ ¬ v 182 ∨ v 8
  c1163 : ¬ v 186 ∨ ¬ v 183 ∨ v 10
  c1166 : ¬ v 187 ∨ v 53
  c1167 : ¬ v 187 ∨ ¬ v 69
  c1168 : ¬ v 187 ∨ ¬ v 52 ∨ v 3
  c1169 : ¬ v 187 ∨ ¬ v 54 ∨ v 6
  c1170 : ¬ v 187 ∨ ¬ v 55 ∨ v 8
  c1171 : ¬ v 187 ∨ ¬ v 56 ∨ v 10
  c1172 : ¬ v 187 ∨ ¬ v 57 ∨ v 12
  c1173 : ¬ v 187 ∨ ¬ v 58 ∨ v 14
  c1174 : ¬ v 188 ∨ v 110
  c1175 : ¬ v 188 ∨ ¬ v 105 ∨ v 3
  c1176 : ¬ v 188 ∨ ¬ v 115 ∨ v 6
  c1177 : ¬ v 188 ∨ ¬ v 120 ∨ v 8
  c1178 : ¬ v 188 ∨ ¬ v 125 ∨ v 10
  c1179 : ¬ v 188 ∨ ¬ v 130 ∨ v 12
  c1180 : ¬ v 188 ∨ ¬ v 135 ∨ v 14
  c1181 : ¬ v 189 ∨ v 145
  c1182 : ¬ v 189 ∨ ¬ v 140 ∨ v 3
  c1183 : ¬ v 189 ∨ ¬ v 150 ∨ v 6
  c1184 : ¬ v 189 ∨ ¬ v 155 ∨ v 8
  c1185 : ¬ v 189 ∨ ¬ v 160 ∨ v 10
  c1186 : ¬ v 189 ∨ ¬ v 165 ∨ v 12
  c1187 : ¬ v 189 ∨ ¬ v 170 ∨ v 14
  c1188 : v 181 ∨ v 54
  c1196 : v 190 ∨ v 191 ∨ v 192 ∨ v 193
  c1197 : ¬ v 190 ∨ v 181
  c1198 : ¬ v 190 ∨ ¬ v 51
  c1199 : ¬ v 190 ∨ ¬ v 69
  c1200 : ¬ v 190 ∨ ¬ v 70
  c1203 : ¬ v 190 ∨ ¬ v 73
  c1204 : ¬ v 190 ∨ ¬ v 74
  c1205 : ¬ v 190 ∨ ¬ v 175 ∨ v 15
  c1207 : ¬ v 190 ∨ ¬ v 182 ∨ v 18
  c1208 : ¬ v 190 ∨ ¬ v 183 ∨ v 19
  c1211 : ¬ v 191 ∨ v 54
  c1212 : ¬ v 191 ∨ ¬ v 70
  c1213 : ¬ v 191 ∨ ¬ v 52 ∨ v 15
  c1214 : ¬ v 191 ∨ ¬ v 53 ∨ v 16
  c1215 : ¬ v 191 ∨ ¬ v 55 ∨ v 18
  c1216 : ¬ v 191 ∨ ¬ v 56 ∨ v 19
  c1217 : ¬ v 191 ∨ ¬ v 57 ∨ v 20
  c1218 : ¬ v 191 ∨ ¬ v 58 ∨ v 21
  c1219 : ¬ v 192 ∨ v 115
  c1220 : ¬ v 192 ∨ ¬ v 105 ∨ v 15
  c1221 : ¬ v 192 ∨ ¬ v 110 ∨ v 16
  c1222 : ¬ v 192 ∨ ¬ v 120 ∨ v 18
  c1223 : ¬ v 192 ∨ ¬ v 125 ∨ v 19
  c1224 : ¬ v 192 ∨ ¬ v 130 ∨ v 20
  c1225 : ¬ v 192 ∨ ¬ v 135 ∨ v 21
  c1226 : ¬ v 193 ∨ v 150

structure Input9 (v : Nat → Prop) : Prop where
  c1227 : ¬ v 193 ∨ ¬ v 140 ∨ v 15
  c1228 : ¬ v 193 ∨ ¬ v 145 ∨ v 16
  c1229 : ¬ v 193 ∨ ¬ v 155 ∨ v 18
  c1230 : ¬ v 193 ∨ ¬ v 160 ∨ v 19
  c1231 : ¬ v 193 ∨ ¬ v 165 ∨ v 20
  c1232 : ¬ v 193 ∨ ¬ v 170 ∨ v 21
  c1233 : v 182 ∨ v 55
  c1241 : v 194 ∨ v 195 ∨ v 196 ∨ v 197
  c1242 : ¬ v 194 ∨ v 182
  c1243 : ¬ v 194 ∨ ¬ v 51
  c1244 : ¬ v 194 ∨ ¬ v 69
  c1245 : ¬ v 194 ∨ ¬ v 70
  c1248 : ¬ v 194 ∨ ¬ v 73
  c1249 : ¬ v 194 ∨ ¬ v 74
  c1250 : ¬ v 194 ∨ ¬ v 175 ∨ v 22
  c1254 : ¬ v 194 ∨ ¬ v 184 ∨ v 27
  c1256 : ¬ v 195 ∨ v 55
  c1258 : ¬ v 195 ∨ ¬ v 52 ∨ v 22
  c1259 : ¬ v 195 ∨ ¬ v 53 ∨ v 23
  c1260 : ¬ v 195 ∨ ¬ v 54 ∨ v 24
  c1261 : ¬ v 195 ∨ ¬ v 56 ∨ v 26
  c1262 : ¬ v 195 ∨ ¬ v 57 ∨ v 27
  c1263 : ¬ v 195 ∨ ¬ v 58 ∨ v 28
  c1264 : ¬ v 196 ∨ v 120
  c1265 : ¬ v 196 ∨ ¬ v 105 ∨ v 22
  c1266 : ¬ v 196 ∨ ¬ v 110 ∨ v 23
  c1267 : ¬ v 196 ∨ ¬ v 115 ∨ v 24
  c1268 : ¬ v 196 ∨ ¬ v 125 ∨ v 26
  c1269 : ¬ v 196 ∨ ¬ v 130 ∨ v 27
  c1270 : ¬ v 196 ∨ ¬ v 135 ∨ v 28
  c1271 : ¬ v 197 ∨ v 155
  c1272 : ¬ v 197 ∨ ¬ v 140 ∨ v 22
  c1273 : ¬ v 197 ∨ ¬ v 145 ∨ v 23
  c1274 : ¬ v 197 ∨ ¬ v 150 ∨ v 24
  c1275 : ¬ v 197 ∨ ¬ v 160 ∨ v 26
  c1276 : ¬ v 197 ∨ ¬ v 165 ∨ v 27
  c1277 : ¬ v 197 ∨ ¬ v 170 ∨ v 28
  c1278 : v 183 ∨ v 56
  c1286 : v 198 ∨ v 199 ∨ v 200 ∨ v 201
  c1287 : ¬ v 198 ∨ v 183
  c1288 : ¬ v 198 ∨ ¬ v 51
  c1289 : ¬ v 198 ∨ ¬ v 69
  c1290 : ¬ v 198 ∨ ¬ v 70
  c1293 : ¬ v 198 ∨ ¬ v 73
  c1294 : ¬ v 198 ∨ ¬ v 74
  c1295 : ¬ v 198 ∨ ¬ v 175 ∨ v 29
  c1301 : ¬ v 199 ∨ v 56
  c1303 : ¬ v 199 ∨ ¬ v 52 ∨ v 29
  c1304 : ¬ v 199 ∨ ¬ v 53 ∨ v 30
  c1305 : ¬ v 199 ∨ ¬ v 54 ∨ v 31
  c1306 : ¬ v 199 ∨ ¬ v 55 ∨ v 32
  c1307 : ¬ v 199 ∨ ¬ v 57 ∨ v 34
  c1308 : ¬ v 199 ∨ ¬ v 58 ∨ v 35
  c1309 : ¬ v 200 ∨ v 125
  c1310 : ¬ v 200 ∨ ¬ v 105 ∨ v 29
  c1311 : ¬ v 200 ∨ ¬ v 110 ∨ v 30
  c1312 : ¬ v 200 ∨ ¬ v 115 ∨ v 31
  c1314 : ¬ v 200 ∨ ¬ v 130 ∨ v 34
  c1315 : ¬ v 200 ∨ ¬ v 135 ∨ v 35
  c1316 : ¬ v 201 ∨ v 160
  c1317 : ¬ v 201 ∨ ¬ v 140 ∨ v 29
  c1318 : ¬ v 201 ∨ ¬ v 145 ∨ v 30
  c1319 : ¬ v 201 ∨ ¬ v 150 ∨ v 31
  c1320 : ¬ v 201 ∨ ¬ v 155 ∨ v 32
  c1321 : ¬ v 201 ∨ ¬ v 165 ∨ v 34
  c1322 : ¬ v 201 ∨ ¬ v 170 ∨ v 35
  c1331 : ¬ v 75 ∨ v 202 ∨ v 203 ∨ v 204 ∨ v 205
  c1332 : ¬ v 202 ∨ v 184
  c1333 : ¬ v 202 ∨ ¬ v 51
  c1338 : ¬ v 202 ∨ ¬ v 73
  c1339 : ¬ v 202 ∨ ¬ v 74
  c1340 : ¬ v 202 ∨ ¬ v 175 ∨ v 1
  c1342 : ¬ v 202 ∨ ¬ v 181 ∨ v 5
  c1343 : ¬ v 202 ∨ ¬ v 182 ∨ v 7
  c1344 : ¬ v 202 ∨ ¬ v 183 ∨ v 9
  c1346 : ¬ v 203 ∨ v 57
  c1347 : ¬ v 203 ∨ ¬ v 51
  c1348 : ¬ v 203 ∨ ¬ v 52 ∨ v 1
  c1350 : ¬ v 203 ∨ ¬ v 54 ∨ v 5
  c1351 : ¬ v 203 ∨ ¬ v 55 ∨ v 7

structure Input10 (v : Nat → Prop) : Prop where
  c1352 : ¬ v 203 ∨ ¬ v 56 ∨ v 9
  c1353 : ¬ v 203 ∨ ¬ v 58 ∨ v 13
  c1354 : ¬ v 204 ∨ v 130
  c1355 : ¬ v 204 ∨ ¬ v 105 ∨ v 1
  c1358 : ¬ v 204 ∨ ¬ v 120 ∨ v 7
  c1359 : ¬ v 204 ∨ ¬ v 125 ∨ v 9
  c1360 : ¬ v 204 ∨ ¬ v 135 ∨ v 13
  c1361 : ¬ v 205 ∨ v 165
  c1362 : ¬ v 205 ∨ ¬ v 140 ∨ v 1
  c1364 : ¬ v 205 ∨ ¬ v 150 ∨ v 5
  c1366 : ¬ v 205 ∨ ¬ v 160 ∨ v 9
  c1367 : ¬ v 205 ∨ ¬ v 170 ∨ v 13
  c1368 : ¬ v 76 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209
  c1370 : ¬ v 206 ∨ ¬ v 51
  c1371 : ¬ v 206 ∨ ¬ v 69
  c1375 : ¬ v 206 ∨ ¬ v 73
  c1376 : ¬ v 206 ∨ ¬ v 74
  c1378 : ¬ v 206 ∨ ¬ v 180 ∨ v 4
  c1379 : ¬ v 206 ∨ ¬ v 181 ∨ v 6
  c1380 : ¬ v 206 ∨ ¬ v 182 ∨ v 8
  c1381 : ¬ v 206 ∨ ¬ v 183 ∨ v 10
  c1383 : ¬ v 207 ∨ v 57
  c1384 : ¬ v 207 ∨ ¬ v 69
  c1386 : ¬ v 207 ∨ ¬ v 53 ∨ v 4
  c1387 : ¬ v 207 ∨ ¬ v 54 ∨ v 6
  c1388 : ¬ v 207 ∨ ¬ v 55 ∨ v 8
  c1389 : ¬ v 207 ∨ ¬ v 56 ∨ v 10
  c1390 : ¬ v 207 ∨ ¬ v 58 ∨ v 14
  c1391 : ¬ v 208 ∨ v 130
  c1392 : ¬ v 208 ∨ ¬ v 105 ∨ v 3
  c1393 : ¬ v 208 ∨ ¬ v 110 ∨ v 4
  c1395 : ¬ v 208 ∨ ¬ v 120 ∨ v 8
  c1396 : ¬ v 208 ∨ ¬ v 125 ∨ v 10
  c1397 : ¬ v 208 ∨ ¬ v 135 ∨ v 14
  c1398 : ¬ v 209 ∨ v 165
  c1399 : ¬ v 209 ∨ ¬ v 140 ∨ v 3
  c1400 : ¬ v 209 ∨ ¬ v 145 ∨ v 4
  c1401 : ¬ v 209 ∨ ¬ v 150 ∨ v 6
  c1402 : ¬ v 209 ∨ ¬ v 155 ∨ v 8
  c1403 : ¬ v 209 ∨ ¬ v 160 ∨ v 10
  c1404 : ¬ v 209 ∨ ¬ v 170 ∨ v 14
  c1405 : ¬ v 77 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213
  c1407 : ¬ v 210 ∨ ¬ v 51
  c1408 : ¬ v 210 ∨ ¬ v 69
  c1412 : ¬ v 210 ∨ ¬ v 73
  c1420 : ¬ v 211 ∨ v 57
  c1424 : ¬ v 211 ∨ ¬ v 54 ∨ v 17
  c1425 : ¬ v 211 ∨ ¬ v 55 ∨ v 18
  c1426 : ¬ v 211 ∨ ¬ v 56 ∨ v 19
  c1427 : ¬ v 211 ∨ ¬ v 58 ∨ v 21
  c1428 : ¬ v 212 ∨ v 130
  c1429 : ¬ v 212 ∨ ¬ v 105 ∨ v 15
  c1430 : ¬ v 212 ∨ ¬ v 110 ∨ v 16
  c1431 : ¬ v 212 ∨ ¬ v 115 ∨ v 17
  c1432 : ¬ v 212 ∨ ¬ v 120 ∨ v 18
  c1433 : ¬ v 212 ∨ ¬ v 125 ∨ v 19
  c1434 : ¬ v 212 ∨ ¬ v 135 ∨ v 21
  c1435 : ¬ v 213 ∨ v 165
  c1436 : ¬ v 213 ∨ ¬ v 140 ∨ v 15
  c1437 : ¬ v 213 ∨ ¬ v 145 ∨ v 16
  c1438 : ¬ v 213 ∨ ¬ v 150 ∨ v 17
  c1439 : ¬ v 213 ∨ ¬ v 155 ∨ v 18
  c1440 : ¬ v 213 ∨ ¬ v 160 ∨ v 19
  c1441 : ¬ v 213 ∨ ¬ v 170 ∨ v 21
  c1442 : ¬ v 78 ∨ v 214 ∨ v 215 ∨ v 216 ∨ v 217
  c1444 : ¬ v 214 ∨ ¬ v 51
  c1445 : ¬ v 214 ∨ ¬ v 69
  c1449 : ¬ v 214 ∨ ¬ v 73
  c1457 : ¬ v 215 ∨ v 57
  c1462 : ¬ v 215 ∨ ¬ v 55 ∨ v 25
  c1463 : ¬ v 215 ∨ ¬ v 56 ∨ v 26
  c1465 : ¬ v 216 ∨ v 130
  c1466 : ¬ v 216 ∨ ¬ v 105 ∨ v 22
  c1467 : ¬ v 216 ∨ ¬ v 110 ∨ v 23
  c1469 : ¬ v 216 ∨ ¬ v 120 ∨ v 25
  c1470 : ¬ v 216 ∨ ¬ v 125 ∨ v 26
  c1471 : ¬ v 216 ∨ ¬ v 135 ∨ v 28
  c1472 : ¬ v 217 ∨ v 165
  c1473 : ¬ v 217 ∨ ¬ v 140 ∨ v 22
  c1474 : ¬ v 217 ∨ ¬ v 145 ∨ v 23

structure Input11 (v : Nat → Prop) : Prop where
  c1475 : ¬ v 217 ∨ ¬ v 150 ∨ v 24
  c1476 : ¬ v 217 ∨ ¬ v 155 ∨ v 25
  c1477 : ¬ v 217 ∨ ¬ v 160 ∨ v 26
  c1478 : ¬ v 217 ∨ ¬ v 170 ∨ v 28
  c1479 : ¬ v 79 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221
  c1481 : ¬ v 218 ∨ ¬ v 51
  c1482 : ¬ v 218 ∨ ¬ v 69
  c1486 : ¬ v 218 ∨ ¬ v 73
  c1494 : ¬ v 219 ∨ v 57
  c1500 : ¬ v 219 ∨ ¬ v 56 ∨ v 33
  c1501 : ¬ v 219 ∨ ¬ v 58 ∨ v 35
  c1502 : ¬ v 220 ∨ v 130
  c1503 : ¬ v 220 ∨ ¬ v 105 ∨ v 29
  c1504 : ¬ v 220 ∨ ¬ v 110 ∨ v 30
  c1508 : ¬ v 220 ∨ ¬ v 135 ∨ v 35
  c1509 : ¬ v 221 ∨ v 165
  c1510 : ¬ v 221 ∨ ¬ v 140 ∨ v 29
  c1511 : ¬ v 221 ∨ ¬ v 145 ∨ v 30
  c1512 : ¬ v 221 ∨ ¬ v 150 ∨ v 31
  c1514 : ¬ v 221 ∨ ¬ v 160 ∨ v 33
  c1515 : ¬ v 221 ∨ ¬ v 170 ∨ v 35
  c1516 : ¬ v 80 ∨ v 222 ∨ v 223 ∨ v 224 ∨ v 225
  c1518 : ¬ v 222 ∨ ¬ v 51
  c1519 : ¬ v 222 ∨ ¬ v 69
  c1523 : ¬ v 222 ∨ ¬ v 73
  c1531 : ¬ v 223 ∨ v 57
  c1532 : ¬ v 223 ∨ ¬ v 73
  c1535 : ¬ v 223 ∨ ¬ v 54 ∨ v 38
  c1536 : ¬ v 223 ∨ ¬ v 55 ∨ v 39
  c1537 : ¬ v 223 ∨ ¬ v 56 ∨ v 40
  c1538 : ¬ v 223 ∨ ¬ v 58 ∨ v 42
  c1540 : ¬ v 224
  c1547 : ¬ v 225 ∨ v 165
  c1548 : ¬ v 225 ∨ ¬ v 140 ∨ v 36
  c1549 : ¬ v 225 ∨ ¬ v 145 ∨ v 37
  c1550 : ¬ v 225 ∨ ¬ v 150 ∨ v 38
  c1551 : ¬ v 225 ∨ ¬ v 155 ∨ v 39
  c1552 : ¬ v 225 ∨ ¬ v 160 ∨ v 40
  c1553 : ¬ v 225 ∨ ¬ v 170 ∨ v 42
  c1554 : ¬ v 81 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229
  c1556 : ¬ v 226 ∨ ¬ v 51
  c1557 : ¬ v 226 ∨ ¬ v 69
  c1561 : ¬ v 226 ∨ ¬ v 73
  c1569 : ¬ v 227 ∨ v 57
  c1570 : ¬ v 227 ∨ ¬ v 74
  c1573 : ¬ v 227 ∨ ¬ v 54 ∨ v 45
  c1574 : ¬ v 227 ∨ ¬ v 55 ∨ v 46
  c1575 : ¬ v 227 ∨ ¬ v 56 ∨ v 47
  c1576 : ¬ v 227 ∨ ¬ v 58 ∨ v 49
  c1577 : ¬ v 228 ∨ v 130
  c1578 : ¬ v 228 ∨ ¬ v 105 ∨ v 43
  c1580 : ¬ v 228 ∨ ¬ v 115 ∨ v 45
  c1581 : ¬ v 228 ∨ ¬ v 120 ∨ v 46
  c1582 : ¬ v 228 ∨ ¬ v 125 ∨ v 47
  c1583 : ¬ v 228 ∨ ¬ v 135 ∨ v 49
  c1585 : ¬ v 229
  c1674 : ¬ v 84 ∨ v 238 ∨ v 239 ∨ v 240 ∨ v 241
  c1676 : ¬ v 238 ∨ ¬ v 51
  c1677 : ¬ v 238 ∨ ¬ v 69
  c1681 : ¬ v 238 ∨ ¬ v 73
  c1689 : ¬ v 239 ∨ v 58
  c1691 : ¬ v 239 ∨ ¬ v 52 ∨ v 15
  c1692 : ¬ v 239 ∨ ¬ v 53 ∨ v 16
  c1693 : ¬ v 239 ∨ ¬ v 54 ∨ v 17
  c1694 : ¬ v 239 ∨ ¬ v 55 ∨ v 18
  c1696 : ¬ v 239 ∨ ¬ v 57 ∨ v 20
  c1697 : ¬ v 240 ∨ v 135
  c1698 : ¬ v 240 ∨ ¬ v 105 ∨ v 15
  c1699 : ¬ v 240 ∨ ¬ v 110 ∨ v 16
  c1700 : ¬ v 240 ∨ ¬ v 115 ∨ v 17
  c1703 : ¬ v 240 ∨ ¬ v 130 ∨ v 20
  c1704 : ¬ v 241 ∨ v 170
  c1705 : ¬ v 241 ∨ ¬ v 140 ∨ v 15
  c1706 : ¬ v 241 ∨ ¬ v 145 ∨ v 16
  c1707 : ¬ v 241 ∨ ¬ v 150 ∨ v 17
  c1710 : ¬ v 241 ∨ ¬ v 165 ∨ v 20
  c1711 : ¬ v 85 ∨ v 242 ∨ v 243 ∨ v 244 ∨ v 245
  c1713 : ¬ v 242 ∨ ¬ v 51
  c1714 : ¬ v 242 ∨ ¬ v 69
  c1715 : ¬ v 242 ∨ ¬ v 70

structure Input12 (v : Nat → Prop) : Prop where
  c1718 : ¬ v 242 ∨ ¬ v 73
  c1719 : ¬ v 242 ∨ ¬ v 74
  c1720 : ¬ v 242 ∨ ¬ v 175 ∨ v 22
  c1721 : ¬ v 242 ∨ ¬ v 180 ∨ v 23
  c1722 : ¬ v 242 ∨ ¬ v 181 ∨ v 24
  c1723 : ¬ v 242 ∨ ¬ v 182 ∨ v 25
  c1726 : ¬ v 243 ∨ v 58
  c1728 : ¬ v 243 ∨ ¬ v 52 ∨ v 22
  c1729 : ¬ v 243 ∨ ¬ v 53 ∨ v 23
  c1730 : ¬ v 243 ∨ ¬ v 54 ∨ v 24
  c1731 : ¬ v 243 ∨ ¬ v 55 ∨ v 25
  c1733 : ¬ v 243 ∨ ¬ v 57 ∨ v 27
  c1734 : ¬ v 244 ∨ v 135
  c1735 : ¬ v 244 ∨ ¬ v 105 ∨ v 22
  c1736 : ¬ v 244 ∨ ¬ v 110 ∨ v 23
  c1737 : ¬ v 244 ∨ ¬ v 115 ∨ v 24
  c1738 : ¬ v 244 ∨ ¬ v 120 ∨ v 25
  c1739 : ¬ v 244 ∨ ¬ v 125 ∨ v 26
  c1740 : ¬ v 244 ∨ ¬ v 130 ∨ v 27
  c1741 : ¬ v 245 ∨ v 170
  c1742 : ¬ v 245 ∨ ¬ v 140 ∨ v 22
  c1743 : ¬ v 245 ∨ ¬ v 145 ∨ v 23
  c1744 : ¬ v 245 ∨ ¬ v 150 ∨ v 24
  c1745 : ¬ v 245 ∨ ¬ v 155 ∨ v 25
  c1747 : ¬ v 245 ∨ ¬ v 165 ∨ v 27
  c1748 : ¬ v 86 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249
  c1750 : ¬ v 246 ∨ ¬ v 51
  c1751 : ¬ v 246 ∨ ¬ v 69
  c1752 : ¬ v 246 ∨ ¬ v 70
  c1755 : ¬ v 246 ∨ ¬ v 73
  c1756 : ¬ v 246 ∨ ¬ v 74
  c1757 : ¬ v 246 ∨ ¬ v 175 ∨ v 29
  c1758 : ¬ v 246 ∨ ¬ v 180 ∨ v 30
  c1759 : ¬ v 246 ∨ ¬ v 181 ∨ v 31
  c1761 : ¬ v 246 ∨ ¬ v 183 ∨ v 33
  c1763 : ¬ v 247 ∨ v 58
  c1764 : ¬ v 247 ∨ ¬ v 72
  c1765 : ¬ v 247 ∨ ¬ v 52 ∨ v 29
  c1766 : ¬ v 247 ∨ ¬ v 53 ∨ v 30
  c1767 : ¬ v 247 ∨ ¬ v 54 ∨ v 31
  c1768 : ¬ v 247 ∨ ¬ v 55 ∨ v 32
  c1769 : ¬ v 247 ∨ ¬ v 56 ∨ v 33
  c1770 : ¬ v 247 ∨ ¬ v 57 ∨ v 34
  c1771 : ¬ v 248 ∨ v 135
  c1772 : ¬ v 248 ∨ ¬ v 105 ∨ v 29
  c1773 : ¬ v 248 ∨ ¬ v 110 ∨ v 30
  c1774 : ¬ v 248 ∨ ¬ v 115 ∨ v 31
  c1776 : ¬ v 248 ∨ ¬ v 125 ∨ v 33
  c1777 : ¬ v 248 ∨ ¬ v 130 ∨ v 34
  c1778 : ¬ v 249 ∨ v 170
  c1779 : ¬ v 249 ∨ ¬ v 140 ∨ v 29
  c1780 : ¬ v 249 ∨ ¬ v 145 ∨ v 30
  c1781 : ¬ v 249 ∨ ¬ v 150 ∨ v 31
  c1782 : ¬ v 249 ∨ ¬ v 155 ∨ v 32
  c1783 : ¬ v 249 ∨ ¬ v 160 ∨ v 33
  c1784 : ¬ v 249 ∨ ¬ v 165 ∨ v 34
  c1785 : ¬ v 87 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253
  c1787 : ¬ v 250 ∨ ¬ v 51
  c1788 : ¬ v 250 ∨ ¬ v 69
  c1792 : ¬ v 250 ∨ ¬ v 73
  c1800 : ¬ v 251 ∨ v 58
  c1801 : ¬ v 251 ∨ ¬ v 73
  c1803 : ¬ v 251 ∨ ¬ v 53 ∨ v 37
  c1804 : ¬ v 251 ∨ ¬ v 54 ∨ v 38
  c1805 : ¬ v 251 ∨ ¬ v 55 ∨ v 39
  c1806 : ¬ v 251 ∨ ¬ v 56 ∨ v 40
  c1807 : ¬ v 251 ∨ ¬ v 57 ∨ v 41
  c1809 : ¬ v 252
  c1816 : ¬ v 253 ∨ v 170
  c1817 : ¬ v 253 ∨ ¬ v 140 ∨ v 36
  c1818 : ¬ v 253 ∨ ¬ v 145 ∨ v 37
  c1819 : ¬ v 253 ∨ ¬ v 150 ∨ v 38
  c1820 : ¬ v 253 ∨ ¬ v 155 ∨ v 39
  c1821 : ¬ v 253 ∨ ¬ v 160 ∨ v 40
  c1822 : ¬ v 253 ∨ ¬ v 165 ∨ v 41
  c1823 : ¬ v 88 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257
  c1825 : ¬ v 254 ∨ ¬ v 51
  c1830 : ¬ v 254 ∨ ¬ v 73
  c1838 : ¬ v 255 ∨ v 58
  c1839 : ¬ v 255 ∨ ¬ v 74

structure Input13 (v : Nat → Prop) : Prop where
  c1841 : ¬ v 255 ∨ ¬ v 53 ∨ v 44
  c1842 : ¬ v 255 ∨ ¬ v 54 ∨ v 45
  c1843 : ¬ v 255 ∨ ¬ v 55 ∨ v 46
  c1844 : ¬ v 255 ∨ ¬ v 56 ∨ v 47
  c1845 : ¬ v 255 ∨ ¬ v 57 ∨ v 48
  c1846 : ¬ v 256 ∨ v 135
  c1847 : ¬ v 256 ∨ ¬ v 105 ∨ v 43
  c1848 : ¬ v 256 ∨ ¬ v 110 ∨ v 44
  c1849 : ¬ v 256 ∨ ¬ v 115 ∨ v 45
  c1850 : ¬ v 256 ∨ ¬ v 120 ∨ v 46
  c1852 : ¬ v 256 ∨ ¬ v 130 ∨ v 48
  c1854 : ¬ v 257
  c1871 : ¬ v 60 ∨ ¬ v 90 ∨ ¬ v 178 ∨ ¬ v 187
  c1872 : ¬ v 60 ∨ ¬ v 90 ∨ ¬ v 179 ∨ ¬ v 187
  c1873 : ¬ v 60 ∨ ¬ v 90 ∨ ¬ v 179 ∨ ¬ v 188
  c1875 : ¬ v 61 ∨ ¬ v 90
  c1876 : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 177 ∨ ¬ v 186
  c1877 : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 178 ∨ ¬ v 186
  c1878 : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 179 ∨ ¬ v 186
  c1879 : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 178 ∨ ¬ v 187
  c1880 : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 179 ∨ ¬ v 187
  c1881 : ¬ v 61 ∨ ¬ v 91 ∨ ¬ v 179 ∨ ¬ v 188
  c1883 : ¬ v 62 ∨ ¬ v 90
  c1884 : ¬ v 62 ∨ ¬ v 91
  c1901 : ¬ v 60 ∨ ¬ v 94 ∨ ¬ v 178 ∨ ¬ v 191
  c1902 : ¬ v 60 ∨ ¬ v 94 ∨ ¬ v 179 ∨ ¬ v 191
  c1903 : ¬ v 60 ∨ ¬ v 94 ∨ ¬ v 179 ∨ ¬ v 192
  c1905 : ¬ v 61 ∨ ¬ v 94
  c1906 : ¬ v 61 ∨ ¬ v 95 ∨ ¬ v 177 ∨ ¬ v 190
  c1907 : ¬ v 61 ∨ ¬ v 95 ∨ ¬ v 178 ∨ ¬ v 190
  c1908 : ¬ v 61 ∨ ¬ v 95 ∨ ¬ v 179 ∨ ¬ v 190
  c1909 : ¬ v 61 ∨ ¬ v 95 ∨ ¬ v 178 ∨ ¬ v 191
  c1910 : ¬ v 61 ∨ ¬ v 95 ∨ ¬ v 179 ∨ ¬ v 191
  c1911 : ¬ v 61 ∨ ¬ v 95 ∨ ¬ v 179 ∨ ¬ v 192
  c1913 : ¬ v 62 ∨ ¬ v 94
  c1914 : ¬ v 62 ∨ ¬ v 95
  c1944 : ¬ v 62 ∨ ¬ v 99
  c1993 : ¬ v 90 ∨ ¬ v 94 ∨ ¬ v 189 ∨ ¬ v 192
  c1995 : ¬ v 91 ∨ ¬ v 94
  c1996 : ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 187 ∨ ¬ v 190
  c1997 : ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 188 ∨ ¬ v 190
  c1998 : ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 189 ∨ ¬ v 190
  c1999 : ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 188 ∨ ¬ v 191
  c2000 : ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 189 ∨ ¬ v 191
  c2001 : ¬ v 91 ∨ ¬ v 95 ∨ ¬ v 189 ∨ ¬ v 192
  c2003 : ¬ v 92 ∨ ¬ v 94
  c2004 : ¬ v 92 ∨ ¬ v 95
  c2025 : ¬ v 91 ∨ ¬ v 98
  c2026 : ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 187 ∨ ¬ v 194
  c2029 : ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 188 ∨ ¬ v 195
  c2030 : ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 189 ∨ ¬ v 195
  c2031 : ¬ v 91 ∨ ¬ v 99 ∨ ¬ v 189 ∨ ¬ v 196
  c2033 : ¬ v 92 ∨ ¬ v 98
  c2034 : ¬ v 92 ∨ ¬ v 99
  c2055 : ¬ v 91 ∨ ¬ v 102
  c2063 : ¬ v 92 ∨ ¬ v 102
  c2064 : ¬ v 92 ∨ ¬ v 103
  c2085 : ¬ v 95 ∨ ¬ v 98
  c2086 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 191 ∨ ¬ v 194
  c2089 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 192 ∨ ¬ v 195
  c2090 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 193 ∨ ¬ v 195
  c2091 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 193 ∨ ¬ v 196
  c2093 : ¬ v 96 ∨ ¬ v 98
  c2094 : ¬ v 96 ∨ ¬ v 99
  c2095 : ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 191 ∨ ¬ v 194
  c2098 : ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 192 ∨ ¬ v 195
  c2099 : ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 193 ∨ ¬ v 195
  c2100 : ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 193 ∨ ¬ v 196
  c2115 : ¬ v 95 ∨ ¬ v 102
  c2119 : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 192 ∨ ¬ v 199
  c2120 : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 193 ∨ ¬ v 199
  c2121 : ¬ v 95 ∨ ¬ v 103 ∨ ¬ v 193 ∨ ¬ v 200
  c2123 : ¬ v 96 ∨ ¬ v 102
  c2124 : ¬ v 96 ∨ ¬ v 103
  c2125 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 191 ∨ ¬ v 198
  c2126 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 192 ∨ ¬ v 198
  c2127 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 193 ∨ ¬ v 198
  c2128 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 192 ∨ ¬ v 199
  c2129 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 193 ∨ ¬ v 199
  c2130 : ¬ v 96 ∨ ¬ v 104 ∨ ¬ v 193 ∨ ¬ v 200

structure Input14 (v : Nat → Prop) : Prop where
  c2145 : ¬ v 99 ∨ ¬ v 102
  c2149 : ¬ v 99 ∨ ¬ v 103 ∨ ¬ v 196 ∨ ¬ v 199
  c2150 : ¬ v 99 ∨ ¬ v 103 ∨ ¬ v 197 ∨ ¬ v 199
  c2151 : ¬ v 99 ∨ ¬ v 103 ∨ ¬ v 197 ∨ ¬ v 200
  c2153 : ¬ v 100 ∨ ¬ v 102
  c2154 : ¬ v 100 ∨ ¬ v 103
  c2155 : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 195 ∨ ¬ v 198
  c2156 : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 196 ∨ ¬ v 198
  c2157 : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 197 ∨ ¬ v 198
  c2158 : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 196 ∨ ¬ v 199
  c2159 : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 197 ∨ ¬ v 199
  c2160 : ¬ v 100 ∨ ¬ v 104 ∨ ¬ v 197 ∨ ¬ v 200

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

end Cached8101.FiveSquare
