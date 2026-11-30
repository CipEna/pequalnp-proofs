import PEqualNP.Defs

namespace Cached8101.SNTrace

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

theorem u15x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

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

theorem u17x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => rest))))))))))))))))))))))))))))))))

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

theorem u18x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p17 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => rest))))))))))))))))))))))))))))))))))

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

theorem u19x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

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

theorem u20x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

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

theorem u21x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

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

theorem u22x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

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

theorem u23x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (n22 rest)))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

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

theorem u25x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (n24 rest)))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (n25 rest)))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p17 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (n26 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p16 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (n27 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (n28 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (Or.elim rest n29 (fun rest => (n30 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c4 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10
  c5 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12
  c6 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 14
  c7 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 3 ∨ ¬ v 16
  c8 : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 18
  c9 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6
  c10 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8
  c11 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10
  c12 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12
  c13 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 14
  c14 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 4 ∨ ¬ v 16
  c15 : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 4 ∨ ¬ v 18
  c16 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c17 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c18 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c19 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c20 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 16
  c21 : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 18
  c22 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10
  c23 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12
  c24 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 14
  c25 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 8 ∨ ¬ v 16
  c26 : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 18
  c27 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12
  c28 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 14
  c29 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 10 ∨ ¬ v 16
  c30 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 10 ∨ ¬ v 18
  c31 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 12 ∨ ¬ v 14
  c32 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 16
  c33 : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 12 ∨ ¬ v 18
  c34 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 16
  c35 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 14 ∨ ¬ v 18
  c36 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 16 ∨ ¬ v 18
  c37 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 20
  c38 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 21
  c39 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 19 ∨ ¬ v 22
  c40 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 19 ∨ ¬ v 23
  c41 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 24
  c42 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 25
  c43 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 26
  c44 : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 27
  c45 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21
  c46 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 22
  c47 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 23
  c48 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 20 ∨ ¬ v 24
  c49 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 25
  c50 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 26
  c51 : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 27
  c52 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 21 ∨ ¬ v 22
  c53 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 23
  c54 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 21 ∨ ¬ v 24
  c55 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 25
  c56 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 26
  c57 : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 27
  c58 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 23
  c59 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 24
  c60 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 25
  c61 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 26
  c62 : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 27
  c63 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 24
  c64 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 25
  c65 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 23 ∨ ¬ v 26
  c66 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 27
  c67 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 25
  c68 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 24 ∨ ¬ v 26
  c69 : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 27
  c70 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 26
  c71 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 27
  c72 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 27
  c73 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 28 ∨ ¬ v 29
  c74 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 28 ∨ ¬ v 30
  c75 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 28 ∨ ¬ v 31
  c76 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 28 ∨ ¬ v 32
  c77 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 28 ∨ ¬ v 33
  c78 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 28 ∨ ¬ v 34
  c79 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 28 ∨ ¬ v 35
  c80 : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 28 ∨ ¬ v 36

structure Input1 (v : Nat → Prop) : Prop where
  c81 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 30
  c82 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 31
  c83 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 29 ∨ ¬ v 32
  c84 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 33
  c85 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 34
  c86 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 35
  c87 : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 36
  c88 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 31
  c89 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 32
  c90 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 33
  c91 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 34
  c92 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 30 ∨ ¬ v 35
  c93 : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 30 ∨ ¬ v 36
  c94 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 32
  c95 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 33
  c96 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 34
  c97 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 35
  c98 : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 36
  c99 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 33
  c100 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 34
  c101 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 35
  c102 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 36
  c103 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 34
  c104 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 33 ∨ ¬ v 35
  c105 : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 36
  c106 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 34 ∨ ¬ v 35
  c107 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 36
  c108 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 36
  c109 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 38
  c110 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 39
  c111 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 40
  c112 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 41
  c113 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 42
  c114 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 37 ∨ ¬ v 43
  c115 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 37 ∨ ¬ v 44
  c116 : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 37 ∨ ¬ v 45
  c117 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 39
  c118 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 40
  c119 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 41
  c120 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 42
  c121 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 43
  c122 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 44
  c123 : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 45
  c124 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 39 ∨ ¬ v 40
  c125 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 41
  c126 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 42
  c127 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 39 ∨ ¬ v 43
  c128 : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 39 ∨ ¬ v 44
  c129 : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 39 ∨ ¬ v 45
  c130 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 41
  c131 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 42
  c132 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 43
  c133 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 40 ∨ ¬ v 44
  c134 : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 40 ∨ ¬ v 45
  c135 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 42
  c136 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 43
  c137 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 41 ∨ ¬ v 44
  c138 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 45
  c139 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 42 ∨ ¬ v 43
  c140 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 42 ∨ ¬ v 44
  c141 : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 42 ∨ ¬ v 45
  c142 : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 44
  c143 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 43 ∨ ¬ v 45
  c144 : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45
  c145 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 46 ∨ ¬ v 47
  c146 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 46 ∨ ¬ v 48
  c147 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 46 ∨ ¬ v 49
  c148 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 50
  c150 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 46 ∨ ¬ v 52
  c152 : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 46 ∨ ¬ v 54
  c153 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 48
  c154 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 47 ∨ ¬ v 49
  c155 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 47 ∨ ¬ v 50
  c156 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 51
  c157 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 47 ∨ ¬ v 52
  c158 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 53
  c159 : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 47 ∨ ¬ v 54
  c160 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 49
  c161 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 48 ∨ ¬ v 50
  c166 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 49 ∨ ¬ v 50

structure Input2 (v : Nat → Prop) : Prop where
  c168 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 49 ∨ ¬ v 52
  c170 : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 54
  c173 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 50 ∨ ¬ v 53
  c181 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 55 ∨ ¬ v 56
  c182 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 55 ∨ ¬ v 57
  c183 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 55 ∨ ¬ v 58
  c184 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 55 ∨ ¬ v 59
  c185 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 55 ∨ ¬ v 60
  c186 : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 55 ∨ ¬ v 61
  c187 : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 62
  c189 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 56 ∨ ¬ v 57
  c190 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 56 ∨ ¬ v 58
  c191 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 56 ∨ ¬ v 59
  c192 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 56 ∨ ¬ v 60
  c193 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 56 ∨ ¬ v 61
  c194 : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 56 ∨ ¬ v 62
  c196 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 57 ∨ ¬ v 58
  c197 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 59
  c199 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 61
  c202 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 59
  c203 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 60
  c205 : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 62
  c207 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 60
  c208 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 59 ∨ ¬ v 61
  c209 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 59 ∨ ¬ v 62
  c215 : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 61 ∨ ¬ v 63
  c217 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20
  c218 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21
  c219 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 22
  c220 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23
  c221 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 24
  c222 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 25
  c223 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 26
  c224 : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 27
  c225 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21
  c226 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 22
  c227 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23
  c228 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 24
  c229 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 25
  c230 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 26
  c231 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 27
  c232 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 22
  c233 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23
  c234 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 24
  c235 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 21 ∨ ¬ v 25
  c236 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 26
  c237 : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 27
  c238 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 23
  c239 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 24
  c240 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 25
  c241 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 26
  c242 : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 27
  c243 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 24
  c244 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 23 ∨ ¬ v 25
  c245 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 23 ∨ ¬ v 26
  c246 : ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 27
  c247 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 25
  c248 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 24 ∨ ¬ v 26
  c249 : ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 27
  c250 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 26
  c251 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 27
  c252 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 27
  c253 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 28 ∨ ¬ v 29
  c254 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 28 ∨ ¬ v 30
  c255 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 28 ∨ ¬ v 31
  c256 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 32
  c257 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 33
  c258 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 28 ∨ ¬ v 34
  c259 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 28 ∨ ¬ v 35
  c260 : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 36
  c261 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 30
  c262 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 31
  c263 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 32
  c264 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 33
  c265 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 34
  c266 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 35
  c267 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 36
  c268 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 30 ∨ ¬ v 31
  c269 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 30 ∨ ¬ v 32
  c270 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 30 ∨ ¬ v 33

structure Input3 (v : Nat → Prop) : Prop where
  c271 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 34
  c272 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 30 ∨ ¬ v 35
  c273 : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 36
  c274 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 32
  c275 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 33
  c276 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 34
  c277 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 35
  c278 : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36
  c279 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 33
  c280 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 34
  c281 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 35
  c282 : ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 36
  c283 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 34
  c284 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 35
  c285 : ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 36
  c286 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 34 ∨ ¬ v 35
  c287 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36
  c288 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 36
  c289 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 37 ∨ ¬ v 38
  c290 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 39
  c291 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40
  c292 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 41
  c293 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 42
  c294 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 43
  c295 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 44
  c296 : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 45
  c297 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 39
  c298 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 40
  c299 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 41
  c300 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 38 ∨ ¬ v 42
  c301 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 43
  c302 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 44
  c303 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 45
  c304 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 40
  c305 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 41
  c306 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 39 ∨ ¬ v 42
  c307 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 39 ∨ ¬ v 43
  c308 : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 44
  c309 : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 45
  c310 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 41
  c311 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 42
  c312 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 40 ∨ ¬ v 43
  c313 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 40 ∨ ¬ v 44
  c314 : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 40 ∨ ¬ v 45
  c315 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 42
  c316 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 43
  c317 : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 44
  c318 : ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 45
  c319 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 42 ∨ ¬ v 43
  c320 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 42 ∨ ¬ v 44
  c321 : ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 45
  c322 : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44
  c323 : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 45
  c324 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 45
  c326 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 46 ∨ ¬ v 48
  c327 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 49
  c328 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 50
  c332 : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 46 ∨ ¬ v 54
  c334 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 47 ∨ ¬ v 49
  c336 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 51
  c339 : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 47 ∨ ¬ v 54
  c340 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 48 ∨ ¬ v 49
  c341 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 48 ∨ ¬ v 50
  c346 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 49 ∨ ¬ v 50
  c347 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 51
  c350 : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 49 ∨ ¬ v 54
  c351 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 50 ∨ ¬ v 51
  c356 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 51 ∨ ¬ v 53
  c362 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 55 ∨ ¬ v 57
  c363 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 55 ∨ ¬ v 58
  c364 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 55 ∨ ¬ v 59
  c365 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 55 ∨ ¬ v 60
  c366 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 55 ∨ ¬ v 61
  c367 : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 55 ∨ ¬ v 62
  c368 : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 55 ∨ ¬ v 63
  c370 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 56 ∨ ¬ v 58
  c371 : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 56 ∨ ¬ v 59
  c373 : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 56 ∨ ¬ v 61
  c374 : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 56 ∨ ¬ v 62
  c376 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 57 ∨ ¬ v 58

structure Input4 (v : Nat → Prop) : Prop where
  c377 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 57 ∨ ¬ v 59
  c381 : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 63
  c382 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 58 ∨ ¬ v 59
  c383 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 58 ∨ ¬ v 60
  c385 : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 58 ∨ ¬ v 62
  c386 : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 63
  c397 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 28 ∨ ¬ v 29
  c398 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 28 ∨ ¬ v 30
  c399 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 31
  c400 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 32
  c401 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 33
  c402 : ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 34
  c403 : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 35
  c404 : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 36
  c405 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 30
  c406 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 31
  c407 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 32
  c408 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 33
  c409 : ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 34
  c410 : ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 35
  c411 : ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 36
  c412 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 31
  c413 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 32
  c414 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 33
  c415 : ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 34
  c416 : ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 35
  c417 : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 36
  c418 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 32
  c419 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 33
  c420 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 34
  c421 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 35
  c422 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 36
  c423 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 33
  c424 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 34
  c425 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 35
  c426 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 36
  c427 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 34
  c428 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 35
  c429 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 36
  c430 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 35
  c431 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 36
  c432 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 36
  c433 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 38
  c434 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 39
  c435 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 37 ∨ ¬ v 40
  c436 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 41
  c437 : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 42
  c438 : ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 37 ∨ ¬ v 43
  c439 : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 44
  c440 : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 45
  c441 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 39
  c442 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 40
  c443 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 41
  c444 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 42
  c445 : ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 43
  c446 : ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 44
  c447 : ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 45
  c448 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 40
  c449 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 41
  c450 : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 42
  c451 : ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 43
  c452 : ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 44
  c453 : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 39 ∨ ¬ v 45
  c454 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 40 ∨ ¬ v 41
  c455 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 42
  c456 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 40 ∨ ¬ v 43
  c457 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 40 ∨ ¬ v 44
  c458 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 45
  c459 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 42
  c460 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 43
  c461 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 44
  c462 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 45
  c463 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 42 ∨ ¬ v 43
  c464 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 44
  c465 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 45
  c466 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 44
  c467 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 45
  c468 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 45
  c469 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 47
  c471 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 49

structure Input5 (v : Nat → Prop) : Prop where
  c472 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 46 ∨ ¬ v 50
  c476 : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 46 ∨ ¬ v 54
  c477 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 48
  c478 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 47 ∨ ¬ v 49
  c479 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 47 ∨ ¬ v 50
  c482 : ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 47 ∨ ¬ v 53
  c484 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 48 ∨ ¬ v 49
  c489 : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 48 ∨ ¬ v 54
  c492 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 52
  c494 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 49 ∨ ¬ v 54
  c505 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 55 ∨ ¬ v 56
  c506 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 55 ∨ ¬ v 57
  c507 : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 55 ∨ ¬ v 58
  c508 : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 55 ∨ ¬ v 59
  c512 : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 55 ∨ ¬ v 63
  c513 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 56 ∨ ¬ v 57
  c514 : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 56 ∨ ¬ v 58
  c515 : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 56 ∨ ¬ v 59
  c516 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 56 ∨ ¬ v 60
  c520 : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 57 ∨ ¬ v 58
  c521 : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 57 ∨ ¬ v 59
  c523 : ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 61
  c525 : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 63
  c526 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 59
  c528 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 58 ∨ ¬ v 61
  c530 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 63
  c541 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 37 ∨ ¬ v 38
  c542 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 39
  c543 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 40
  c544 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 41
  c545 : ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 42
  c546 : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 43
  c547 : ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 44
  c548 : ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 45
  c549 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 39
  c550 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 40
  c551 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 41
  c552 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 42
  c553 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 43
  c554 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 44
  c555 : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 45
  c556 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 40
  c557 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 41
  c558 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 42
  c559 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 43
  c560 : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 44
  c561 : ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 45
  c562 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 41
  c563 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 42
  c564 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 43
  c565 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 44
  c566 : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 45
  c567 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 42
  c568 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 43
  c569 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 44
  c570 : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 45
  c571 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 43
  c572 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 44
  c573 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 45
  c574 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 44
  c575 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 45
  c576 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 45
  c577 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 46 ∨ ¬ v 47
  c578 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 48
  c579 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 46 ∨ ¬ v 49
  c580 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 50
  c581 : ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 51
  c582 : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 52
  c584 : ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 46 ∨ ¬ v 54
  c585 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 47 ∨ ¬ v 48
  c586 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 47 ∨ ¬ v 49
  c587 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 50
  c588 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 51
  c593 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 48 ∨ ¬ v 50
  c594 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 48 ∨ ¬ v 51
  c597 : ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 48 ∨ ¬ v 54
  c598 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 50
  c599 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 51
  c600 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 52
  c601 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 53

structure Input6 (v : Nat → Prop) : Prop where
  c602 : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 49 ∨ ¬ v 54
  c603 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 51
  c606 : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 50 ∨ ¬ v 54
  c613 : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 56
  c614 : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 55 ∨ ¬ v 57
  c615 : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 55 ∨ ¬ v 58
  c616 : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 59
  c618 : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 55 ∨ ¬ v 61
  c622 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 56 ∨ ¬ v 58
  c623 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 59
  c624 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 56 ∨ ¬ v 60
  c628 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 58
  c629 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 57 ∨ ¬ v 59
  c630 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 60
  c634 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 59
  c638 : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 58 ∨ ¬ v 63
  c639 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 59 ∨ ¬ v 60
  c640 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 59 ∨ ¬ v 61
  c641 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 62
  c642 : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 59 ∨ ¬ v 63
  c645 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 63
  c649 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 47
  c651 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 49
  c652 : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 50
  c656 : ¬ v 37 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 54
  c657 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 48
  c658 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 49
  c659 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 50
  c660 : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 51
  c664 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 49
  c665 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 50
  c670 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 50
  c671 : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 51
  c673 : ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 53
  c675 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 51
  c676 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 50 ∨ ¬ v 52
  c678 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 50 ∨ ¬ v 54
  c681 : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 51 ∨ ¬ v 54
  c685 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 55 ∨ ¬ v 56
  c686 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 57
  c687 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 55 ∨ ¬ v 58
  c688 : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 55 ∨ ¬ v 59
  c690 : ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 55 ∨ ¬ v 61
  c693 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 56 ∨ ¬ v 57
  c694 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 58
  c697 : ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 56 ∨ ¬ v 61
  c698 : ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 56 ∨ ¬ v 62
  c700 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 57 ∨ ¬ v 58
  c701 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 59
  c706 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 58 ∨ ¬ v 59
  c707 : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 60
  c714 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 59 ∨ ¬ v 63
  c737 : ¬ v 48 ∨ ¬ v 50 ∨ ¬ v 57 ∨ ¬ v 59
  c768 : v 75 ∨ v 76 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80
  c770 : ¬ v 75
  c777 : ¬ v 76 ∨ v 65
  c785 : ¬ v 77 ∨ v 93
  c786 : ¬ v 77 ∨ ¬ v 94 ∨ v 3
  c787 : ¬ v 77 ∨ ¬ v 95 ∨ v 19
  c788 : ¬ v 77 ∨ ¬ v 96 ∨ v 28
  c789 : ¬ v 77 ∨ ¬ v 97 ∨ v 37
  c790 : ¬ v 77 ∨ ¬ v 98 ∨ v 46
  c791 : ¬ v 77 ∨ ¬ v 99 ∨ v 55
  c792 : ¬ v 78 ∨ v 100
  c793 : ¬ v 78 ∨ ¬ v 101 ∨ v 3
  c794 : ¬ v 78 ∨ ¬ v 102 ∨ v 19
  c795 : ¬ v 78 ∨ ¬ v 103 ∨ v 28
  c797 : ¬ v 78 ∨ ¬ v 105 ∨ v 46
  c799 : ¬ v 79 ∨ v 107
  c800 : ¬ v 79 ∨ ¬ v 108 ∨ v 3
  c801 : ¬ v 79 ∨ ¬ v 109 ∨ v 19
  c802 : ¬ v 79 ∨ ¬ v 110 ∨ v 28
  c806 : ¬ v 80 ∨ v 114
  c807 : ¬ v 80 ∨ ¬ v 115 ∨ v 3
  c808 : ¬ v 80 ∨ ¬ v 116 ∨ v 19
  c809 : ¬ v 80 ∨ ¬ v 117 ∨ v 28
  c810 : ¬ v 80 ∨ ¬ v 118 ∨ v 37
  c824 : v 121 ∨ v 122 ∨ v 123 ∨ v 124 ∨ v 125 ∨ v 126
  c826 : ¬ v 121
  c833 : ¬ v 122 ∨ v 87

structure Input7 (v : Nat → Prop) : Prop where
  c841 : ¬ v 123 ∨ v 94
  c842 : ¬ v 123 ∨ ¬ v 93 ∨ v 2
  c843 : ¬ v 123 ∨ ¬ v 95 ∨ v 20
  c846 : ¬ v 123 ∨ ¬ v 98 ∨ v 47
  c847 : ¬ v 123 ∨ ¬ v 99 ∨ v 56
  c848 : ¬ v 124 ∨ v 101
  c849 : ¬ v 124 ∨ ¬ v 100 ∨ v 2
  c850 : ¬ v 124 ∨ ¬ v 102 ∨ v 20
  c851 : ¬ v 124 ∨ ¬ v 103 ∨ v 29
  c852 : ¬ v 124 ∨ ¬ v 104 ∨ v 38
  c853 : ¬ v 124 ∨ ¬ v 105 ∨ v 47
  c854 : ¬ v 124 ∨ ¬ v 106 ∨ v 56
  c855 : ¬ v 125 ∨ v 108
  c856 : ¬ v 125 ∨ ¬ v 107 ∨ v 2
  c857 : ¬ v 125 ∨ ¬ v 109 ∨ v 20
  c858 : ¬ v 125 ∨ ¬ v 110 ∨ v 29
  c859 : ¬ v 125 ∨ ¬ v 111 ∨ v 38
  c860 : ¬ v 125 ∨ ¬ v 112 ∨ v 47
  c861 : ¬ v 125 ∨ ¬ v 113 ∨ v 56
  c862 : ¬ v 126 ∨ v 115
  c864 : ¬ v 126 ∨ ¬ v 116 ∨ v 20
  c865 : ¬ v 126 ∨ ¬ v 117 ∨ v 29
  c866 : ¬ v 126 ∨ ¬ v 118 ∨ v 38
  c880 : v 127 ∨ v 128 ∨ v 129 ∨ v 130 ∨ v 131 ∨ v 132
  c882 : ¬ v 127
  c889 : ¬ v 128 ∨ v 88
  c897 : ¬ v 129 ∨ v 95
  c898 : ¬ v 129 ∨ ¬ v 93 ∨ v 5
  c899 : ¬ v 129 ∨ ¬ v 94 ∨ v 6
  c900 : ¬ v 129 ∨ ¬ v 96 ∨ v 30
  c901 : ¬ v 129 ∨ ¬ v 97 ∨ v 39
  c904 : ¬ v 130 ∨ v 102
  c905 : ¬ v 130 ∨ ¬ v 100 ∨ v 5
  c906 : ¬ v 130 ∨ ¬ v 101 ∨ v 6
  c907 : ¬ v 130 ∨ ¬ v 103 ∨ v 30
  c908 : ¬ v 130 ∨ ¬ v 104 ∨ v 39
  c909 : ¬ v 130 ∨ ¬ v 105 ∨ v 48
  c910 : ¬ v 130 ∨ ¬ v 106 ∨ v 57
  c911 : ¬ v 131 ∨ v 109
  c912 : ¬ v 131 ∨ ¬ v 107 ∨ v 5
  c913 : ¬ v 131 ∨ ¬ v 108 ∨ v 6
  c914 : ¬ v 131 ∨ ¬ v 110 ∨ v 30
  c915 : ¬ v 131 ∨ ¬ v 111 ∨ v 39
  c916 : ¬ v 131 ∨ ¬ v 112 ∨ v 48
  c917 : ¬ v 131 ∨ ¬ v 113 ∨ v 57
  c918 : ¬ v 132 ∨ v 116
  c919 : ¬ v 132 ∨ ¬ v 114 ∨ v 5
  c921 : ¬ v 132 ∨ ¬ v 117 ∨ v 30
  c922 : ¬ v 132 ∨ ¬ v 118 ∨ v 39
  c936 : v 133 ∨ v 134 ∨ v 135 ∨ v 136 ∨ v 137 ∨ v 138
  c938 : ¬ v 133
  c945 : ¬ v 134 ∨ v 89
  c953 : ¬ v 135 ∨ v 96
  c955 : ¬ v 135 ∨ ¬ v 94 ∨ v 8
  c956 : ¬ v 135 ∨ ¬ v 95 ∨ v 22
  c960 : ¬ v 136 ∨ v 103
  c961 : ¬ v 136 ∨ ¬ v 100 ∨ v 7
  c962 : ¬ v 136 ∨ ¬ v 101 ∨ v 8
  c963 : ¬ v 136 ∨ ¬ v 102 ∨ v 22
  c964 : ¬ v 136 ∨ ¬ v 104 ∨ v 40
  c967 : ¬ v 137 ∨ v 110
  c968 : ¬ v 137 ∨ ¬ v 107 ∨ v 7
  c969 : ¬ v 137 ∨ ¬ v 108 ∨ v 8
  c970 : ¬ v 137 ∨ ¬ v 109 ∨ v 22
  c971 : ¬ v 137 ∨ ¬ v 111 ∨ v 40
  c972 : ¬ v 137 ∨ ¬ v 112 ∨ v 49
  c973 : ¬ v 137 ∨ ¬ v 113 ∨ v 58
  c974 : ¬ v 138 ∨ v 117
  c975 : ¬ v 138 ∨ ¬ v 114 ∨ v 7
  c976 : ¬ v 138 ∨ ¬ v 115 ∨ v 8
  c977 : ¬ v 138 ∨ ¬ v 116 ∨ v 22
  c978 : ¬ v 138 ∨ ¬ v 118 ∨ v 40
  c979 : ¬ v 138 ∨ ¬ v 119 ∨ v 49
  c980 : ¬ v 138 ∨ ¬ v 120 ∨ v 58
  c992 : v 139 ∨ v 140 ∨ v 141 ∨ v 142 ∨ v 143 ∨ v 144
  c994 : ¬ v 139
  c1001 : ¬ v 140 ∨ v 90
  c1009 : ¬ v 141 ∨ v 97
  c1016 : ¬ v 142 ∨ v 104
  c1017 : ¬ v 142 ∨ ¬ v 100 ∨ v 9

structure Input8 (v : Nat → Prop) : Prop where
  c1018 : ¬ v 142 ∨ ¬ v 101 ∨ v 10
  c1019 : ¬ v 142 ∨ ¬ v 102 ∨ v 23
  c1020 : ¬ v 142 ∨ ¬ v 103 ∨ v 32
  c1023 : ¬ v 143 ∨ v 111
  c1024 : ¬ v 143 ∨ ¬ v 107 ∨ v 9
  c1025 : ¬ v 143 ∨ ¬ v 108 ∨ v 10
  c1026 : ¬ v 143 ∨ ¬ v 109 ∨ v 23
  c1027 : ¬ v 143 ∨ ¬ v 110 ∨ v 32
  c1029 : ¬ v 143 ∨ ¬ v 113 ∨ v 59
  c1030 : ¬ v 144 ∨ v 118
  c1032 : ¬ v 144 ∨ ¬ v 115 ∨ v 10
  c1033 : ¬ v 144 ∨ ¬ v 116 ∨ v 23
  c1034 : ¬ v 144 ∨ ¬ v 117 ∨ v 32
  c1035 : ¬ v 144 ∨ ¬ v 119 ∨ v 50
  c1036 : ¬ v 144 ∨ ¬ v 120 ∨ v 59
  c1048 : ¬ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149 ∨ v 150 ∨ v 151
  c1050 : ¬ v 146
  c1057 : ¬ v 147 ∨ v 91
  c1065 : ¬ v 148 ∨ v 98
  c1066 : ¬ v 148 ∨ ¬ v 93 ∨ v 1
  c1072 : ¬ v 149 ∨ v 105
  c1073 : ¬ v 149 ∨ ¬ v 100 ∨ v 1
  c1074 : ¬ v 149 ∨ ¬ v 101 ∨ v 3
  c1075 : ¬ v 149 ∨ ¬ v 102 ∨ v 19
  c1076 : ¬ v 149 ∨ ¬ v 103 ∨ v 28
  c1079 : ¬ v 150 ∨ v 112
  c1081 : ¬ v 150 ∨ ¬ v 108 ∨ v 3
  c1082 : ¬ v 150 ∨ ¬ v 109 ∨ v 19
  c1083 : ¬ v 150 ∨ ¬ v 110 ∨ v 28
  c1085 : ¬ v 150 ∨ ¬ v 113 ∨ v 55
  c1086 : ¬ v 151 ∨ v 119
  c1091 : ¬ v 151 ∨ ¬ v 118 ∨ v 37
  c1093 : ¬ v 152 ∨ v 153 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158
  c1095 : ¬ v 153
  c1102 : ¬ v 154 ∨ v 91
  c1110 : ¬ v 155 ∨ v 98
  c1111 : ¬ v 155 ∨ ¬ v 93 ∨ v 2
  c1112 : ¬ v 155 ∨ ¬ v 94 ∨ v 4
  c1116 : ¬ v 155 ∨ ¬ v 99 ∨ v 56
  c1117 : ¬ v 156 ∨ v 105
  c1118 : ¬ v 156 ∨ ¬ v 100 ∨ v 2
  c1119 : ¬ v 156 ∨ ¬ v 101 ∨ v 4
  c1120 : ¬ v 156 ∨ ¬ v 102 ∨ v 20
  c1123 : ¬ v 156 ∨ ¬ v 106 ∨ v 56
  c1124 : ¬ v 157 ∨ v 112
  c1126 : ¬ v 157 ∨ ¬ v 108 ∨ v 4
  c1127 : ¬ v 157 ∨ ¬ v 109 ∨ v 20
  c1128 : ¬ v 157 ∨ ¬ v 110 ∨ v 29
  c1131 : ¬ v 158 ∨ v 119
  c1135 : ¬ v 158 ∨ ¬ v 117 ∨ v 29
  c1136 : ¬ v 158 ∨ ¬ v 118 ∨ v 38
  c1137 : ¬ v 158 ∨ ¬ v 120 ∨ v 56
  c1138 : ¬ v 159 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164 ∨ v 165
  c1140 : ¬ v 160
  c1147 : ¬ v 161 ∨ v 91
  c1155 : ¬ v 162 ∨ v 98
  c1156 : ¬ v 162 ∨ ¬ v 93 ∨ v 5
  c1157 : ¬ v 162 ∨ ¬ v 94 ∨ v 6
  c1162 : ¬ v 163 ∨ v 105
  c1163 : ¬ v 163 ∨ ¬ v 100 ∨ v 5
  c1164 : ¬ v 163 ∨ ¬ v 101 ∨ v 6
  c1165 : ¬ v 163 ∨ ¬ v 102 ∨ v 21
  c1169 : ¬ v 164 ∨ v 112
  c1172 : ¬ v 164 ∨ ¬ v 109 ∨ v 21
  c1173 : ¬ v 164 ∨ ¬ v 110 ∨ v 30
  c1175 : ¬ v 164 ∨ ¬ v 113 ∨ v 57
  c1176 : ¬ v 165 ∨ v 119
  c1180 : ¬ v 165 ∨ ¬ v 117 ∨ v 30
  c1181 : ¬ v 165 ∨ ¬ v 118 ∨ v 39
  c1182 : ¬ v 165 ∨ ¬ v 120 ∨ v 57
  c1183 : ¬ v 166 ∨ v 167 ∨ v 168 ∨ v 169 ∨ v 170 ∨ v 171 ∨ v 172
  c1185 : ¬ v 167
  c1192 : ¬ v 168 ∨ v 91
  c1200 : ¬ v 169 ∨ v 98
  c1201 : ¬ v 169 ∨ ¬ v 93 ∨ v 7
  c1202 : ¬ v 169 ∨ ¬ v 94 ∨ v 8
  c1206 : ¬ v 169 ∨ ¬ v 99 ∨ v 58
  c1207 : ¬ v 170 ∨ v 105
  c1208 : ¬ v 170 ∨ ¬ v 100 ∨ v 7
  c1209 : ¬ v 170 ∨ ¬ v 101 ∨ v 8

structure Input9 (v : Nat → Prop) : Prop where
  c1210 : ¬ v 170 ∨ ¬ v 102 ∨ v 22
  c1211 : ¬ v 170 ∨ ¬ v 103 ∨ v 31
  c1213 : ¬ v 170 ∨ ¬ v 106 ∨ v 58
  c1214 : ¬ v 171 ∨ v 112
  c1217 : ¬ v 171 ∨ ¬ v 109 ∨ v 22
  c1218 : ¬ v 171 ∨ ¬ v 110 ∨ v 31
  c1221 : ¬ v 172 ∨ v 119
  c1225 : ¬ v 172 ∨ ¬ v 117 ∨ v 31
  c1226 : ¬ v 172 ∨ ¬ v 118 ∨ v 40
  c1227 : ¬ v 172 ∨ ¬ v 120 ∨ v 58
  c1228 : ¬ v 173 ∨ v 174 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179
  c1230 : ¬ v 174
  c1237 : ¬ v 175 ∨ v 91
  c1245 : ¬ v 176 ∨ v 98
  c1246 : ¬ v 176 ∨ ¬ v 93 ∨ v 9
  c1247 : ¬ v 176 ∨ ¬ v 94 ∨ v 10
  c1251 : ¬ v 176 ∨ ¬ v 99 ∨ v 59
  c1252 : ¬ v 177 ∨ v 105
  c1253 : ¬ v 177 ∨ ¬ v 100 ∨ v 9
  c1254 : ¬ v 177 ∨ ¬ v 101 ∨ v 10
  c1255 : ¬ v 177 ∨ ¬ v 102 ∨ v 23
  c1259 : ¬ v 178 ∨ v 112
  c1262 : ¬ v 178 ∨ ¬ v 109 ∨ v 23
  c1263 : ¬ v 178 ∨ ¬ v 110 ∨ v 32
  c1264 : ¬ v 178 ∨ ¬ v 111 ∨ v 41
  c1265 : ¬ v 178 ∨ ¬ v 113 ∨ v 59
  c1266 : ¬ v 179 ∨ v 119
  c1271 : ¬ v 179 ∨ ¬ v 118 ∨ v 41
  c1272 : ¬ v 179 ∨ ¬ v 120 ∨ v 59
  c1273 : ¬ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 ∨ v 185 ∨ v 186
  c1275 : ¬ v 181
  c1282 : ¬ v 182 ∨ v 91
  c1291 : ¬ v 183
  c1298 : ¬ v 184 ∨ v 105
  c1299 : ¬ v 184 ∨ ¬ v 100 ∨ v 11
  c1300 : ¬ v 184 ∨ ¬ v 101 ∨ v 12
  c1301 : ¬ v 184 ∨ ¬ v 102 ∨ v 24
  c1304 : ¬ v 184 ∨ ¬ v 106 ∨ v 60
  c1305 : ¬ v 185 ∨ v 112
  c1308 : ¬ v 185 ∨ ¬ v 109 ∨ v 24
  c1309 : ¬ v 185 ∨ ¬ v 110 ∨ v 33
  c1312 : ¬ v 186 ∨ v 119
  c1317 : ¬ v 186 ∨ ¬ v 118 ∨ v 42
  c1318 : ¬ v 186 ∨ ¬ v 120 ∨ v 60
  c1319 : ¬ v 187 ∨ v 188 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193
  c1321 : ¬ v 188
  c1328 : ¬ v 189 ∨ v 91
  c1336 : ¬ v 190 ∨ v 98
  c1337 : ¬ v 190 ∨ ¬ v 93 ∨ v 13
  c1338 : ¬ v 190 ∨ ¬ v 94 ∨ v 14
  c1342 : ¬ v 190 ∨ ¬ v 99 ∨ v 61
  c1344 : ¬ v 191
  c1351 : ¬ v 192 ∨ v 112
  c1354 : ¬ v 192 ∨ ¬ v 109 ∨ v 25
  c1355 : ¬ v 192 ∨ ¬ v 110 ∨ v 34
  c1358 : ¬ v 193 ∨ v 119
  c1362 : ¬ v 193 ∨ ¬ v 117 ∨ v 34
  c1363 : ¬ v 193 ∨ ¬ v 118 ∨ v 43
  c1365 : ¬ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199 ∨ v 200
  c1367 : ¬ v 195
  c1374 : ¬ v 196 ∨ v 91
  c1382 : ¬ v 197 ∨ v 98
  c1383 : ¬ v 197 ∨ ¬ v 93 ∨ v 15
  c1384 : ¬ v 197 ∨ ¬ v 94 ∨ v 16
  c1388 : ¬ v 197 ∨ ¬ v 99 ∨ v 62
  c1389 : ¬ v 198 ∨ v 105
  c1390 : ¬ v 198 ∨ ¬ v 100 ∨ v 15
  c1391 : ¬ v 198 ∨ ¬ v 101 ∨ v 16
  c1392 : ¬ v 198 ∨ ¬ v 102 ∨ v 26
  c1397 : ¬ v 199
  c1404 : ¬ v 200 ∨ v 119
  c1409 : ¬ v 200 ∨ ¬ v 118 ∨ v 44
  c1411 : ¬ v 201 ∨ v 202 ∨ v 203 ∨ v 204 ∨ v 205 ∨ v 206 ∨ v 207
  c1413 : ¬ v 202
  c1420 : ¬ v 203 ∨ v 91
  c1428 : ¬ v 204 ∨ v 98
  c1429 : ¬ v 204 ∨ ¬ v 93 ∨ v 17
  c1430 : ¬ v 204 ∨ ¬ v 94 ∨ v 18
  c1435 : ¬ v 205 ∨ v 105
  c1437 : ¬ v 205 ∨ ¬ v 101 ∨ v 18

structure Input10 (v : Nat → Prop) : Prop where
  c1438 : ¬ v 205 ∨ ¬ v 102 ∨ v 27
  c1442 : ¬ v 206 ∨ v 112
  c1445 : ¬ v 206 ∨ ¬ v 109 ∨ v 27
  c1446 : ¬ v 206 ∨ ¬ v 110 ∨ v 36
  c1447 : ¬ v 206 ∨ ¬ v 111 ∨ v 45
  c1450 : ¬ v 207
  c1468 : ¬ v 208 ∨ v 209 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214
  c1470 : ¬ v 209
  c1477 : ¬ v 210 ∨ v 92
  c1485 : ¬ v 211 ∨ v 99
  c1486 : ¬ v 211 ∨ ¬ v 93 ∨ v 1
  c1492 : ¬ v 212 ∨ v 106
  c1493 : ¬ v 212 ∨ ¬ v 100 ∨ v 1
  c1494 : ¬ v 212 ∨ ¬ v 101 ∨ v 3
  c1495 : ¬ v 212 ∨ ¬ v 102 ∨ v 19
  c1496 : ¬ v 212 ∨ ¬ v 103 ∨ v 28
  c1499 : ¬ v 213 ∨ v 113
  c1501 : ¬ v 213 ∨ ¬ v 108 ∨ v 3
  c1502 : ¬ v 213 ∨ ¬ v 109 ∨ v 19
  c1503 : ¬ v 213 ∨ ¬ v 110 ∨ v 28
  c1505 : ¬ v 213 ∨ ¬ v 112 ∨ v 46
  c1506 : ¬ v 214 ∨ v 120
  c1510 : ¬ v 214 ∨ ¬ v 117 ∨ v 28
  c1511 : ¬ v 214 ∨ ¬ v 118 ∨ v 37
  c1512 : ¬ v 214 ∨ ¬ v 119 ∨ v 46
  c1513 : ¬ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221
  c1515 : ¬ v 216
  c1522 : ¬ v 217 ∨ v 92
  c1530 : ¬ v 218 ∨ v 99
  c1531 : ¬ v 218 ∨ ¬ v 93 ∨ v 2
  c1532 : ¬ v 218 ∨ ¬ v 94 ∨ v 4
  c1536 : ¬ v 218 ∨ ¬ v 98 ∨ v 47
  c1537 : ¬ v 219 ∨ v 106
  c1539 : ¬ v 219 ∨ ¬ v 101 ∨ v 4
  c1540 : ¬ v 219 ∨ ¬ v 102 ∨ v 20
  c1541 : ¬ v 219 ∨ ¬ v 103 ∨ v 29
  c1544 : ¬ v 220 ∨ v 113
  c1546 : ¬ v 220 ∨ ¬ v 108 ∨ v 4
  c1547 : ¬ v 220 ∨ ¬ v 109 ∨ v 20
  c1548 : ¬ v 220 ∨ ¬ v 110 ∨ v 29
  c1551 : ¬ v 221 ∨ v 120
  c1555 : ¬ v 221 ∨ ¬ v 117 ∨ v 29
  c1556 : ¬ v 221 ∨ ¬ v 118 ∨ v 38
  c1557 : ¬ v 221 ∨ ¬ v 119 ∨ v 47
  c1558 : ¬ v 222 ∨ v 223 ∨ v 224 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228
  c1560 : ¬ v 223
  c1567 : ¬ v 224 ∨ v 92
  c1575 : ¬ v 225 ∨ v 99
  c1576 : ¬ v 225 ∨ ¬ v 93 ∨ v 5
  c1577 : ¬ v 225 ∨ ¬ v 94 ∨ v 6
  c1582 : ¬ v 226 ∨ v 106
  c1583 : ¬ v 226 ∨ ¬ v 100 ∨ v 5
  c1584 : ¬ v 226 ∨ ¬ v 101 ∨ v 6
  c1585 : ¬ v 226 ∨ ¬ v 102 ∨ v 21
  c1589 : ¬ v 227 ∨ v 113
  c1592 : ¬ v 227 ∨ ¬ v 109 ∨ v 21
  c1593 : ¬ v 227 ∨ ¬ v 110 ∨ v 30
  c1595 : ¬ v 227 ∨ ¬ v 112 ∨ v 48
  c1596 : ¬ v 228 ∨ v 120
  c1600 : ¬ v 228 ∨ ¬ v 117 ∨ v 30
  c1601 : ¬ v 228 ∨ ¬ v 118 ∨ v 39
  c1603 : ¬ v 229 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234 ∨ v 235
  c1605 : ¬ v 230
  c1612 : ¬ v 231 ∨ v 92
  c1620 : ¬ v 232 ∨ v 99
  c1621 : ¬ v 232 ∨ ¬ v 93 ∨ v 7
  c1622 : ¬ v 232 ∨ ¬ v 94 ∨ v 8
  c1626 : ¬ v 232 ∨ ¬ v 98 ∨ v 49
  c1627 : ¬ v 233 ∨ v 106
  c1628 : ¬ v 233 ∨ ¬ v 100 ∨ v 7
  c1629 : ¬ v 233 ∨ ¬ v 101 ∨ v 8
  c1630 : ¬ v 233 ∨ ¬ v 102 ∨ v 22
  c1631 : ¬ v 233 ∨ ¬ v 103 ∨ v 31
  c1633 : ¬ v 233 ∨ ¬ v 105 ∨ v 49
  c1634 : ¬ v 234 ∨ v 113
  c1637 : ¬ v 234 ∨ ¬ v 109 ∨ v 22
  c1638 : ¬ v 234 ∨ ¬ v 110 ∨ v 31
  c1640 : ¬ v 234 ∨ ¬ v 112 ∨ v 49
  c1641 : ¬ v 235 ∨ v 120
  c1645 : ¬ v 235 ∨ ¬ v 117 ∨ v 31

structure Input11 (v : Nat → Prop) : Prop where
  c1646 : ¬ v 235 ∨ ¬ v 118 ∨ v 40
  c1647 : ¬ v 235 ∨ ¬ v 119 ∨ v 49
  c1648 : ¬ v 236 ∨ v 237 ∨ v 238 ∨ v 239 ∨ v 240 ∨ v 241 ∨ v 242
  c1650 : ¬ v 237
  c1657 : ¬ v 238 ∨ v 92
  c1665 : ¬ v 239 ∨ v 99
  c1666 : ¬ v 239 ∨ ¬ v 93 ∨ v 9
  c1667 : ¬ v 239 ∨ ¬ v 94 ∨ v 10
  c1671 : ¬ v 239 ∨ ¬ v 98 ∨ v 50
  c1672 : ¬ v 240 ∨ v 106
  c1674 : ¬ v 240 ∨ ¬ v 101 ∨ v 10
  c1675 : ¬ v 240 ∨ ¬ v 102 ∨ v 23
  c1679 : ¬ v 241 ∨ v 113
  c1682 : ¬ v 241 ∨ ¬ v 109 ∨ v 23
  c1683 : ¬ v 241 ∨ ¬ v 110 ∨ v 32
  c1684 : ¬ v 241 ∨ ¬ v 111 ∨ v 41
  c1686 : ¬ v 242 ∨ v 120
  c1691 : ¬ v 242 ∨ ¬ v 118 ∨ v 41
  c1692 : ¬ v 242 ∨ ¬ v 119 ∨ v 50
  c1693 : ¬ v 243 ∨ v 244 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249
  c1695 : ¬ v 244
  c1702 : ¬ v 245 ∨ v 92
  c1711 : ¬ v 246
  c1718 : ¬ v 247 ∨ v 106
  c1720 : ¬ v 247 ∨ ¬ v 101 ∨ v 12
  c1721 : ¬ v 247 ∨ ¬ v 102 ∨ v 24
  c1724 : ¬ v 247 ∨ ¬ v 105 ∨ v 51
  c1725 : ¬ v 248 ∨ v 113
  c1728 : ¬ v 248 ∨ ¬ v 109 ∨ v 24
  c1729 : ¬ v 248 ∨ ¬ v 110 ∨ v 33
  c1731 : ¬ v 248 ∨ ¬ v 112 ∨ v 51
  c1732 : ¬ v 249 ∨ v 120
  c1737 : ¬ v 249 ∨ ¬ v 118 ∨ v 42
  c1739 : ¬ v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254 ∨ v 255 ∨ v 256
  c1741 : ¬ v 251
  c1748 : ¬ v 252 ∨ v 92
  c1756 : ¬ v 253 ∨ v 99
  c1757 : ¬ v 253 ∨ ¬ v 93 ∨ v 13
  c1758 : ¬ v 253 ∨ ¬ v 94 ∨ v 14
  c1762 : ¬ v 253 ∨ ¬ v 98 ∨ v 52
  c1764 : ¬ v 254
  c1771 : ¬ v 255 ∨ v 113
  c1773 : ¬ v 255 ∨ ¬ v 108 ∨ v 14
  c1774 : ¬ v 255 ∨ ¬ v 109 ∨ v 25
  c1775 : ¬ v 255 ∨ ¬ v 110 ∨ v 34
  c1776 : ¬ v 255 ∨ ¬ v 111 ∨ v 43
  c1778 : ¬ v 256 ∨ v 120
  c1782 : ¬ v 256 ∨ ¬ v 117 ∨ v 34
  c1783 : ¬ v 256 ∨ ¬ v 118 ∨ v 43
  c1785 : ¬ v 257 ∨ v 258 ∨ v 259 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263
  c1787 : ¬ v 258
  c1794 : ¬ v 259 ∨ v 92
  c1802 : ¬ v 260 ∨ v 99
  c1803 : ¬ v 260 ∨ ¬ v 93 ∨ v 15
  c1804 : ¬ v 260 ∨ ¬ v 94 ∨ v 16
  c1808 : ¬ v 260 ∨ ¬ v 98 ∨ v 53
  c1809 : ¬ v 261 ∨ v 106
  c1810 : ¬ v 261 ∨ ¬ v 100 ∨ v 15
  c1811 : ¬ v 261 ∨ ¬ v 101 ∨ v 16
  c1812 : ¬ v 261 ∨ ¬ v 102 ∨ v 26
  c1817 : ¬ v 262
  c1824 : ¬ v 263 ∨ v 120
  c1828 : ¬ v 263 ∨ ¬ v 117 ∨ v 35
  c1829 : ¬ v 263 ∨ ¬ v 118 ∨ v 44
  c1830 : ¬ v 263 ∨ ¬ v 119 ∨ v 53
  c1831 : ¬ v 264 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269 ∨ v 270
  c1833 : ¬ v 265
  c1840 : ¬ v 266 ∨ v 92
  c1848 : ¬ v 267 ∨ v 99
  c1849 : ¬ v 267 ∨ ¬ v 93 ∨ v 17
  c1854 : ¬ v 267 ∨ ¬ v 98 ∨ v 54
  c1855 : ¬ v 268 ∨ v 106
  c1856 : ¬ v 268 ∨ ¬ v 100 ∨ v 17
  c1857 : ¬ v 268 ∨ ¬ v 101 ∨ v 18
  c1858 : ¬ v 268 ∨ ¬ v 102 ∨ v 27
  c1861 : ¬ v 268 ∨ ¬ v 105 ∨ v 54
  c1862 : ¬ v 269 ∨ v 113
  c1864 : ¬ v 269 ∨ ¬ v 108 ∨ v 18
  c1865 : ¬ v 269 ∨ ¬ v 109 ∨ v 27
  c1866 : ¬ v 269 ∨ ¬ v 110 ∨ v 36

structure Input12 (v : Nat → Prop) : Prop where
  c1868 : ¬ v 269 ∨ ¬ v 112 ∨ v 54
  c1870 : ¬ v 270
  c1877 : v 271 ∨ v 66
  c1885 : v 272 ∨ v 273 ∨ v 274 ∨ v 275
  c1886 : ¬ v 272 ∨ v 271
  c1894 : ¬ v 272 ∨ ¬ v 276 ∨ v 2
  c1895 : ¬ v 272 ∨ ¬ v 277 ∨ v 5
  c1896 : ¬ v 272 ∨ ¬ v 278 ∨ v 7
  c1897 : ¬ v 272 ∨ ¬ v 279 ∨ v 9
  c1898 : ¬ v 272 ∨ ¬ v 280 ∨ v 11
  c1899 : ¬ v 272 ∨ ¬ v 281 ∨ v 13
  c1900 : ¬ v 272 ∨ ¬ v 282 ∨ v 15
  c1901 : ¬ v 272 ∨ ¬ v 283 ∨ v 17
  c1902 : ¬ v 273 ∨ v 66
  c1904 : ¬ v 273 ∨ ¬ v 67 ∨ v 2
  c1905 : ¬ v 273 ∨ ¬ v 68 ∨ v 5
  c1906 : ¬ v 273 ∨ ¬ v 69 ∨ v 7
  c1907 : ¬ v 273 ∨ ¬ v 70 ∨ v 9
  c1908 : ¬ v 273 ∨ ¬ v 71 ∨ v 11
  c1909 : ¬ v 273 ∨ ¬ v 72 ∨ v 13
  c1910 : ¬ v 273 ∨ ¬ v 73 ∨ v 15
  c1911 : ¬ v 273 ∨ ¬ v 74 ∨ v 17
  c1912 : ¬ v 274 ∨ v 145
  c1913 : ¬ v 274 ∨ ¬ v 152 ∨ v 2
  c1914 : ¬ v 274 ∨ ¬ v 159 ∨ v 5
  c1915 : ¬ v 274 ∨ ¬ v 166 ∨ v 7
  c1916 : ¬ v 274 ∨ ¬ v 173 ∨ v 9
  c1917 : ¬ v 274 ∨ ¬ v 180 ∨ v 11
  c1918 : ¬ v 274 ∨ ¬ v 187 ∨ v 13
  c1919 : ¬ v 274 ∨ ¬ v 194 ∨ v 15
  c1920 : ¬ v 274 ∨ ¬ v 201 ∨ v 17
  c1921 : ¬ v 275 ∨ v 208
  c1922 : ¬ v 275 ∨ ¬ v 215 ∨ v 2
  c1923 : ¬ v 275 ∨ ¬ v 222 ∨ v 5
  c1924 : ¬ v 275 ∨ ¬ v 229 ∨ v 7
  c1925 : ¬ v 275 ∨ ¬ v 236 ∨ v 9
  c1926 : ¬ v 275 ∨ ¬ v 243 ∨ v 11
  c1927 : ¬ v 275 ∨ ¬ v 250 ∨ v 13
  c1928 : ¬ v 275 ∨ ¬ v 257 ∨ v 15
  c1929 : ¬ v 275 ∨ ¬ v 264 ∨ v 17
  c1930 : v 276 ∨ v 67
  c1938 : v 284 ∨ v 285 ∨ v 286 ∨ v 287
  c1939 : ¬ v 284 ∨ v 276
  c1947 : ¬ v 284 ∨ ¬ v 271 ∨ v 3
  c1948 : ¬ v 284 ∨ ¬ v 277 ∨ v 6
  c1949 : ¬ v 284 ∨ ¬ v 278 ∨ v 8
  c1950 : ¬ v 284 ∨ ¬ v 279 ∨ v 10
  c1951 : ¬ v 284 ∨ ¬ v 280 ∨ v 12
  c1952 : ¬ v 284 ∨ ¬ v 281 ∨ v 14
  c1953 : ¬ v 284 ∨ ¬ v 282 ∨ v 16
  c1954 : ¬ v 284 ∨ ¬ v 283 ∨ v 18
  c1955 : ¬ v 285 ∨ v 67
  c1957 : ¬ v 285 ∨ ¬ v 66 ∨ v 3
  c1958 : ¬ v 285 ∨ ¬ v 68 ∨ v 6
  c1959 : ¬ v 285 ∨ ¬ v 69 ∨ v 8
  c1960 : ¬ v 285 ∨ ¬ v 70 ∨ v 10
  c1961 : ¬ v 285 ∨ ¬ v 71 ∨ v 12
  c1962 : ¬ v 285 ∨ ¬ v 72 ∨ v 14
  c1963 : ¬ v 285 ∨ ¬ v 73 ∨ v 16
  c1964 : ¬ v 285 ∨ ¬ v 74 ∨ v 18
  c1965 : ¬ v 286 ∨ v 152
  c1966 : ¬ v 286 ∨ ¬ v 145 ∨ v 3
  c1967 : ¬ v 286 ∨ ¬ v 159 ∨ v 6
  c1968 : ¬ v 286 ∨ ¬ v 166 ∨ v 8
  c1969 : ¬ v 286 ∨ ¬ v 173 ∨ v 10
  c1970 : ¬ v 286 ∨ ¬ v 180 ∨ v 12
  c1971 : ¬ v 286 ∨ ¬ v 187 ∨ v 14
  c1972 : ¬ v 286 ∨ ¬ v 194 ∨ v 16
  c1973 : ¬ v 286 ∨ ¬ v 201 ∨ v 18
  c1974 : ¬ v 287 ∨ v 215
  c1975 : ¬ v 287 ∨ ¬ v 208 ∨ v 3
  c1976 : ¬ v 287 ∨ ¬ v 222 ∨ v 6
  c1977 : ¬ v 287 ∨ ¬ v 229 ∨ v 8
  c1978 : ¬ v 287 ∨ ¬ v 236 ∨ v 10
  c1979 : ¬ v 287 ∨ ¬ v 243 ∨ v 12
  c1980 : ¬ v 287 ∨ ¬ v 250 ∨ v 14
  c1981 : ¬ v 287 ∨ ¬ v 257 ∨ v 16
  c1982 : ¬ v 287 ∨ ¬ v 264 ∨ v 18
  c1983 : v 277 ∨ v 68
  c1991 : v 288 ∨ v 289 ∨ v 290 ∨ v 291

structure Input13 (v : Nat → Prop) : Prop where
  c1992 : ¬ v 288 ∨ v 277
  c2000 : ¬ v 288 ∨ ¬ v 271 ∨ v 19
  c2001 : ¬ v 288 ∨ ¬ v 276 ∨ v 20
  c2002 : ¬ v 288 ∨ ¬ v 278 ∨ v 22
  c2003 : ¬ v 288 ∨ ¬ v 279 ∨ v 23
  c2004 : ¬ v 288 ∨ ¬ v 280 ∨ v 24
  c2005 : ¬ v 288 ∨ ¬ v 281 ∨ v 25
  c2006 : ¬ v 288 ∨ ¬ v 282 ∨ v 26
  c2007 : ¬ v 288 ∨ ¬ v 283 ∨ v 27
  c2008 : ¬ v 289 ∨ v 68
  c2010 : ¬ v 289 ∨ ¬ v 66 ∨ v 19
  c2011 : ¬ v 289 ∨ ¬ v 67 ∨ v 20
  c2012 : ¬ v 289 ∨ ¬ v 69 ∨ v 22
  c2013 : ¬ v 289 ∨ ¬ v 70 ∨ v 23
  c2014 : ¬ v 289 ∨ ¬ v 71 ∨ v 24
  c2015 : ¬ v 289 ∨ ¬ v 72 ∨ v 25
  c2016 : ¬ v 289 ∨ ¬ v 73 ∨ v 26
  c2017 : ¬ v 289 ∨ ¬ v 74 ∨ v 27
  c2018 : ¬ v 290 ∨ v 159
  c2019 : ¬ v 290 ∨ ¬ v 145 ∨ v 19
  c2020 : ¬ v 290 ∨ ¬ v 152 ∨ v 20
  c2021 : ¬ v 290 ∨ ¬ v 166 ∨ v 22
  c2022 : ¬ v 290 ∨ ¬ v 173 ∨ v 23
  c2023 : ¬ v 290 ∨ ¬ v 180 ∨ v 24
  c2024 : ¬ v 290 ∨ ¬ v 187 ∨ v 25
  c2025 : ¬ v 290 ∨ ¬ v 194 ∨ v 26
  c2026 : ¬ v 290 ∨ ¬ v 201 ∨ v 27
  c2027 : ¬ v 291 ∨ v 222
  c2028 : ¬ v 291 ∨ ¬ v 208 ∨ v 19
  c2029 : ¬ v 291 ∨ ¬ v 215 ∨ v 20
  c2030 : ¬ v 291 ∨ ¬ v 229 ∨ v 22
  c2031 : ¬ v 291 ∨ ¬ v 236 ∨ v 23
  c2032 : ¬ v 291 ∨ ¬ v 243 ∨ v 24
  c2033 : ¬ v 291 ∨ ¬ v 250 ∨ v 25
  c2034 : ¬ v 291 ∨ ¬ v 257 ∨ v 26
  c2035 : ¬ v 291 ∨ ¬ v 264 ∨ v 27
  c2036 : v 278 ∨ v 69
  c2044 : v 292 ∨ v 293 ∨ v 294 ∨ v 295
  c2045 : ¬ v 292 ∨ v 278
  c2053 : ¬ v 292 ∨ ¬ v 271 ∨ v 28
  c2054 : ¬ v 292 ∨ ¬ v 276 ∨ v 29
  c2055 : ¬ v 292 ∨ ¬ v 277 ∨ v 30
  c2056 : ¬ v 292 ∨ ¬ v 279 ∨ v 32
  c2057 : ¬ v 292 ∨ ¬ v 280 ∨ v 33
  c2058 : ¬ v 292 ∨ ¬ v 281 ∨ v 34
  c2059 : ¬ v 292 ∨ ¬ v 282 ∨ v 35
  c2060 : ¬ v 292 ∨ ¬ v 283 ∨ v 36
  c2061 : ¬ v 293 ∨ v 69
  c2063 : ¬ v 293 ∨ ¬ v 66 ∨ v 28
  c2064 : ¬ v 293 ∨ ¬ v 67 ∨ v 29
  c2065 : ¬ v 293 ∨ ¬ v 68 ∨ v 30
  c2066 : ¬ v 293 ∨ ¬ v 70 ∨ v 32
  c2067 : ¬ v 293 ∨ ¬ v 71 ∨ v 33
  c2068 : ¬ v 293 ∨ ¬ v 72 ∨ v 34
  c2069 : ¬ v 293 ∨ ¬ v 73 ∨ v 35
  c2070 : ¬ v 293 ∨ ¬ v 74 ∨ v 36
  c2071 : ¬ v 294 ∨ v 166
  c2072 : ¬ v 294 ∨ ¬ v 145 ∨ v 28
  c2073 : ¬ v 294 ∨ ¬ v 152 ∨ v 29
  c2074 : ¬ v 294 ∨ ¬ v 159 ∨ v 30
  c2075 : ¬ v 294 ∨ ¬ v 173 ∨ v 32
  c2076 : ¬ v 294 ∨ ¬ v 180 ∨ v 33
  c2077 : ¬ v 294 ∨ ¬ v 187 ∨ v 34
  c2078 : ¬ v 294 ∨ ¬ v 194 ∨ v 35
  c2079 : ¬ v 294 ∨ ¬ v 201 ∨ v 36
  c2080 : ¬ v 295 ∨ v 229
  c2081 : ¬ v 295 ∨ ¬ v 208 ∨ v 28
  c2082 : ¬ v 295 ∨ ¬ v 215 ∨ v 29
  c2083 : ¬ v 295 ∨ ¬ v 222 ∨ v 30
  c2084 : ¬ v 295 ∨ ¬ v 236 ∨ v 32
  c2085 : ¬ v 295 ∨ ¬ v 243 ∨ v 33
  c2086 : ¬ v 295 ∨ ¬ v 250 ∨ v 34
  c2087 : ¬ v 295 ∨ ¬ v 257 ∨ v 35
  c2088 : ¬ v 295 ∨ ¬ v 264 ∨ v 36
  c2089 : v 279 ∨ v 70
  c2097 : v 296 ∨ v 297 ∨ v 298 ∨ v 299
  c2098 : ¬ v 296 ∨ v 279
  c2106 : ¬ v 296 ∨ ¬ v 271 ∨ v 37
  c2107 : ¬ v 296 ∨ ¬ v 276 ∨ v 38
  c2108 : ¬ v 296 ∨ ¬ v 277 ∨ v 39

structure Input14 (v : Nat → Prop) : Prop where
  c2109 : ¬ v 296 ∨ ¬ v 278 ∨ v 40
  c2110 : ¬ v 296 ∨ ¬ v 280 ∨ v 42
  c2111 : ¬ v 296 ∨ ¬ v 281 ∨ v 43
  c2112 : ¬ v 296 ∨ ¬ v 282 ∨ v 44
  c2113 : ¬ v 296 ∨ ¬ v 283 ∨ v 45
  c2114 : ¬ v 297 ∨ v 70
  c2116 : ¬ v 297 ∨ ¬ v 66 ∨ v 37
  c2117 : ¬ v 297 ∨ ¬ v 67 ∨ v 38
  c2118 : ¬ v 297 ∨ ¬ v 68 ∨ v 39
  c2119 : ¬ v 297 ∨ ¬ v 69 ∨ v 40
  c2120 : ¬ v 297 ∨ ¬ v 71 ∨ v 42
  c2121 : ¬ v 297 ∨ ¬ v 72 ∨ v 43
  c2122 : ¬ v 297 ∨ ¬ v 73 ∨ v 44
  c2123 : ¬ v 297 ∨ ¬ v 74 ∨ v 45
  c2124 : ¬ v 298 ∨ v 173
  c2125 : ¬ v 298 ∨ ¬ v 145 ∨ v 37
  c2126 : ¬ v 298 ∨ ¬ v 152 ∨ v 38
  c2127 : ¬ v 298 ∨ ¬ v 159 ∨ v 39
  c2128 : ¬ v 298 ∨ ¬ v 166 ∨ v 40
  c2129 : ¬ v 298 ∨ ¬ v 180 ∨ v 42
  c2130 : ¬ v 298 ∨ ¬ v 187 ∨ v 43
  c2131 : ¬ v 298 ∨ ¬ v 194 ∨ v 44
  c2132 : ¬ v 298 ∨ ¬ v 201 ∨ v 45
  c2133 : ¬ v 299 ∨ v 236
  c2134 : ¬ v 299 ∨ ¬ v 208 ∨ v 37
  c2135 : ¬ v 299 ∨ ¬ v 215 ∨ v 38
  c2136 : ¬ v 299 ∨ ¬ v 222 ∨ v 39
  c2137 : ¬ v 299 ∨ ¬ v 229 ∨ v 40
  c2138 : ¬ v 299 ∨ ¬ v 243 ∨ v 42
  c2139 : ¬ v 299 ∨ ¬ v 250 ∨ v 43
  c2140 : ¬ v 299 ∨ ¬ v 257 ∨ v 44
  c2141 : ¬ v 299 ∨ ¬ v 264 ∨ v 45
  c2142 : v 280 ∨ v 71
  c2150 : ¬ v 93 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303
  c2151 : ¬ v 300 ∨ v 280
  c2159 : ¬ v 300 ∨ ¬ v 271 ∨ v 1
  c2160 : ¬ v 300 ∨ ¬ v 276 ∨ v 2
  c2161 : ¬ v 300 ∨ ¬ v 277 ∨ v 5
  c2162 : ¬ v 300 ∨ ¬ v 278 ∨ v 7
  c2163 : ¬ v 300 ∨ ¬ v 279 ∨ v 9
  c2164 : ¬ v 300 ∨ ¬ v 281 ∨ v 13
  c2165 : ¬ v 300 ∨ ¬ v 282 ∨ v 15
  c2166 : ¬ v 300 ∨ ¬ v 283 ∨ v 17
  c2167 : ¬ v 301 ∨ v 71
  c2169 : ¬ v 301 ∨ ¬ v 66 ∨ v 1
  c2170 : ¬ v 301 ∨ ¬ v 67 ∨ v 2
  c2171 : ¬ v 301 ∨ ¬ v 68 ∨ v 5
  c2172 : ¬ v 301 ∨ ¬ v 69 ∨ v 7
  c2173 : ¬ v 301 ∨ ¬ v 70 ∨ v 9
  c2174 : ¬ v 301 ∨ ¬ v 72 ∨ v 13
  c2175 : ¬ v 301 ∨ ¬ v 73 ∨ v 15
  c2176 : ¬ v 301 ∨ ¬ v 74 ∨ v 17
  c2177 : ¬ v 302 ∨ v 180
  c2178 : ¬ v 302 ∨ ¬ v 145 ∨ v 1
  c2179 : ¬ v 302 ∨ ¬ v 152 ∨ v 2
  c2180 : ¬ v 302 ∨ ¬ v 159 ∨ v 5
  c2181 : ¬ v 302 ∨ ¬ v 166 ∨ v 7
  c2182 : ¬ v 302 ∨ ¬ v 173 ∨ v 9
  c2183 : ¬ v 302 ∨ ¬ v 187 ∨ v 13
  c2184 : ¬ v 302 ∨ ¬ v 194 ∨ v 15
  c2185 : ¬ v 302 ∨ ¬ v 201 ∨ v 17
  c2186 : ¬ v 303 ∨ v 243
  c2187 : ¬ v 303 ∨ ¬ v 208 ∨ v 1
  c2188 : ¬ v 303 ∨ ¬ v 215 ∨ v 2
  c2189 : ¬ v 303 ∨ ¬ v 222 ∨ v 5
  c2190 : ¬ v 303 ∨ ¬ v 229 ∨ v 7
  c2191 : ¬ v 303 ∨ ¬ v 236 ∨ v 9
  c2192 : ¬ v 303 ∨ ¬ v 250 ∨ v 13
  c2193 : ¬ v 303 ∨ ¬ v 257 ∨ v 15
  c2194 : ¬ v 303 ∨ ¬ v 264 ∨ v 17
  c2195 : ¬ v 94 ∨ v 304 ∨ v 305 ∨ v 306 ∨ v 307
  c2196 : ¬ v 304 ∨ v 280
  c2204 : ¬ v 304 ∨ ¬ v 271 ∨ v 3
  c2205 : ¬ v 304 ∨ ¬ v 276 ∨ v 4
  c2206 : ¬ v 304 ∨ ¬ v 277 ∨ v 6
  c2207 : ¬ v 304 ∨ ¬ v 278 ∨ v 8
  c2208 : ¬ v 304 ∨ ¬ v 279 ∨ v 10
  c2209 : ¬ v 304 ∨ ¬ v 281 ∨ v 14
  c2210 : ¬ v 304 ∨ ¬ v 282 ∨ v 16
  c2211 : ¬ v 304 ∨ ¬ v 283 ∨ v 18

structure Input15 (v : Nat → Prop) : Prop where
  c2212 : ¬ v 305 ∨ v 71
  c2214 : ¬ v 305 ∨ ¬ v 66 ∨ v 3
  c2215 : ¬ v 305 ∨ ¬ v 67 ∨ v 4
  c2216 : ¬ v 305 ∨ ¬ v 68 ∨ v 6
  c2217 : ¬ v 305 ∨ ¬ v 69 ∨ v 8
  c2218 : ¬ v 305 ∨ ¬ v 70 ∨ v 10
  c2219 : ¬ v 305 ∨ ¬ v 72 ∨ v 14
  c2220 : ¬ v 305 ∨ ¬ v 73 ∨ v 16
  c2221 : ¬ v 305 ∨ ¬ v 74 ∨ v 18
  c2222 : ¬ v 306 ∨ v 180
  c2223 : ¬ v 306 ∨ ¬ v 145 ∨ v 3
  c2224 : ¬ v 306 ∨ ¬ v 152 ∨ v 4
  c2225 : ¬ v 306 ∨ ¬ v 159 ∨ v 6
  c2226 : ¬ v 306 ∨ ¬ v 166 ∨ v 8
  c2227 : ¬ v 306 ∨ ¬ v 173 ∨ v 10
  c2228 : ¬ v 306 ∨ ¬ v 187 ∨ v 14
  c2229 : ¬ v 306 ∨ ¬ v 194 ∨ v 16
  c2230 : ¬ v 306 ∨ ¬ v 201 ∨ v 18
  c2231 : ¬ v 307 ∨ v 243
  c2232 : ¬ v 307 ∨ ¬ v 208 ∨ v 3
  c2233 : ¬ v 307 ∨ ¬ v 215 ∨ v 4
  c2234 : ¬ v 307 ∨ ¬ v 222 ∨ v 6
  c2235 : ¬ v 307 ∨ ¬ v 229 ∨ v 8
  c2236 : ¬ v 307 ∨ ¬ v 236 ∨ v 10
  c2237 : ¬ v 307 ∨ ¬ v 250 ∨ v 14
  c2238 : ¬ v 307 ∨ ¬ v 257 ∨ v 16
  c2239 : ¬ v 307 ∨ ¬ v 264 ∨ v 18
  c2240 : ¬ v 95 ∨ v 308 ∨ v 309 ∨ v 310 ∨ v 311
  c2241 : ¬ v 308 ∨ v 280
  c2249 : ¬ v 308 ∨ ¬ v 271 ∨ v 19
  c2250 : ¬ v 308 ∨ ¬ v 276 ∨ v 20
  c2251 : ¬ v 308 ∨ ¬ v 277 ∨ v 21
  c2252 : ¬ v 308 ∨ ¬ v 278 ∨ v 22
  c2253 : ¬ v 308 ∨ ¬ v 279 ∨ v 23
  c2254 : ¬ v 308 ∨ ¬ v 281 ∨ v 25
  c2255 : ¬ v 308 ∨ ¬ v 282 ∨ v 26
  c2256 : ¬ v 308 ∨ ¬ v 283 ∨ v 27
  c2257 : ¬ v 309 ∨ v 71
  c2259 : ¬ v 309 ∨ ¬ v 66 ∨ v 19
  c2260 : ¬ v 309 ∨ ¬ v 67 ∨ v 20
  c2261 : ¬ v 309 ∨ ¬ v 68 ∨ v 21
  c2262 : ¬ v 309 ∨ ¬ v 69 ∨ v 22
  c2263 : ¬ v 309 ∨ ¬ v 70 ∨ v 23
  c2264 : ¬ v 309 ∨ ¬ v 72 ∨ v 25
  c2265 : ¬ v 309 ∨ ¬ v 73 ∨ v 26
  c2266 : ¬ v 309 ∨ ¬ v 74 ∨ v 27
  c2267 : ¬ v 310 ∨ v 180
  c2268 : ¬ v 310 ∨ ¬ v 145 ∨ v 19
  c2269 : ¬ v 310 ∨ ¬ v 152 ∨ v 20
  c2270 : ¬ v 310 ∨ ¬ v 159 ∨ v 21
  c2271 : ¬ v 310 ∨ ¬ v 166 ∨ v 22
  c2272 : ¬ v 310 ∨ ¬ v 173 ∨ v 23
  c2273 : ¬ v 310 ∨ ¬ v 187 ∨ v 25
  c2274 : ¬ v 310 ∨ ¬ v 194 ∨ v 26
  c2275 : ¬ v 310 ∨ ¬ v 201 ∨ v 27
  c2276 : ¬ v 311 ∨ v 243
  c2277 : ¬ v 311 ∨ ¬ v 208 ∨ v 19
  c2278 : ¬ v 311 ∨ ¬ v 215 ∨ v 20
  c2279 : ¬ v 311 ∨ ¬ v 222 ∨ v 21
  c2280 : ¬ v 311 ∨ ¬ v 229 ∨ v 22
  c2281 : ¬ v 311 ∨ ¬ v 236 ∨ v 23
  c2282 : ¬ v 311 ∨ ¬ v 250 ∨ v 25
  c2283 : ¬ v 311 ∨ ¬ v 257 ∨ v 26
  c2284 : ¬ v 311 ∨ ¬ v 264 ∨ v 27
  c2285 : ¬ v 96 ∨ v 312 ∨ v 313 ∨ v 314 ∨ v 315
  c2286 : ¬ v 312 ∨ v 280
  c2294 : ¬ v 312 ∨ ¬ v 271 ∨ v 28
  c2295 : ¬ v 312 ∨ ¬ v 276 ∨ v 29
  c2297 : ¬ v 312 ∨ ¬ v 278 ∨ v 31
  c2304 : ¬ v 313 ∨ ¬ v 66 ∨ v 28
  c2305 : ¬ v 313 ∨ ¬ v 67 ∨ v 29
  c2307 : ¬ v 313 ∨ ¬ v 69 ∨ v 31
  c2308 : ¬ v 313 ∨ ¬ v 70 ∨ v 32
  c2313 : ¬ v 314 ∨ ¬ v 145 ∨ v 28
  c2314 : ¬ v 314 ∨ ¬ v 152 ∨ v 29
  c2316 : ¬ v 314 ∨ ¬ v 166 ∨ v 31
  c2321 : ¬ v 315 ∨ v 243
  c2322 : ¬ v 315 ∨ ¬ v 208 ∨ v 28
  c2324 : ¬ v 315 ∨ ¬ v 222 ∨ v 30
  c2325 : ¬ v 315 ∨ ¬ v 229 ∨ v 31

structure Input16 (v : Nat → Prop) : Prop where
  c2328 : ¬ v 315 ∨ ¬ v 257 ∨ v 35
  c2375 : ¬ v 98 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323
  c2376 : ¬ v 320 ∨ v 280
  c2384 : ¬ v 320 ∨ ¬ v 271 ∨ v 46
  c2385 : ¬ v 320 ∨ ¬ v 276 ∨ v 47
  c2386 : ¬ v 320 ∨ ¬ v 277 ∨ v 48
  c2387 : ¬ v 320 ∨ ¬ v 278 ∨ v 49
  c2388 : ¬ v 320 ∨ ¬ v 279 ∨ v 50
  c2389 : ¬ v 320 ∨ ¬ v 281 ∨ v 52
  c2391 : ¬ v 320 ∨ ¬ v 283 ∨ v 54
  c2392 : ¬ v 321 ∨ v 71
  c2394 : ¬ v 321 ∨ ¬ v 66 ∨ v 46
  c2395 : ¬ v 321 ∨ ¬ v 67 ∨ v 47
  c2396 : ¬ v 321 ∨ ¬ v 68 ∨ v 48
  c2397 : ¬ v 321 ∨ ¬ v 69 ∨ v 49
  c2398 : ¬ v 321 ∨ ¬ v 70 ∨ v 50
  c2401 : ¬ v 321 ∨ ¬ v 74 ∨ v 54
  c2403 : ¬ v 322
  c2412 : ¬ v 323 ∨ v 243
  c2414 : ¬ v 323 ∨ ¬ v 215 ∨ v 47
  c2415 : ¬ v 323 ∨ ¬ v 222 ∨ v 48
  c2417 : ¬ v 323 ∨ ¬ v 236 ∨ v 50
  c2418 : ¬ v 323 ∨ ¬ v 250 ∨ v 52
  c2419 : ¬ v 323 ∨ ¬ v 257 ∨ v 53
  c2420 : ¬ v 323 ∨ ¬ v 264 ∨ v 54
  c2421 : ¬ v 99 ∨ v 324 ∨ v 325 ∨ v 326 ∨ v 327
  c2422 : ¬ v 324 ∨ v 280
  c2430 : ¬ v 324 ∨ ¬ v 271 ∨ v 55
  c2431 : ¬ v 324 ∨ ¬ v 276 ∨ v 56
  c2432 : ¬ v 324 ∨ ¬ v 277 ∨ v 57
  c2433 : ¬ v 324 ∨ ¬ v 278 ∨ v 58
  c2434 : ¬ v 324 ∨ ¬ v 279 ∨ v 59
  c2435 : ¬ v 324 ∨ ¬ v 281 ∨ v 61
  c2436 : ¬ v 324 ∨ ¬ v 282 ∨ v 62
  c2437 : ¬ v 324 ∨ ¬ v 283 ∨ v 63
  c2438 : ¬ v 325 ∨ v 71
  c2440 : ¬ v 325 ∨ ¬ v 66 ∨ v 55
  c2441 : ¬ v 325 ∨ ¬ v 67 ∨ v 56
  c2442 : ¬ v 325 ∨ ¬ v 68 ∨ v 57
  c2443 : ¬ v 325 ∨ ¬ v 69 ∨ v 58
  c2444 : ¬ v 325 ∨ ¬ v 70 ∨ v 59
  c2445 : ¬ v 325 ∨ ¬ v 72 ∨ v 61
  c2446 : ¬ v 325 ∨ ¬ v 73 ∨ v 62
  c2447 : ¬ v 325 ∨ ¬ v 74 ∨ v 63
  c2448 : ¬ v 326 ∨ v 180
  c2450 : ¬ v 326 ∨ ¬ v 152 ∨ v 56
  c2451 : ¬ v 326 ∨ ¬ v 159 ∨ v 57
  c2452 : ¬ v 326 ∨ ¬ v 166 ∨ v 58
  c2453 : ¬ v 326 ∨ ¬ v 173 ∨ v 59
  c2454 : ¬ v 326 ∨ ¬ v 187 ∨ v 61
  c2456 : ¬ v 326 ∨ ¬ v 201 ∨ v 63
  c2458 : ¬ v 327
  c2467 : v 281 ∨ v 72
  c2475 : ¬ v 100 ∨ v 328 ∨ v 329 ∨ v 330 ∨ v 331
  c2476 : ¬ v 328 ∨ v 281
  c2484 : ¬ v 328 ∨ ¬ v 271 ∨ v 1
  c2485 : ¬ v 328 ∨ ¬ v 276 ∨ v 2
  c2486 : ¬ v 328 ∨ ¬ v 277 ∨ v 5
  c2487 : ¬ v 328 ∨ ¬ v 278 ∨ v 7
  c2488 : ¬ v 328 ∨ ¬ v 279 ∨ v 9
  c2489 : ¬ v 328 ∨ ¬ v 280 ∨ v 11
  c2490 : ¬ v 328 ∨ ¬ v 282 ∨ v 15
  c2491 : ¬ v 328 ∨ ¬ v 283 ∨ v 17
  c2492 : ¬ v 329 ∨ v 72
  c2494 : ¬ v 329 ∨ ¬ v 66 ∨ v 1
  c2495 : ¬ v 329 ∨ ¬ v 67 ∨ v 2
  c2496 : ¬ v 329 ∨ ¬ v 68 ∨ v 5
  c2497 : ¬ v 329 ∨ ¬ v 69 ∨ v 7
  c2498 : ¬ v 329 ∨ ¬ v 70 ∨ v 9
  c2499 : ¬ v 329 ∨ ¬ v 71 ∨ v 11
  c2500 : ¬ v 329 ∨ ¬ v 73 ∨ v 15
  c2501 : ¬ v 329 ∨ ¬ v 74 ∨ v 17
  c2502 : ¬ v 330 ∨ v 187
  c2503 : ¬ v 330 ∨ ¬ v 145 ∨ v 1
  c2504 : ¬ v 330 ∨ ¬ v 152 ∨ v 2
  c2505 : ¬ v 330 ∨ ¬ v 159 ∨ v 5
  c2506 : ¬ v 330 ∨ ¬ v 166 ∨ v 7
  c2507 : ¬ v 330 ∨ ¬ v 173 ∨ v 9
  c2508 : ¬ v 330 ∨ ¬ v 180 ∨ v 11
  c2509 : ¬ v 330 ∨ ¬ v 194 ∨ v 15

structure Input17 (v : Nat → Prop) : Prop where
  c2510 : ¬ v 330 ∨ ¬ v 201 ∨ v 17
  c2511 : ¬ v 331 ∨ v 250
  c2512 : ¬ v 331 ∨ ¬ v 208 ∨ v 1
  c2513 : ¬ v 331 ∨ ¬ v 215 ∨ v 2
  c2514 : ¬ v 331 ∨ ¬ v 222 ∨ v 5
  c2515 : ¬ v 331 ∨ ¬ v 229 ∨ v 7
  c2516 : ¬ v 331 ∨ ¬ v 236 ∨ v 9
  c2517 : ¬ v 331 ∨ ¬ v 243 ∨ v 11
  c2518 : ¬ v 331 ∨ ¬ v 257 ∨ v 15
  c2519 : ¬ v 331 ∨ ¬ v 264 ∨ v 17
  c2520 : ¬ v 101 ∨ v 332 ∨ v 333 ∨ v 334 ∨ v 335
  c2521 : ¬ v 332 ∨ v 281
  c2529 : ¬ v 332 ∨ ¬ v 271 ∨ v 3
  c2530 : ¬ v 332 ∨ ¬ v 276 ∨ v 4
  c2531 : ¬ v 332 ∨ ¬ v 277 ∨ v 6
  c2532 : ¬ v 332 ∨ ¬ v 278 ∨ v 8
  c2533 : ¬ v 332 ∨ ¬ v 279 ∨ v 10
  c2534 : ¬ v 332 ∨ ¬ v 280 ∨ v 12
  c2535 : ¬ v 332 ∨ ¬ v 282 ∨ v 16
  c2536 : ¬ v 332 ∨ ¬ v 283 ∨ v 18
  c2537 : ¬ v 333 ∨ v 72
  c2539 : ¬ v 333 ∨ ¬ v 66 ∨ v 3
  c2540 : ¬ v 333 ∨ ¬ v 67 ∨ v 4
  c2541 : ¬ v 333 ∨ ¬ v 68 ∨ v 6
  c2542 : ¬ v 333 ∨ ¬ v 69 ∨ v 8
  c2543 : ¬ v 333 ∨ ¬ v 70 ∨ v 10
  c2544 : ¬ v 333 ∨ ¬ v 71 ∨ v 12
  c2545 : ¬ v 333 ∨ ¬ v 73 ∨ v 16
  c2546 : ¬ v 333 ∨ ¬ v 74 ∨ v 18
  c2547 : ¬ v 334 ∨ v 187
  c2548 : ¬ v 334 ∨ ¬ v 145 ∨ v 3
  c2549 : ¬ v 334 ∨ ¬ v 152 ∨ v 4
  c2550 : ¬ v 334 ∨ ¬ v 159 ∨ v 6
  c2551 : ¬ v 334 ∨ ¬ v 166 ∨ v 8
  c2552 : ¬ v 334 ∨ ¬ v 173 ∨ v 10
  c2553 : ¬ v 334 ∨ ¬ v 180 ∨ v 12
  c2554 : ¬ v 334 ∨ ¬ v 194 ∨ v 16
  c2555 : ¬ v 334 ∨ ¬ v 201 ∨ v 18
  c2556 : ¬ v 335 ∨ v 250
  c2557 : ¬ v 335 ∨ ¬ v 208 ∨ v 3
  c2558 : ¬ v 335 ∨ ¬ v 215 ∨ v 4
  c2559 : ¬ v 335 ∨ ¬ v 222 ∨ v 6
  c2560 : ¬ v 335 ∨ ¬ v 229 ∨ v 8
  c2561 : ¬ v 335 ∨ ¬ v 236 ∨ v 10
  c2562 : ¬ v 335 ∨ ¬ v 243 ∨ v 12
  c2563 : ¬ v 335 ∨ ¬ v 257 ∨ v 16
  c2564 : ¬ v 335 ∨ ¬ v 264 ∨ v 18
  c2565 : ¬ v 102 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339
  c2566 : ¬ v 336 ∨ v 281
  c2574 : ¬ v 336 ∨ ¬ v 271 ∨ v 19
  c2575 : ¬ v 336 ∨ ¬ v 276 ∨ v 20
  c2576 : ¬ v 336 ∨ ¬ v 277 ∨ v 21
  c2577 : ¬ v 336 ∨ ¬ v 278 ∨ v 22
  c2578 : ¬ v 336 ∨ ¬ v 279 ∨ v 23
  c2579 : ¬ v 336 ∨ ¬ v 280 ∨ v 24
  c2580 : ¬ v 336 ∨ ¬ v 282 ∨ v 26
  c2581 : ¬ v 336 ∨ ¬ v 283 ∨ v 27
  c2582 : ¬ v 337 ∨ v 72
  c2584 : ¬ v 337 ∨ ¬ v 66 ∨ v 19
  c2585 : ¬ v 337 ∨ ¬ v 67 ∨ v 20
  c2586 : ¬ v 337 ∨ ¬ v 68 ∨ v 21
  c2587 : ¬ v 337 ∨ ¬ v 69 ∨ v 22
  c2588 : ¬ v 337 ∨ ¬ v 70 ∨ v 23
  c2589 : ¬ v 337 ∨ ¬ v 71 ∨ v 24
  c2590 : ¬ v 337 ∨ ¬ v 73 ∨ v 26
  c2591 : ¬ v 337 ∨ ¬ v 74 ∨ v 27
  c2592 : ¬ v 338 ∨ v 187
  c2593 : ¬ v 338 ∨ ¬ v 145 ∨ v 19
  c2594 : ¬ v 338 ∨ ¬ v 152 ∨ v 20
  c2595 : ¬ v 338 ∨ ¬ v 159 ∨ v 21
  c2596 : ¬ v 338 ∨ ¬ v 166 ∨ v 22
  c2597 : ¬ v 338 ∨ ¬ v 173 ∨ v 23
  c2598 : ¬ v 338 ∨ ¬ v 180 ∨ v 24
  c2599 : ¬ v 338 ∨ ¬ v 194 ∨ v 26
  c2600 : ¬ v 338 ∨ ¬ v 201 ∨ v 27
  c2601 : ¬ v 339 ∨ v 250
  c2602 : ¬ v 339 ∨ ¬ v 208 ∨ v 19
  c2603 : ¬ v 339 ∨ ¬ v 215 ∨ v 20
  c2604 : ¬ v 339 ∨ ¬ v 222 ∨ v 21
  c2605 : ¬ v 339 ∨ ¬ v 229 ∨ v 22

structure Input18 (v : Nat → Prop) : Prop where
  c2606 : ¬ v 339 ∨ ¬ v 236 ∨ v 23
  c2607 : ¬ v 339 ∨ ¬ v 243 ∨ v 24
  c2608 : ¬ v 339 ∨ ¬ v 257 ∨ v 26
  c2609 : ¬ v 339 ∨ ¬ v 264 ∨ v 27
  c2610 : ¬ v 103 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343
  c2611 : ¬ v 340 ∨ v 281
  c2619 : ¬ v 340 ∨ ¬ v 271 ∨ v 28
  c2620 : ¬ v 340 ∨ ¬ v 276 ∨ v 29
  c2621 : ¬ v 340 ∨ ¬ v 277 ∨ v 30
  c2622 : ¬ v 340 ∨ ¬ v 278 ∨ v 31
  c2623 : ¬ v 340 ∨ ¬ v 279 ∨ v 32
  c2624 : ¬ v 340 ∨ ¬ v 280 ∨ v 33
  c2625 : ¬ v 340 ∨ ¬ v 282 ∨ v 35
  c2626 : ¬ v 340 ∨ ¬ v 283 ∨ v 36
  c2627 : ¬ v 341 ∨ v 72
  c2629 : ¬ v 341 ∨ ¬ v 66 ∨ v 28
  c2630 : ¬ v 341 ∨ ¬ v 67 ∨ v 29
  c2631 : ¬ v 341 ∨ ¬ v 68 ∨ v 30
  c2632 : ¬ v 341 ∨ ¬ v 69 ∨ v 31
  c2633 : ¬ v 341 ∨ ¬ v 70 ∨ v 32
  c2634 : ¬ v 341 ∨ ¬ v 71 ∨ v 33
  c2635 : ¬ v 341 ∨ ¬ v 73 ∨ v 35
  c2636 : ¬ v 341 ∨ ¬ v 74 ∨ v 36
  c2637 : ¬ v 342 ∨ v 187
  c2638 : ¬ v 342 ∨ ¬ v 145 ∨ v 28
  c2639 : ¬ v 342 ∨ ¬ v 152 ∨ v 29
  c2640 : ¬ v 342 ∨ ¬ v 159 ∨ v 30
  c2641 : ¬ v 342 ∨ ¬ v 166 ∨ v 31
  c2642 : ¬ v 342 ∨ ¬ v 173 ∨ v 32
  c2643 : ¬ v 342 ∨ ¬ v 180 ∨ v 33
  c2644 : ¬ v 342 ∨ ¬ v 194 ∨ v 35
  c2645 : ¬ v 342 ∨ ¬ v 201 ∨ v 36
  c2646 : ¬ v 343 ∨ v 250
  c2647 : ¬ v 343 ∨ ¬ v 208 ∨ v 28
  c2648 : ¬ v 343 ∨ ¬ v 215 ∨ v 29
  c2649 : ¬ v 343 ∨ ¬ v 222 ∨ v 30
  c2650 : ¬ v 343 ∨ ¬ v 229 ∨ v 31
  c2651 : ¬ v 343 ∨ ¬ v 236 ∨ v 32
  c2652 : ¬ v 343 ∨ ¬ v 243 ∨ v 33
  c2653 : ¬ v 343 ∨ ¬ v 257 ∨ v 35
  c2654 : ¬ v 343 ∨ ¬ v 264 ∨ v 36
  c2655 : ¬ v 104 ∨ v 344 ∨ v 345 ∨ v 346 ∨ v 347
  c2656 : ¬ v 344 ∨ v 281
  c2664 : ¬ v 344 ∨ ¬ v 271 ∨ v 37
  c2665 : ¬ v 344 ∨ ¬ v 276 ∨ v 38
  c2666 : ¬ v 344 ∨ ¬ v 277 ∨ v 39
  c2668 : ¬ v 344 ∨ ¬ v 279 ∨ v 41
  c2669 : ¬ v 344 ∨ ¬ v 280 ∨ v 42
  c2671 : ¬ v 344 ∨ ¬ v 283 ∨ v 45
  c2672 : ¬ v 345 ∨ v 72
  c2674 : ¬ v 345 ∨ ¬ v 66 ∨ v 37
  c2675 : ¬ v 345 ∨ ¬ v 67 ∨ v 38
  c2676 : ¬ v 345 ∨ ¬ v 68 ∨ v 39
  c2677 : ¬ v 345 ∨ ¬ v 69 ∨ v 40
  c2678 : ¬ v 345 ∨ ¬ v 70 ∨ v 41
  c2679 : ¬ v 345 ∨ ¬ v 71 ∨ v 42
  c2680 : ¬ v 345 ∨ ¬ v 73 ∨ v 44
  c2681 : ¬ v 345 ∨ ¬ v 74 ∨ v 45
  c2682 : ¬ v 346 ∨ v 187
  c2683 : ¬ v 346 ∨ ¬ v 145 ∨ v 37
  c2684 : ¬ v 346 ∨ ¬ v 152 ∨ v 38
  c2685 : ¬ v 346 ∨ ¬ v 159 ∨ v 39
  c2686 : ¬ v 346 ∨ ¬ v 166 ∨ v 40
  c2687 : ¬ v 346 ∨ ¬ v 173 ∨ v 41
  c2688 : ¬ v 346 ∨ ¬ v 180 ∨ v 42
  c2690 : ¬ v 346 ∨ ¬ v 201 ∨ v 45
  c2691 : ¬ v 347 ∨ v 250
  c2692 : ¬ v 347 ∨ ¬ v 208 ∨ v 37
  c2693 : ¬ v 347 ∨ ¬ v 215 ∨ v 38
  c2694 : ¬ v 347 ∨ ¬ v 222 ∨ v 39
  c2695 : ¬ v 347 ∨ ¬ v 229 ∨ v 40
  c2696 : ¬ v 347 ∨ ¬ v 236 ∨ v 41
  c2697 : ¬ v 347 ∨ ¬ v 243 ∨ v 42
  c2699 : ¬ v 347 ∨ ¬ v 264 ∨ v 45
  c2700 : ¬ v 105 ∨ v 348 ∨ v 349 ∨ v 350 ∨ v 351
  c2701 : ¬ v 348 ∨ v 281
  c2709 : ¬ v 348 ∨ ¬ v 271 ∨ v 46
  c2710 : ¬ v 348 ∨ ¬ v 276 ∨ v 47
  c2711 : ¬ v 348 ∨ ¬ v 277 ∨ v 48
  c2712 : ¬ v 348 ∨ ¬ v 278 ∨ v 49

structure Input19 (v : Nat → Prop) : Prop where
  c2713 : ¬ v 348 ∨ ¬ v 279 ∨ v 50
  c2714 : ¬ v 348 ∨ ¬ v 280 ∨ v 51
  c2716 : ¬ v 348 ∨ ¬ v 283 ∨ v 54
  c2717 : ¬ v 349 ∨ v 72
  c2719 : ¬ v 349 ∨ ¬ v 66 ∨ v 46
  c2720 : ¬ v 349 ∨ ¬ v 67 ∨ v 47
  c2721 : ¬ v 349 ∨ ¬ v 68 ∨ v 48
  c2722 : ¬ v 349 ∨ ¬ v 69 ∨ v 49
  c2723 : ¬ v 349 ∨ ¬ v 70 ∨ v 50
  c2724 : ¬ v 349 ∨ ¬ v 71 ∨ v 51
  c2725 : ¬ v 349 ∨ ¬ v 73 ∨ v 53
  c2726 : ¬ v 349 ∨ ¬ v 74 ∨ v 54
  c2728 : ¬ v 350
  c2737 : ¬ v 351 ∨ v 250
  c2738 : ¬ v 351 ∨ ¬ v 208 ∨ v 46
  c2741 : ¬ v 351 ∨ ¬ v 229 ∨ v 49
  c2744 : ¬ v 351 ∨ ¬ v 257 ∨ v 53
  c2745 : ¬ v 351 ∨ ¬ v 264 ∨ v 54
  c2746 : ¬ v 106 ∨ v 352 ∨ v 353 ∨ v 354 ∨ v 355
  c2747 : ¬ v 352 ∨ v 281
  c2755 : ¬ v 352 ∨ ¬ v 271 ∨ v 55
  c2756 : ¬ v 352 ∨ ¬ v 276 ∨ v 56
  c2757 : ¬ v 352 ∨ ¬ v 277 ∨ v 57
  c2758 : ¬ v 352 ∨ ¬ v 278 ∨ v 58
  c2759 : ¬ v 352 ∨ ¬ v 279 ∨ v 59
  c2760 : ¬ v 352 ∨ ¬ v 280 ∨ v 60
  c2761 : ¬ v 352 ∨ ¬ v 282 ∨ v 62
  c2762 : ¬ v 352 ∨ ¬ v 283 ∨ v 63
  c2763 : ¬ v 353 ∨ v 72
  c2765 : ¬ v 353 ∨ ¬ v 66 ∨ v 55
  c2766 : ¬ v 353 ∨ ¬ v 67 ∨ v 56
  c2768 : ¬ v 353 ∨ ¬ v 69 ∨ v 58
  c2769 : ¬ v 353 ∨ ¬ v 70 ∨ v 59
  c2770 : ¬ v 353 ∨ ¬ v 71 ∨ v 60
  c2772 : ¬ v 353 ∨ ¬ v 74 ∨ v 63
  c2773 : ¬ v 354 ∨ v 187
  c2777 : ¬ v 354 ∨ ¬ v 166 ∨ v 58
  c2779 : ¬ v 354 ∨ ¬ v 180 ∨ v 60
  c2781 : ¬ v 354 ∨ ¬ v 201 ∨ v 63
  c2783 : ¬ v 355
  c2792 : v 282 ∨ v 73
  c2800 : ¬ v 107 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359
  c2801 : ¬ v 356 ∨ v 282
  c2809 : ¬ v 356 ∨ ¬ v 271 ∨ v 1
  c2810 : ¬ v 356 ∨ ¬ v 276 ∨ v 2
  c2811 : ¬ v 356 ∨ ¬ v 277 ∨ v 5
  c2812 : ¬ v 356 ∨ ¬ v 278 ∨ v 7
  c2813 : ¬ v 356 ∨ ¬ v 279 ∨ v 9
  c2814 : ¬ v 356 ∨ ¬ v 280 ∨ v 11
  c2815 : ¬ v 356 ∨ ¬ v 281 ∨ v 13
  c2816 : ¬ v 356 ∨ ¬ v 283 ∨ v 17
  c2817 : ¬ v 357 ∨ v 73
  c2819 : ¬ v 357 ∨ ¬ v 66 ∨ v 1
  c2820 : ¬ v 357 ∨ ¬ v 67 ∨ v 2
  c2821 : ¬ v 357 ∨ ¬ v 68 ∨ v 5
  c2822 : ¬ v 357 ∨ ¬ v 69 ∨ v 7
  c2823 : ¬ v 357 ∨ ¬ v 70 ∨ v 9
  c2824 : ¬ v 357 ∨ ¬ v 71 ∨ v 11
  c2825 : ¬ v 357 ∨ ¬ v 72 ∨ v 13
  c2826 : ¬ v 357 ∨ ¬ v 74 ∨ v 17
  c2827 : ¬ v 358 ∨ v 194
  c2828 : ¬ v 358 ∨ ¬ v 145 ∨ v 1
  c2829 : ¬ v 358 ∨ ¬ v 152 ∨ v 2
  c2830 : ¬ v 358 ∨ ¬ v 159 ∨ v 5
  c2831 : ¬ v 358 ∨ ¬ v 166 ∨ v 7
  c2832 : ¬ v 358 ∨ ¬ v 173 ∨ v 9
  c2833 : ¬ v 358 ∨ ¬ v 180 ∨ v 11
  c2834 : ¬ v 358 ∨ ¬ v 187 ∨ v 13
  c2835 : ¬ v 358 ∨ ¬ v 201 ∨ v 17
  c2836 : ¬ v 359 ∨ v 257
  c2837 : ¬ v 359 ∨ ¬ v 208 ∨ v 1
  c2838 : ¬ v 359 ∨ ¬ v 215 ∨ v 2
  c2839 : ¬ v 359 ∨ ¬ v 222 ∨ v 5
  c2840 : ¬ v 359 ∨ ¬ v 229 ∨ v 7
  c2841 : ¬ v 359 ∨ ¬ v 236 ∨ v 9
  c2842 : ¬ v 359 ∨ ¬ v 243 ∨ v 11
  c2843 : ¬ v 359 ∨ ¬ v 250 ∨ v 13
  c2844 : ¬ v 359 ∨ ¬ v 264 ∨ v 17
  c2845 : ¬ v 108 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363
  c2846 : ¬ v 360 ∨ v 282

structure Input20 (v : Nat → Prop) : Prop where
  c2854 : ¬ v 360 ∨ ¬ v 271 ∨ v 3
  c2855 : ¬ v 360 ∨ ¬ v 276 ∨ v 4
  c2856 : ¬ v 360 ∨ ¬ v 277 ∨ v 6
  c2857 : ¬ v 360 ∨ ¬ v 278 ∨ v 8
  c2858 : ¬ v 360 ∨ ¬ v 279 ∨ v 10
  c2859 : ¬ v 360 ∨ ¬ v 280 ∨ v 12
  c2860 : ¬ v 360 ∨ ¬ v 281 ∨ v 14
  c2861 : ¬ v 360 ∨ ¬ v 283 ∨ v 18
  c2862 : ¬ v 361 ∨ v 73
  c2864 : ¬ v 361 ∨ ¬ v 66 ∨ v 3
  c2865 : ¬ v 361 ∨ ¬ v 67 ∨ v 4
  c2866 : ¬ v 361 ∨ ¬ v 68 ∨ v 6
  c2867 : ¬ v 361 ∨ ¬ v 69 ∨ v 8
  c2868 : ¬ v 361 ∨ ¬ v 70 ∨ v 10
  c2869 : ¬ v 361 ∨ ¬ v 71 ∨ v 12
  c2870 : ¬ v 361 ∨ ¬ v 72 ∨ v 14
  c2871 : ¬ v 361 ∨ ¬ v 74 ∨ v 18
  c2872 : ¬ v 362 ∨ v 194
  c2873 : ¬ v 362 ∨ ¬ v 145 ∨ v 3
  c2874 : ¬ v 362 ∨ ¬ v 152 ∨ v 4
  c2875 : ¬ v 362 ∨ ¬ v 159 ∨ v 6
  c2876 : ¬ v 362 ∨ ¬ v 166 ∨ v 8
  c2877 : ¬ v 362 ∨ ¬ v 173 ∨ v 10
  c2878 : ¬ v 362 ∨ ¬ v 180 ∨ v 12
  c2879 : ¬ v 362 ∨ ¬ v 187 ∨ v 14
  c2880 : ¬ v 362 ∨ ¬ v 201 ∨ v 18
  c2881 : ¬ v 363 ∨ v 257
  c2882 : ¬ v 363 ∨ ¬ v 208 ∨ v 3
  c2883 : ¬ v 363 ∨ ¬ v 215 ∨ v 4
  c2884 : ¬ v 363 ∨ ¬ v 222 ∨ v 6
  c2885 : ¬ v 363 ∨ ¬ v 229 ∨ v 8
  c2886 : ¬ v 363 ∨ ¬ v 236 ∨ v 10
  c2887 : ¬ v 363 ∨ ¬ v 243 ∨ v 12
  c2888 : ¬ v 363 ∨ ¬ v 250 ∨ v 14
  c2889 : ¬ v 363 ∨ ¬ v 264 ∨ v 18
  c2890 : ¬ v 109 ∨ v 364 ∨ v 365 ∨ v 366 ∨ v 367
  c2891 : ¬ v 364 ∨ v 282
  c2899 : ¬ v 364 ∨ ¬ v 271 ∨ v 19
  c2900 : ¬ v 364 ∨ ¬ v 276 ∨ v 20
  c2901 : ¬ v 364 ∨ ¬ v 277 ∨ v 21
  c2902 : ¬ v 364 ∨ ¬ v 278 ∨ v 22
  c2903 : ¬ v 364 ∨ ¬ v 279 ∨ v 23
  c2904 : ¬ v 364 ∨ ¬ v 280 ∨ v 24
  c2905 : ¬ v 364 ∨ ¬ v 281 ∨ v 25
  c2906 : ¬ v 364 ∨ ¬ v 283 ∨ v 27
  c2907 : ¬ v 365 ∨ v 73
  c2909 : ¬ v 365 ∨ ¬ v 66 ∨ v 19
  c2910 : ¬ v 365 ∨ ¬ v 67 ∨ v 20
  c2911 : ¬ v 365 ∨ ¬ v 68 ∨ v 21
  c2912 : ¬ v 365 ∨ ¬ v 69 ∨ v 22
  c2913 : ¬ v 365 ∨ ¬ v 70 ∨ v 23
  c2914 : ¬ v 365 ∨ ¬ v 71 ∨ v 24
  c2915 : ¬ v 365 ∨ ¬ v 72 ∨ v 25
  c2916 : ¬ v 365 ∨ ¬ v 74 ∨ v 27
  c2917 : ¬ v 366 ∨ v 194
  c2918 : ¬ v 366 ∨ ¬ v 145 ∨ v 19
  c2919 : ¬ v 366 ∨ ¬ v 152 ∨ v 20
  c2920 : ¬ v 366 ∨ ¬ v 159 ∨ v 21
  c2921 : ¬ v 366 ∨ ¬ v 166 ∨ v 22
  c2922 : ¬ v 366 ∨ ¬ v 173 ∨ v 23
  c2923 : ¬ v 366 ∨ ¬ v 180 ∨ v 24
  c2924 : ¬ v 366 ∨ ¬ v 187 ∨ v 25
  c2925 : ¬ v 366 ∨ ¬ v 201 ∨ v 27
  c2926 : ¬ v 367 ∨ v 257
  c2927 : ¬ v 367 ∨ ¬ v 208 ∨ v 19
  c2928 : ¬ v 367 ∨ ¬ v 215 ∨ v 20
  c2929 : ¬ v 367 ∨ ¬ v 222 ∨ v 21
  c2930 : ¬ v 367 ∨ ¬ v 229 ∨ v 22
  c2931 : ¬ v 367 ∨ ¬ v 236 ∨ v 23
  c2932 : ¬ v 367 ∨ ¬ v 243 ∨ v 24
  c2933 : ¬ v 367 ∨ ¬ v 250 ∨ v 25
  c2934 : ¬ v 367 ∨ ¬ v 264 ∨ v 27
  c2935 : ¬ v 110 ∨ v 368 ∨ v 369 ∨ v 370 ∨ v 371
  c2936 : ¬ v 368 ∨ v 282
  c2944 : ¬ v 368 ∨ ¬ v 271 ∨ v 28
  c2945 : ¬ v 368 ∨ ¬ v 276 ∨ v 29
  c2946 : ¬ v 368 ∨ ¬ v 277 ∨ v 30
  c2947 : ¬ v 368 ∨ ¬ v 278 ∨ v 31
  c2948 : ¬ v 368 ∨ ¬ v 279 ∨ v 32
  c2949 : ¬ v 368 ∨ ¬ v 280 ∨ v 33

structure Input21 (v : Nat → Prop) : Prop where
  c2950 : ¬ v 368 ∨ ¬ v 281 ∨ v 34
  c2951 : ¬ v 368 ∨ ¬ v 283 ∨ v 36
  c2952 : ¬ v 369 ∨ v 73
  c2954 : ¬ v 369 ∨ ¬ v 66 ∨ v 28
  c2955 : ¬ v 369 ∨ ¬ v 67 ∨ v 29
  c2956 : ¬ v 369 ∨ ¬ v 68 ∨ v 30
  c2957 : ¬ v 369 ∨ ¬ v 69 ∨ v 31
  c2958 : ¬ v 369 ∨ ¬ v 70 ∨ v 32
  c2959 : ¬ v 369 ∨ ¬ v 71 ∨ v 33
  c2960 : ¬ v 369 ∨ ¬ v 72 ∨ v 34
  c2961 : ¬ v 369 ∨ ¬ v 74 ∨ v 36
  c2962 : ¬ v 370 ∨ v 194
  c2963 : ¬ v 370 ∨ ¬ v 145 ∨ v 28
  c2964 : ¬ v 370 ∨ ¬ v 152 ∨ v 29
  c2965 : ¬ v 370 ∨ ¬ v 159 ∨ v 30
  c2966 : ¬ v 370 ∨ ¬ v 166 ∨ v 31
  c2967 : ¬ v 370 ∨ ¬ v 173 ∨ v 32
  c2968 : ¬ v 370 ∨ ¬ v 180 ∨ v 33
  c2969 : ¬ v 370 ∨ ¬ v 187 ∨ v 34
  c2970 : ¬ v 370 ∨ ¬ v 201 ∨ v 36
  c2971 : ¬ v 371 ∨ v 257
  c2972 : ¬ v 371 ∨ ¬ v 208 ∨ v 28
  c2973 : ¬ v 371 ∨ ¬ v 215 ∨ v 29
  c2974 : ¬ v 371 ∨ ¬ v 222 ∨ v 30
  c2975 : ¬ v 371 ∨ ¬ v 229 ∨ v 31
  c2976 : ¬ v 371 ∨ ¬ v 236 ∨ v 32
  c2977 : ¬ v 371 ∨ ¬ v 243 ∨ v 33
  c2978 : ¬ v 371 ∨ ¬ v 250 ∨ v 34
  c2979 : ¬ v 371 ∨ ¬ v 264 ∨ v 36
  c2980 : ¬ v 111 ∨ v 372 ∨ v 373 ∨ v 374 ∨ v 375
  c2981 : ¬ v 372 ∨ v 282
  c2989 : ¬ v 372 ∨ ¬ v 271 ∨ v 37
  c2990 : ¬ v 372 ∨ ¬ v 276 ∨ v 38
  c2991 : ¬ v 372 ∨ ¬ v 277 ∨ v 39
  c2992 : ¬ v 372 ∨ ¬ v 278 ∨ v 40
  c2993 : ¬ v 372 ∨ ¬ v 279 ∨ v 41
  c2994 : ¬ v 372 ∨ ¬ v 280 ∨ v 42
  c2995 : ¬ v 372 ∨ ¬ v 281 ∨ v 43
  c2996 : ¬ v 372 ∨ ¬ v 283 ∨ v 45
  c2997 : ¬ v 373 ∨ v 73
  c2999 : ¬ v 373 ∨ ¬ v 66 ∨ v 37
  c3000 : ¬ v 373 ∨ ¬ v 67 ∨ v 38
  c3001 : ¬ v 373 ∨ ¬ v 68 ∨ v 39
  c3002 : ¬ v 373 ∨ ¬ v 69 ∨ v 40
  c3003 : ¬ v 373 ∨ ¬ v 70 ∨ v 41
  c3004 : ¬ v 373 ∨ ¬ v 71 ∨ v 42
  c3005 : ¬ v 373 ∨ ¬ v 72 ∨ v 43
  c3006 : ¬ v 373 ∨ ¬ v 74 ∨ v 45
  c3007 : ¬ v 374 ∨ v 194
  c3008 : ¬ v 374 ∨ ¬ v 145 ∨ v 37
  c3009 : ¬ v 374 ∨ ¬ v 152 ∨ v 38
  c3010 : ¬ v 374 ∨ ¬ v 159 ∨ v 39
  c3011 : ¬ v 374 ∨ ¬ v 166 ∨ v 40
  c3012 : ¬ v 374 ∨ ¬ v 173 ∨ v 41
  c3013 : ¬ v 374 ∨ ¬ v 180 ∨ v 42
  c3014 : ¬ v 374 ∨ ¬ v 187 ∨ v 43
  c3015 : ¬ v 374 ∨ ¬ v 201 ∨ v 45
  c3016 : ¬ v 375 ∨ v 257
  c3017 : ¬ v 375 ∨ ¬ v 208 ∨ v 37
  c3018 : ¬ v 375 ∨ ¬ v 215 ∨ v 38
  c3019 : ¬ v 375 ∨ ¬ v 222 ∨ v 39
  c3020 : ¬ v 375 ∨ ¬ v 229 ∨ v 40
  c3021 : ¬ v 375 ∨ ¬ v 236 ∨ v 41
  c3022 : ¬ v 375 ∨ ¬ v 243 ∨ v 42
  c3023 : ¬ v 375 ∨ ¬ v 250 ∨ v 43
  c3024 : ¬ v 375 ∨ ¬ v 264 ∨ v 45
  c3025 : ¬ v 112 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379
  c3026 : ¬ v 376 ∨ v 282
  c3034 : ¬ v 376 ∨ ¬ v 271 ∨ v 46
  c3035 : ¬ v 376 ∨ ¬ v 276 ∨ v 47
  c3037 : ¬ v 376 ∨ ¬ v 278 ∨ v 49
  c3038 : ¬ v 376 ∨ ¬ v 279 ∨ v 50
  c3039 : ¬ v 376 ∨ ¬ v 280 ∨ v 51
  c3040 : ¬ v 376 ∨ ¬ v 281 ∨ v 52
  c3041 : ¬ v 376 ∨ ¬ v 283 ∨ v 54
  c3042 : ¬ v 377 ∨ v 73
  c3044 : ¬ v 377 ∨ ¬ v 66 ∨ v 46
  c3045 : ¬ v 377 ∨ ¬ v 67 ∨ v 47
  c3048 : ¬ v 377 ∨ ¬ v 70 ∨ v 50
  c3049 : ¬ v 377 ∨ ¬ v 71 ∨ v 51

structure Input22 (v : Nat → Prop) : Prop where
  c3050 : ¬ v 377 ∨ ¬ v 72 ∨ v 52
  c3051 : ¬ v 377 ∨ ¬ v 74 ∨ v 54
  c3053 : ¬ v 378
  c3062 : ¬ v 379 ∨ v 257
  c3063 : ¬ v 379 ∨ ¬ v 208 ∨ v 46
  c3064 : ¬ v 379 ∨ ¬ v 215 ∨ v 47
  c3067 : ¬ v 379 ∨ ¬ v 236 ∨ v 50
  c3068 : ¬ v 379 ∨ ¬ v 243 ∨ v 51
  c3070 : ¬ v 379 ∨ ¬ v 264 ∨ v 54
  c3071 : ¬ v 113 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383
  c3072 : ¬ v 380 ∨ v 282
  c3080 : ¬ v 380 ∨ ¬ v 271 ∨ v 55
  c3081 : ¬ v 380 ∨ ¬ v 276 ∨ v 56
  c3082 : ¬ v 380 ∨ ¬ v 277 ∨ v 57
  c3083 : ¬ v 380 ∨ ¬ v 278 ∨ v 58
  c3084 : ¬ v 380 ∨ ¬ v 279 ∨ v 59
  c3085 : ¬ v 380 ∨ ¬ v 280 ∨ v 60
  c3086 : ¬ v 380 ∨ ¬ v 281 ∨ v 61
  c3087 : ¬ v 380 ∨ ¬ v 283 ∨ v 63
  c3088 : ¬ v 381 ∨ v 73
  c3090 : ¬ v 381 ∨ ¬ v 66 ∨ v 55
  c3091 : ¬ v 381 ∨ ¬ v 67 ∨ v 56
  c3092 : ¬ v 381 ∨ ¬ v 68 ∨ v 57
  c3093 : ¬ v 381 ∨ ¬ v 69 ∨ v 58
  c3094 : ¬ v 381 ∨ ¬ v 70 ∨ v 59
  c3095 : ¬ v 381 ∨ ¬ v 71 ∨ v 60
  c3096 : ¬ v 381 ∨ ¬ v 72 ∨ v 61
  c3097 : ¬ v 381 ∨ ¬ v 74 ∨ v 63
  c3098 : ¬ v 382 ∨ v 194
  c3099 : ¬ v 382 ∨ ¬ v 145 ∨ v 55
  c3100 : ¬ v 382 ∨ ¬ v 152 ∨ v 56
  c3103 : ¬ v 382 ∨ ¬ v 173 ∨ v 59
  c3104 : ¬ v 382 ∨ ¬ v 180 ∨ v 60
  c3105 : ¬ v 382 ∨ ¬ v 187 ∨ v 61
  c3106 : ¬ v 382 ∨ ¬ v 201 ∨ v 63
  c3108 : ¬ v 383
  c3117 : v 283 ∨ v 74
  c3125 : ¬ v 114 ∨ v 384 ∨ v 385 ∨ v 386 ∨ v 387
  c3126 : ¬ v 384 ∨ v 283
  c3144 : ¬ v 385 ∨ ¬ v 66 ∨ v 1
  c3153 : ¬ v 386 ∨ ¬ v 145 ∨ v 1
  c3161 : ¬ v 387 ∨ v 264
  c3170 : ¬ v 115 ∨ v 388 ∨ v 389 ∨ v 390 ∨ v 391
  c3171 : ¬ v 388 ∨ v 283
  c3180 : ¬ v 388 ∨ ¬ v 276 ∨ v 4
  c3181 : ¬ v 388 ∨ ¬ v 277 ∨ v 6
  c3182 : ¬ v 388 ∨ ¬ v 278 ∨ v 8
  c3183 : ¬ v 388 ∨ ¬ v 279 ∨ v 10
  c3187 : ¬ v 389 ∨ v 74
  c3191 : ¬ v 389 ∨ ¬ v 68 ∨ v 6
  c3192 : ¬ v 389 ∨ ¬ v 69 ∨ v 8
  c3193 : ¬ v 389 ∨ ¬ v 70 ∨ v 10
  c3197 : ¬ v 390 ∨ v 201
  c3199 : ¬ v 390 ∨ ¬ v 152 ∨ v 4
  c3207 : ¬ v 391 ∨ ¬ v 208 ∨ v 3
  c3209 : ¬ v 391 ∨ ¬ v 222 ∨ v 6
  c3210 : ¬ v 391 ∨ ¬ v 229 ∨ v 8
  c3211 : ¬ v 391 ∨ ¬ v 236 ∨ v 10
  c3215 : ¬ v 116 ∨ v 392 ∨ v 393 ∨ v 394 ∨ v 395
  c3216 : ¬ v 392 ∨ v 283
  c3224 : ¬ v 392 ∨ ¬ v 271 ∨ v 19
  c3225 : ¬ v 392 ∨ ¬ v 276 ∨ v 20
  c3226 : ¬ v 392 ∨ ¬ v 277 ∨ v 21
  c3228 : ¬ v 392 ∨ ¬ v 279 ∨ v 23
  c3229 : ¬ v 392 ∨ ¬ v 280 ∨ v 24
  c3230 : ¬ v 392 ∨ ¬ v 281 ∨ v 25
  c3231 : ¬ v 392 ∨ ¬ v 282 ∨ v 26
  c3232 : ¬ v 393 ∨ v 74
  c3234 : ¬ v 393 ∨ ¬ v 66 ∨ v 19
  c3235 : ¬ v 393 ∨ ¬ v 67 ∨ v 20
  c3236 : ¬ v 393 ∨ ¬ v 68 ∨ v 21
  c3237 : ¬ v 393 ∨ ¬ v 69 ∨ v 22
  c3239 : ¬ v 393 ∨ ¬ v 71 ∨ v 24
  c3240 : ¬ v 393 ∨ ¬ v 72 ∨ v 25
  c3241 : ¬ v 393 ∨ ¬ v 73 ∨ v 26
  c3242 : ¬ v 394 ∨ v 201
  c3243 : ¬ v 394 ∨ ¬ v 145 ∨ v 19
  c3244 : ¬ v 394 ∨ ¬ v 152 ∨ v 20
  c3245 : ¬ v 394 ∨ ¬ v 159 ∨ v 21
  c3247 : ¬ v 394 ∨ ¬ v 173 ∨ v 23

structure Input23 (v : Nat → Prop) : Prop where
  c3248 : ¬ v 394 ∨ ¬ v 180 ∨ v 24
  c3249 : ¬ v 394 ∨ ¬ v 187 ∨ v 25
  c3250 : ¬ v 394 ∨ ¬ v 194 ∨ v 26
  c3251 : ¬ v 395 ∨ v 264
  c3252 : ¬ v 395 ∨ ¬ v 208 ∨ v 19
  c3253 : ¬ v 395 ∨ ¬ v 215 ∨ v 20
  c3254 : ¬ v 395 ∨ ¬ v 222 ∨ v 21
  c3255 : ¬ v 395 ∨ ¬ v 229 ∨ v 22
  c3256 : ¬ v 395 ∨ ¬ v 236 ∨ v 23
  c3257 : ¬ v 395 ∨ ¬ v 243 ∨ v 24
  c3258 : ¬ v 395 ∨ ¬ v 250 ∨ v 25
  c3259 : ¬ v 395 ∨ ¬ v 257 ∨ v 26
  c3260 : ¬ v 117 ∨ v 396 ∨ v 397 ∨ v 398 ∨ v 399
  c3261 : ¬ v 396 ∨ v 283
  c3269 : ¬ v 396 ∨ ¬ v 271 ∨ v 28
  c3270 : ¬ v 396 ∨ ¬ v 276 ∨ v 29
  c3271 : ¬ v 396 ∨ ¬ v 277 ∨ v 30
  c3272 : ¬ v 396 ∨ ¬ v 278 ∨ v 31
  c3273 : ¬ v 396 ∨ ¬ v 279 ∨ v 32
  c3274 : ¬ v 396 ∨ ¬ v 280 ∨ v 33
  c3275 : ¬ v 396 ∨ ¬ v 281 ∨ v 34
  c3276 : ¬ v 396 ∨ ¬ v 282 ∨ v 35
  c3277 : ¬ v 397 ∨ v 74
  c3279 : ¬ v 397 ∨ ¬ v 66 ∨ v 28
  c3280 : ¬ v 397 ∨ ¬ v 67 ∨ v 29
  c3281 : ¬ v 397 ∨ ¬ v 68 ∨ v 30
  c3282 : ¬ v 397 ∨ ¬ v 69 ∨ v 31
  c3283 : ¬ v 397 ∨ ¬ v 70 ∨ v 32
  c3284 : ¬ v 397 ∨ ¬ v 71 ∨ v 33
  c3285 : ¬ v 397 ∨ ¬ v 72 ∨ v 34
  c3286 : ¬ v 397 ∨ ¬ v 73 ∨ v 35
  c3287 : ¬ v 398 ∨ v 201
  c3288 : ¬ v 398 ∨ ¬ v 145 ∨ v 28
  c3289 : ¬ v 398 ∨ ¬ v 152 ∨ v 29
  c3290 : ¬ v 398 ∨ ¬ v 159 ∨ v 30
  c3291 : ¬ v 398 ∨ ¬ v 166 ∨ v 31
  c3292 : ¬ v 398 ∨ ¬ v 173 ∨ v 32
  c3293 : ¬ v 398 ∨ ¬ v 180 ∨ v 33
  c3294 : ¬ v 398 ∨ ¬ v 187 ∨ v 34
  c3295 : ¬ v 398 ∨ ¬ v 194 ∨ v 35
  c3296 : ¬ v 399 ∨ v 264
  c3297 : ¬ v 399 ∨ ¬ v 208 ∨ v 28
  c3298 : ¬ v 399 ∨ ¬ v 215 ∨ v 29
  c3299 : ¬ v 399 ∨ ¬ v 222 ∨ v 30
  c3300 : ¬ v 399 ∨ ¬ v 229 ∨ v 31
  c3301 : ¬ v 399 ∨ ¬ v 236 ∨ v 32
  c3302 : ¬ v 399 ∨ ¬ v 243 ∨ v 33
  c3303 : ¬ v 399 ∨ ¬ v 250 ∨ v 34
  c3304 : ¬ v 399 ∨ ¬ v 257 ∨ v 35
  c3305 : ¬ v 118 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403
  c3306 : ¬ v 400 ∨ v 283
  c3314 : ¬ v 400 ∨ ¬ v 271 ∨ v 37
  c3315 : ¬ v 400 ∨ ¬ v 276 ∨ v 38
  c3316 : ¬ v 400 ∨ ¬ v 277 ∨ v 39
  c3317 : ¬ v 400 ∨ ¬ v 278 ∨ v 40
  c3318 : ¬ v 400 ∨ ¬ v 279 ∨ v 41
  c3319 : ¬ v 400 ∨ ¬ v 280 ∨ v 42
  c3320 : ¬ v 400 ∨ ¬ v 281 ∨ v 43
  c3321 : ¬ v 400 ∨ ¬ v 282 ∨ v 44
  c3322 : ¬ v 401 ∨ v 74
  c3324 : ¬ v 401 ∨ ¬ v 66 ∨ v 37
  c3325 : ¬ v 401 ∨ ¬ v 67 ∨ v 38
  c3326 : ¬ v 401 ∨ ¬ v 68 ∨ v 39
  c3327 : ¬ v 401 ∨ ¬ v 69 ∨ v 40
  c3328 : ¬ v 401 ∨ ¬ v 70 ∨ v 41
  c3329 : ¬ v 401 ∨ ¬ v 71 ∨ v 42
  c3330 : ¬ v 401 ∨ ¬ v 72 ∨ v 43
  c3331 : ¬ v 401 ∨ ¬ v 73 ∨ v 44
  c3332 : ¬ v 402 ∨ v 201
  c3333 : ¬ v 402 ∨ ¬ v 145 ∨ v 37
  c3334 : ¬ v 402 ∨ ¬ v 152 ∨ v 38
  c3335 : ¬ v 402 ∨ ¬ v 159 ∨ v 39
  c3336 : ¬ v 402 ∨ ¬ v 166 ∨ v 40
  c3337 : ¬ v 402 ∨ ¬ v 173 ∨ v 41
  c3338 : ¬ v 402 ∨ ¬ v 180 ∨ v 42
  c3339 : ¬ v 402 ∨ ¬ v 187 ∨ v 43
  c3340 : ¬ v 402 ∨ ¬ v 194 ∨ v 44
  c3341 : ¬ v 403 ∨ v 264
  c3342 : ¬ v 403 ∨ ¬ v 208 ∨ v 37
  c3343 : ¬ v 403 ∨ ¬ v 215 ∨ v 38

structure Input24 (v : Nat → Prop) : Prop where
  c3344 : ¬ v 403 ∨ ¬ v 222 ∨ v 39
  c3345 : ¬ v 403 ∨ ¬ v 229 ∨ v 40
  c3346 : ¬ v 403 ∨ ¬ v 236 ∨ v 41
  c3347 : ¬ v 403 ∨ ¬ v 243 ∨ v 42
  c3348 : ¬ v 403 ∨ ¬ v 250 ∨ v 43
  c3349 : ¬ v 403 ∨ ¬ v 257 ∨ v 44
  c3350 : ¬ v 119 ∨ v 404 ∨ v 405 ∨ v 406 ∨ v 407
  c3351 : ¬ v 404 ∨ v 283
  c3359 : ¬ v 404 ∨ ¬ v 271 ∨ v 46
  c3360 : ¬ v 404 ∨ ¬ v 276 ∨ v 47
  c3361 : ¬ v 404 ∨ ¬ v 277 ∨ v 48
  c3362 : ¬ v 404 ∨ ¬ v 278 ∨ v 49
  c3364 : ¬ v 404 ∨ ¬ v 280 ∨ v 51
  c3365 : ¬ v 404 ∨ ¬ v 281 ∨ v 52
  c3366 : ¬ v 404 ∨ ¬ v 282 ∨ v 53
  c3367 : ¬ v 405 ∨ v 74
  c3369 : ¬ v 405 ∨ ¬ v 66 ∨ v 46
  c3370 : ¬ v 405 ∨ ¬ v 67 ∨ v 47
  c3371 : ¬ v 405 ∨ ¬ v 68 ∨ v 48
  c3372 : ¬ v 405 ∨ ¬ v 69 ∨ v 49
  c3373 : ¬ v 405 ∨ ¬ v 70 ∨ v 50
  c3374 : ¬ v 405 ∨ ¬ v 71 ∨ v 51
  c3375 : ¬ v 405 ∨ ¬ v 72 ∨ v 52
  c3378 : ¬ v 406
  c3387 : ¬ v 407 ∨ v 264
  c3389 : ¬ v 407 ∨ ¬ v 215 ∨ v 47
  c3391 : ¬ v 407 ∨ ¬ v 229 ∨ v 49
  c3393 : ¬ v 407 ∨ ¬ v 243 ∨ v 51
  c3395 : ¬ v 407 ∨ ¬ v 257 ∨ v 53
  c3396 : ¬ v 120 ∨ v 408 ∨ v 409 ∨ v 410 ∨ v 411
  c3397 : ¬ v 408 ∨ v 283
  c3405 : ¬ v 408 ∨ ¬ v 271 ∨ v 55
  c3406 : ¬ v 408 ∨ ¬ v 276 ∨ v 56
  c3407 : ¬ v 408 ∨ ¬ v 277 ∨ v 57
  c3408 : ¬ v 408 ∨ ¬ v 278 ∨ v 58
  c3409 : ¬ v 408 ∨ ¬ v 279 ∨ v 59
  c3410 : ¬ v 408 ∨ ¬ v 280 ∨ v 60
  c3411 : ¬ v 408 ∨ ¬ v 281 ∨ v 61
  c3412 : ¬ v 408 ∨ ¬ v 282 ∨ v 62
  c3413 : ¬ v 409 ∨ v 74
  c3415 : ¬ v 409 ∨ ¬ v 66 ∨ v 55
  c3416 : ¬ v 409 ∨ ¬ v 67 ∨ v 56
  c3417 : ¬ v 409 ∨ ¬ v 68 ∨ v 57
  c3418 : ¬ v 409 ∨ ¬ v 69 ∨ v 58
  c3419 : ¬ v 409 ∨ ¬ v 70 ∨ v 59
  c3421 : ¬ v 409 ∨ ¬ v 72 ∨ v 61
  c3422 : ¬ v 409 ∨ ¬ v 73 ∨ v 62
  c3423 : ¬ v 410 ∨ v 201
  c3425 : ¬ v 410 ∨ ¬ v 152 ∨ v 56
  c3427 : ¬ v 410 ∨ ¬ v 166 ∨ v 58
  c3430 : ¬ v 410 ∨ ¬ v 187 ∨ v 61
  c3433 : ¬ v 411
  c3457 : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 273 ∨ ¬ v 284
  c3458 : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 274 ∨ ¬ v 284
  c3459 : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 275 ∨ ¬ v 284
  c3460 : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 274 ∨ ¬ v 285
  c3461 : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 275 ∨ ¬ v 285
  c3462 : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 275 ∨ ¬ v 286
  c3465 : ¬ v 78 ∨ ¬ v 123
  c3466 : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 273 ∨ ¬ v 284
  c3467 : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 274 ∨ ¬ v 284
  c3468 : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 275 ∨ ¬ v 284
  c3469 : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 274 ∨ ¬ v 285
  c3470 : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 275 ∨ ¬ v 285
  c3471 : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 275 ∨ ¬ v 286
  c3474 : ¬ v 79 ∨ ¬ v 123
  c3475 : ¬ v 79 ∨ ¬ v 124
  c3476 : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 273 ∨ ¬ v 284
  c3477 : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 274 ∨ ¬ v 284
  c3478 : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 275 ∨ ¬ v 284
  c3479 : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 274 ∨ ¬ v 285
  c3480 : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 275 ∨ ¬ v 285
  c3481 : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 275 ∨ ¬ v 286
  c3484 : ¬ v 80 ∨ ¬ v 123
  c3485 : ¬ v 80 ∨ ¬ v 124
  c3486 : ¬ v 80 ∨ ¬ v 125
  c3508 : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 273 ∨ ¬ v 288
  c3509 : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 274 ∨ ¬ v 288
  c3510 : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 275 ∨ ¬ v 288
  c3511 : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 274 ∨ ¬ v 289

structure Input25 (v : Nat → Prop) : Prop where
  c3516 : ¬ v 78 ∨ ¬ v 129
  c3517 : ¬ v 78 ∨ ¬ v 130 ∨ ¬ v 273 ∨ ¬ v 288
  c3520 : ¬ v 78 ∨ ¬ v 130 ∨ ¬ v 274 ∨ ¬ v 289
  c3525 : ¬ v 79 ∨ ¬ v 129
  c3526 : ¬ v 79 ∨ ¬ v 130
  c3528 : ¬ v 79 ∨ ¬ v 131 ∨ ¬ v 274 ∨ ¬ v 288
  c3529 : ¬ v 79 ∨ ¬ v 131 ∨ ¬ v 275 ∨ ¬ v 288
  c3530 : ¬ v 79 ∨ ¬ v 131 ∨ ¬ v 274 ∨ ¬ v 289
  c3535 : ¬ v 80 ∨ ¬ v 129
  c3536 : ¬ v 80 ∨ ¬ v 130
  c3537 : ¬ v 80 ∨ ¬ v 131
  c3567 : ¬ v 78 ∨ ¬ v 135
  c3573 : ¬ v 78 ∨ ¬ v 136 ∨ ¬ v 275 ∨ ¬ v 294
  c3576 : ¬ v 79 ∨ ¬ v 135
  c3577 : ¬ v 79 ∨ ¬ v 136
  c3579 : ¬ v 79 ∨ ¬ v 137 ∨ ¬ v 274 ∨ ¬ v 292
  c3580 : ¬ v 79 ∨ ¬ v 137 ∨ ¬ v 275 ∨ ¬ v 292
  c3583 : ¬ v 79 ∨ ¬ v 137 ∨ ¬ v 275 ∨ ¬ v 294
  c3586 : ¬ v 80 ∨ ¬ v 135
  c3588 : ¬ v 80 ∨ ¬ v 137
  c3592 : ¬ v 80 ∨ ¬ v 138 ∨ ¬ v 274 ∨ ¬ v 293
  c3618 : ¬ v 78 ∨ ¬ v 141
  c3627 : ¬ v 79 ∨ ¬ v 141
  c3628 : ¬ v 79 ∨ ¬ v 142
  c3637 : ¬ v 80 ∨ ¬ v 141
  c3661 : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 285 ∨ ¬ v 288
  c3662 : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 286 ∨ ¬ v 288
  c3663 : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 287 ∨ ¬ v 288
  c3664 : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 286 ∨ ¬ v 289
  c3665 : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 287 ∨ ¬ v 289
  c3666 : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 287 ∨ ¬ v 290
  c3669 : ¬ v 124 ∨ ¬ v 129
  c3670 : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 285 ∨ ¬ v 288
  c3671 : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 286 ∨ ¬ v 288
  c3672 : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 287 ∨ ¬ v 288
  c3673 : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 286 ∨ ¬ v 289
  c3674 : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 287 ∨ ¬ v 289
  c3675 : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 287 ∨ ¬ v 290
  c3678 : ¬ v 125 ∨ ¬ v 129
  c3679 : ¬ v 125 ∨ ¬ v 130
  c3680 : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 285 ∨ ¬ v 288
  c3681 : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 286 ∨ ¬ v 288
  c3682 : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 287 ∨ ¬ v 288
  c3683 : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 286 ∨ ¬ v 289
  c3684 : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 287 ∨ ¬ v 289
  c3685 : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 287 ∨ ¬ v 290
  c3688 : ¬ v 126 ∨ ¬ v 129
  c3689 : ¬ v 126 ∨ ¬ v 130
  c3690 : ¬ v 126 ∨ ¬ v 131
  c3691 : ¬ v 126 ∨ ¬ v 132 ∨ ¬ v 285 ∨ ¬ v 288
  c3720 : ¬ v 124 ∨ ¬ v 135
  c3721 : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 285 ∨ ¬ v 292
  c3722 : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 286 ∨ ¬ v 292
  c3723 : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 287 ∨ ¬ v 292
  c3724 : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 286 ∨ ¬ v 293
  c3725 : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 287 ∨ ¬ v 293
  c3726 : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 287 ∨ ¬ v 294
  c3729 : ¬ v 125 ∨ ¬ v 135
  c3730 : ¬ v 125 ∨ ¬ v 136
  c3731 : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 285 ∨ ¬ v 292
  c3732 : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 286 ∨ ¬ v 292
  c3734 : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 286 ∨ ¬ v 293
  c3735 : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 287 ∨ ¬ v 293
  c3739 : ¬ v 126 ∨ ¬ v 135
  c3740 : ¬ v 126 ∨ ¬ v 136
  c3741 : ¬ v 126 ∨ ¬ v 137
  c3743 : ¬ v 126 ∨ ¬ v 138 ∨ ¬ v 286 ∨ ¬ v 292
  c3745 : ¬ v 126 ∨ ¬ v 138 ∨ ¬ v 286 ∨ ¬ v 293
  c3771 : ¬ v 124 ∨ ¬ v 141
  c3772 : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 285 ∨ ¬ v 296
  c3773 : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 286 ∨ ¬ v 296
  c3775 : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 286 ∨ ¬ v 297
  c3777 : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 287 ∨ ¬ v 298
  c3780 : ¬ v 125 ∨ ¬ v 141
  c3781 : ¬ v 125 ∨ ¬ v 142
  c3782 : ¬ v 125 ∨ ¬ v 143 ∨ ¬ v 285 ∨ ¬ v 296
  c3790 : ¬ v 126 ∨ ¬ v 141
  c3791 : ¬ v 126 ∨ ¬ v 142
  c3794 : ¬ v 126 ∨ ¬ v 144 ∨ ¬ v 286 ∨ ¬ v 296
  c3796 : ¬ v 126 ∨ ¬ v 144 ∨ ¬ v 286 ∨ ¬ v 297

structure Input26 (v : Nat → Prop) : Prop where
  c3798 : ¬ v 126 ∨ ¬ v 144 ∨ ¬ v 287 ∨ ¬ v 298
  c3822 : ¬ v 130 ∨ ¬ v 135
  c3823 : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 289 ∨ ¬ v 292
  c3824 : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 290 ∨ ¬ v 292
  c3825 : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 291 ∨ ¬ v 292
  c3826 : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 290 ∨ ¬ v 293
  c3827 : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 291 ∨ ¬ v 293
  c3828 : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 291 ∨ ¬ v 294
  c3831 : ¬ v 131 ∨ ¬ v 135
  c3832 : ¬ v 131 ∨ ¬ v 136
  c3833 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 289 ∨ ¬ v 292
  c3834 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 290 ∨ ¬ v 292
  c3835 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 291 ∨ ¬ v 292
  c3836 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 290 ∨ ¬ v 293
  c3837 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 291 ∨ ¬ v 293
  c3838 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 291 ∨ ¬ v 294
  c3841 : ¬ v 132 ∨ ¬ v 135
  c3842 : ¬ v 132 ∨ ¬ v 136
  c3843 : ¬ v 132 ∨ ¬ v 137
  c3844 : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 289 ∨ ¬ v 292
  c3845 : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 290 ∨ ¬ v 292
  c3846 : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 291 ∨ ¬ v 292
  c3847 : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 290 ∨ ¬ v 293
  c3848 : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 291 ∨ ¬ v 293
  c3849 : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 291 ∨ ¬ v 294
  c3873 : ¬ v 130 ∨ ¬ v 141
  c3878 : ¬ v 130 ∨ ¬ v 142 ∨ ¬ v 291 ∨ ¬ v 297
  c3879 : ¬ v 130 ∨ ¬ v 142 ∨ ¬ v 291 ∨ ¬ v 298
  c3882 : ¬ v 131 ∨ ¬ v 141
  c3883 : ¬ v 131 ∨ ¬ v 142
  c3884 : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 289 ∨ ¬ v 296
  c3885 : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 290 ∨ ¬ v 296
  c3887 : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 290 ∨ ¬ v 297
  c3888 : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 291 ∨ ¬ v 297
  c3889 : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 291 ∨ ¬ v 298
  c3892 : ¬ v 132 ∨ ¬ v 141
  c3893 : ¬ v 132 ∨ ¬ v 142
  c3894 : ¬ v 132 ∨ ¬ v 143
  c3896 : ¬ v 132 ∨ ¬ v 144 ∨ ¬ v 290 ∨ ¬ v 296
  c3899 : ¬ v 132 ∨ ¬ v 144 ∨ ¬ v 291 ∨ ¬ v 297
  c3925 : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 293 ∨ ¬ v 296
  c3926 : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 294 ∨ ¬ v 296
  c3927 : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 295 ∨ ¬ v 296
  c3928 : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 294 ∨ ¬ v 297
  c3929 : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 295 ∨ ¬ v 297
  c3930 : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 295 ∨ ¬ v 298
  c3933 : ¬ v 137 ∨ ¬ v 141
  c3934 : ¬ v 137 ∨ ¬ v 142
  c3935 : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 293 ∨ ¬ v 296
  c3936 : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 294 ∨ ¬ v 296
  c3937 : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 295 ∨ ¬ v 296
  c3938 : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 294 ∨ ¬ v 297
  c3939 : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 295 ∨ ¬ v 297
  c3940 : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 295 ∨ ¬ v 298
  c3944 : ¬ v 138 ∨ ¬ v 142
  c3945 : ¬ v 138 ∨ ¬ v 143
  c3946 : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 293 ∨ ¬ v 296
  c3947 : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 294 ∨ ¬ v 296
  c3948 : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 295 ∨ ¬ v 296
  c3949 : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 294 ∨ ¬ v 297
  c3950 : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 295 ∨ ¬ v 297
  c3951 : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 295 ∨ ¬ v 298
  c3952 : ¬ v 65
  c3953 : ¬ v 87
  c3954 : ¬ v 88
  c3955 : ¬ v 89
  c3956 : ¬ v 90
  c3957 : ¬ v 91
  c3958 : ¬ v 92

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
theorem i1 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4 := h.g0.c1
theorem i2 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 := h.g0.c2
theorem i3 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8 := h.g0.c3
theorem i4 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 3 ∨ ¬ v 10 := h.g0.c4
theorem i5 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12 := h.g0.c5
theorem i6 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 3 ∨ ¬ v 14 := h.g0.c6
theorem i7 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 3 ∨ ¬ v 16 := h.g0.c7
theorem i8 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 3 ∨ ¬ v 18 := h.g0.c8
theorem i9 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 4 ∨ ¬ v 6 := h.g0.c9
theorem i10 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 4 ∨ ¬ v 8 := h.g0.c10
theorem i11 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 4 ∨ ¬ v 10 := h.g0.c11
theorem i12 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12 := h.g0.c12
theorem i13 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 14 := h.g0.c13
theorem i14 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 4 ∨ ¬ v 16 := h.g0.c14
theorem i15 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 4 ∨ ¬ v 18 := h.g0.c15
theorem i16 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8 := h.g0.c16
theorem i17 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10 := h.g0.c17
theorem i18 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12 := h.g0.c18
theorem i19 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14 := h.g0.c19
theorem i20 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 6 ∨ ¬ v 16 := h.g0.c20
theorem i21 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 6 ∨ ¬ v 18 := h.g0.c21
theorem i22 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10 := h.g0.c22
theorem i23 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12 := h.g0.c23
theorem i24 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 14 := h.g0.c24
theorem i25 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 8 ∨ ¬ v 16 := h.g0.c25
theorem i26 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 8 ∨ ¬ v 18 := h.g0.c26
theorem i27 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12 := h.g0.c27
theorem i28 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 14 := h.g0.c28
theorem i29 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 10 ∨ ¬ v 16 := h.g0.c29
theorem i30 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 10 ∨ ¬ v 18 := h.g0.c30
theorem i31 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c31
theorem i32 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 12 ∨ ¬ v 16 := h.g0.c32
theorem i33 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 12 ∨ ¬ v 18 := h.g0.c33
theorem i34 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c34
theorem i35 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 14 ∨ ¬ v 18 := h.g0.c35
theorem i36 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 16 ∨ ¬ v 18 := h.g0.c36
theorem i37 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 19 ∨ ¬ v 20 := h.g0.c37
theorem i38 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 19 ∨ ¬ v 21 := h.g0.c38
theorem i39 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 19 ∨ ¬ v 22 := h.g0.c39
theorem i40 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 19 ∨ ¬ v 23 := h.g0.c40
theorem i41 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 24 := h.g0.c41
theorem i42 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 25 := h.g0.c42
theorem i43 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 26 := h.g0.c43
theorem i44 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 19 ∨ ¬ v 27 := h.g0.c44
theorem i45 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c45
theorem i46 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 20 ∨ ¬ v 22 := h.g0.c46
theorem i47 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 20 ∨ ¬ v 23 := h.g0.c47
theorem i48 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 20 ∨ ¬ v 24 := h.g0.c48
theorem i49 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 25 := h.g0.c49
theorem i50 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 26 := h.g0.c50
theorem i51 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 27 := h.g0.c51
theorem i52 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c52
theorem i53 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 21 ∨ ¬ v 23 := h.g0.c53
theorem i54 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 21 ∨ ¬ v 24 := h.g0.c54
theorem i55 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 21 ∨ ¬ v 25 := h.g0.c55
theorem i56 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 26 := h.g0.c56
theorem i57 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 27 := h.g0.c57
theorem i58 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 23 := h.g0.c58
theorem i59 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 24 := h.g0.c59
theorem i60 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 22 ∨ ¬ v 25 := h.g0.c60
theorem i61 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 22 ∨ ¬ v 26 := h.g0.c61
theorem i62 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 22 ∨ ¬ v 27 := h.g0.c62
theorem i63 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 24 := h.g0.c63
theorem i64 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 25 := h.g0.c64
theorem i65 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 23 ∨ ¬ v 26 := h.g0.c65
theorem i66 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 27 := h.g0.c66
theorem i67 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 25 := h.g0.c67
theorem i68 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 24 ∨ ¬ v 26 := h.g0.c68
theorem i69 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 27 := h.g0.c69
theorem i70 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 25 ∨ ¬ v 26 := h.g0.c70
theorem i71 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 27 := h.g0.c71
theorem i72 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 26 ∨ ¬ v 27 := h.g0.c72
theorem i73 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 28 ∨ ¬ v 29 := h.g0.c73
theorem i74 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 28 ∨ ¬ v 30 := h.g0.c74
theorem i75 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 28 ∨ ¬ v 31 := h.g0.c75
theorem i76 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 28 ∨ ¬ v 32 := h.g0.c76
theorem i77 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 28 ∨ ¬ v 33 := h.g0.c77
theorem i78 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 28 ∨ ¬ v 34 := h.g0.c78
theorem i79 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 28 ∨ ¬ v 35 := h.g0.c79
theorem i80 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 28 ∨ ¬ v 36 := h.g0.c80
theorem i81 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 30 := h.g1.c81
theorem i82 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 31 := h.g1.c82
theorem i83 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 29 ∨ ¬ v 32 := h.g1.c83
theorem i84 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 33 := h.g1.c84
theorem i85 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 29 ∨ ¬ v 34 := h.g1.c85
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 29 ∨ ¬ v 35 := h.g1.c86
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 29 ∨ ¬ v 36 := h.g1.c87
theorem i88 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 31 := h.g1.c88
theorem i89 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 32 := h.g1.c89
theorem i90 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 33 := h.g1.c90
theorem i91 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 34 := h.g1.c91
theorem i92 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 30 ∨ ¬ v 35 := h.g1.c92
theorem i93 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 30 ∨ ¬ v 36 := h.g1.c93
theorem i94 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 31 ∨ ¬ v 32 := h.g1.c94
theorem i95 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 33 := h.g1.c95
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 34 := h.g1.c96
theorem i97 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 31 ∨ ¬ v 35 := h.g1.c97
theorem i98 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 31 ∨ ¬ v 36 := h.g1.c98
theorem i99 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 33 := h.g1.c99
theorem i100 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 34 := h.g1.c100
theorem i101 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 32 ∨ ¬ v 35 := h.g1.c101
theorem i102 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 32 ∨ ¬ v 36 := h.g1.c102
theorem i103 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 33 ∨ ¬ v 34 := h.g1.c103
theorem i104 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 33 ∨ ¬ v 35 := h.g1.c104
theorem i105 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 36 := h.g1.c105
theorem i106 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c106
theorem i107 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 34 ∨ ¬ v 36 := h.g1.c107
theorem i108 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 35 ∨ ¬ v 36 := h.g1.c108
theorem i109 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 37 ∨ ¬ v 38 := h.g1.c109
theorem i110 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 39 := h.g1.c110
theorem i111 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 40 := h.g1.c111
theorem i112 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 41 := h.g1.c112
theorem i113 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 42 := h.g1.c113
theorem i114 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 37 ∨ ¬ v 43 := h.g1.c114
theorem i115 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 37 ∨ ¬ v 44 := h.g1.c115
theorem i116 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 37 ∨ ¬ v 45 := h.g1.c116
theorem i117 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 38 ∨ ¬ v 39 := h.g1.c117
theorem i118 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 40 := h.g1.c118
theorem i119 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 41 := h.g1.c119
theorem i120 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 42 := h.g1.c120
theorem i121 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 43 := h.g1.c121
theorem i122 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 38 ∨ ¬ v 44 := h.g1.c122
theorem i123 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 38 ∨ ¬ v 45 := h.g1.c123
theorem i124 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 39 ∨ ¬ v 40 := h.g1.c124
theorem i125 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 41 := h.g1.c125
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 42 := h.g1.c126
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 39 ∨ ¬ v 43 := h.g1.c127
theorem i128 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 39 ∨ ¬ v 44 := h.g1.c128
theorem i129 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 17 ∨ ¬ v 39 ∨ ¬ v 45 := h.g1.c129
theorem i130 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 41 := h.g1.c130
theorem i131 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 42 := h.g1.c131
theorem i132 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 43 := h.g1.c132
theorem i133 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 40 ∨ ¬ v 44 := h.g1.c133
theorem i134 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 40 ∨ ¬ v 45 := h.g1.c134
theorem i135 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 42 := h.g1.c135
theorem i136 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 43 := h.g1.c136
theorem i137 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 41 ∨ ¬ v 44 := h.g1.c137
theorem i138 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 45 := h.g1.c138
theorem i139 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 42 ∨ ¬ v 43 := h.g1.c139
theorem i140 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 42 ∨ ¬ v 44 := h.g1.c140
theorem i141 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 17 ∨ ¬ v 42 ∨ ¬ v 45 := h.g1.c141
theorem i142 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 43 ∨ ¬ v 44 := h.g1.c142
theorem i143 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 43 ∨ ¬ v 45 := h.g1.c143
theorem i144 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45 := h.g1.c144
theorem i145 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 46 ∨ ¬ v 47 := h.g1.c145
theorem i146 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 46 ∨ ¬ v 48 := h.g1.c146
theorem i147 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 46 ∨ ¬ v 49 := h.g1.c147
theorem i148 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 50 := h.g1.c148
theorem i150 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 46 ∨ ¬ v 52 := h.g1.c150
theorem i152 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 17 ∨ ¬ v 46 ∨ ¬ v 54 := h.g1.c152
theorem i153 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 47 ∨ ¬ v 48 := h.g1.c153
theorem i154 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 47 ∨ ¬ v 49 := h.g1.c154
theorem i155 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 47 ∨ ¬ v 50 := h.g1.c155
theorem i156 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 51 := h.g1.c156
theorem i157 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 47 ∨ ¬ v 52 := h.g1.c157
theorem i158 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 47 ∨ ¬ v 53 := h.g1.c158
theorem i159 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 17 ∨ ¬ v 47 ∨ ¬ v 54 := h.g1.c159
theorem i160 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 48 ∨ ¬ v 49 := h.g1.c160
theorem i161 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 48 ∨ ¬ v 50 := h.g1.c161
theorem i166 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 49 ∨ ¬ v 50 := h.g1.c166
theorem i168 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 49 ∨ ¬ v 52 := h.g2.c168
theorem i170 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 54 := h.g2.c170
theorem i173 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 50 ∨ ¬ v 53 := h.g2.c173
theorem i181 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 55 ∨ ¬ v 56 := h.g2.c181
theorem i182 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 55 ∨ ¬ v 57 := h.g2.c182
theorem i183 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 55 ∨ ¬ v 58 := h.g2.c183
theorem i184 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 55 ∨ ¬ v 59 := h.g2.c184
theorem i185 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 55 ∨ ¬ v 60 := h.g2.c185
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 55 ∨ ¬ v 61 := h.g2.c186
theorem i187 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 15 ∨ ¬ v 55 ∨ ¬ v 62 := h.g2.c187
theorem i189 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 56 ∨ ¬ v 57 := h.g2.c189
theorem i190 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 56 ∨ ¬ v 58 := h.g2.c190
theorem i191 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 56 ∨ ¬ v 59 := h.g2.c191
theorem i192 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 56 ∨ ¬ v 60 := h.g2.c192
theorem i193 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 56 ∨ ¬ v 61 := h.g2.c193
theorem i194 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 56 ∨ ¬ v 62 := h.g2.c194
theorem i196 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 57 ∨ ¬ v 58 := h.g2.c196
theorem i197 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 59 := h.g2.c197
theorem i199 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 61 := h.g2.c199
theorem i202 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 58 ∨ ¬ v 59 := h.g2.c202
theorem i203 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 58 ∨ ¬ v 60 := h.g2.c203
theorem i205 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 58 ∨ ¬ v 62 := h.g2.c205
theorem i207 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 60 := h.g2.c207
theorem i208 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 59 ∨ ¬ v 61 := h.g2.c208
theorem i209 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 59 ∨ ¬ v 62 := h.g2.c209
theorem i215 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 61 ∨ ¬ v 63 := h.g2.c215
theorem i217 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 19 ∨ ¬ v 20 := h.g2.c217
theorem i218 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 19 ∨ ¬ v 21 := h.g2.c218
theorem i219 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 19 ∨ ¬ v 22 := h.g2.c219
theorem i220 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 19 ∨ ¬ v 23 := h.g2.c220
theorem i221 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 24 := h.g2.c221
theorem i222 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 25 := h.g2.c222
theorem i223 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 26 := h.g2.c223
theorem i224 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 27 := h.g2.c224
theorem i225 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 20 ∨ ¬ v 21 := h.g2.c225
theorem i226 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 20 ∨ ¬ v 22 := h.g2.c226
theorem i227 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 20 ∨ ¬ v 23 := h.g2.c227
theorem i228 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 24 := h.g2.c228
theorem i229 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 25 := h.g2.c229
theorem i230 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 26 := h.g2.c230
theorem i231 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 27 := h.g2.c231
theorem i232 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 21 ∨ ¬ v 22 := h.g2.c232
theorem i233 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 21 ∨ ¬ v 23 := h.g2.c233
theorem i234 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 21 ∨ ¬ v 24 := h.g2.c234
theorem i235 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 21 ∨ ¬ v 25 := h.g2.c235
theorem i236 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 26 := h.g2.c236
theorem i237 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 27 := h.g2.c237
theorem i238 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 23 := h.g2.c238
theorem i239 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 24 := h.g2.c239
theorem i240 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 25 := h.g2.c240
theorem i241 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 26 := h.g2.c241
theorem i242 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 27 := h.g2.c242
theorem i243 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 23 ∨ ¬ v 24 := h.g2.c243
theorem i244 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 23 ∨ ¬ v 25 := h.g2.c244
theorem i245 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 23 ∨ ¬ v 26 := h.g2.c245
theorem i246 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 27 := h.g2.c246
theorem i247 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 25 := h.g2.c247
theorem i248 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 24 ∨ ¬ v 26 := h.g2.c248
theorem i249 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 27 := h.g2.c249
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 25 ∨ ¬ v 26 := h.g2.c250
theorem i251 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 27 := h.g2.c251
theorem i252 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 27 := h.g2.c252
theorem i253 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 28 ∨ ¬ v 29 := h.g2.c253
theorem i254 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 28 ∨ ¬ v 30 := h.g2.c254
theorem i255 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 28 ∨ ¬ v 31 := h.g2.c255
theorem i256 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 28 ∨ ¬ v 32 := h.g2.c256
theorem i257 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 28 ∨ ¬ v 33 := h.g2.c257
theorem i258 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 28 ∨ ¬ v 34 := h.g2.c258
theorem i259 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 28 ∨ ¬ v 35 := h.g2.c259
theorem i260 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 28 ∨ ¬ v 36 := h.g2.c260
theorem i261 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c261
theorem i262 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 31 := h.g2.c262
theorem i263 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 32 := h.g2.c263
theorem i264 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 33 := h.g2.c264
theorem i265 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 34 := h.g2.c265
theorem i266 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 35 := h.g2.c266
theorem i267 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 36 := h.g2.c267
theorem i268 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 30 ∨ ¬ v 31 := h.g2.c268
theorem i269 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 30 ∨ ¬ v 32 := h.g2.c269
theorem i270 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 30 ∨ ¬ v 33 := h.g2.c270
theorem i271 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 30 ∨ ¬ v 34 := h.g3.c271
theorem i272 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 30 ∨ ¬ v 35 := h.g3.c272
theorem i273 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 36 := h.g3.c273
theorem i274 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 32 := h.g3.c274
theorem i275 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 33 := h.g3.c275
theorem i276 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 34 := h.g3.c276
theorem i277 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 31 ∨ ¬ v 35 := h.g3.c277
theorem i278 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 36 := h.g3.c278
theorem i279 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 33 := h.g3.c279
theorem i280 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 34 := h.g3.c280
theorem i281 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 32 ∨ ¬ v 35 := h.g3.c281
theorem i282 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 32 ∨ ¬ v 36 := h.g3.c282
theorem i283 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 33 ∨ ¬ v 34 := h.g3.c283
theorem i284 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 33 ∨ ¬ v 35 := h.g3.c284
theorem i285 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 36 := h.g3.c285
theorem i286 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 34 ∨ ¬ v 35 := h.g3.c286
theorem i287 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 36 := h.g3.c287
theorem i288 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 35 ∨ ¬ v 36 := h.g3.c288
theorem i289 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 37 ∨ ¬ v 38 := h.g3.c289
theorem i290 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 37 ∨ ¬ v 39 := h.g3.c290
theorem i291 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 37 ∨ ¬ v 40 := h.g3.c291
theorem i292 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 37 ∨ ¬ v 41 := h.g3.c292
theorem i293 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 37 ∨ ¬ v 42 := h.g3.c293
theorem i294 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 37 ∨ ¬ v 43 := h.g3.c294
theorem i295 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 37 ∨ ¬ v 44 := h.g3.c295
theorem i296 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 45 := h.g3.c296
theorem i297 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 38 ∨ ¬ v 39 := h.g3.c297
theorem i298 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 40 := h.g3.c298
theorem i299 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 41 := h.g3.c299
theorem i300 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 38 ∨ ¬ v 42 := h.g3.c300
theorem i301 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 43 := h.g3.c301
theorem i302 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 38 ∨ ¬ v 44 := h.g3.c302
theorem i303 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 38 ∨ ¬ v 45 := h.g3.c303
theorem i304 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 39 ∨ ¬ v 40 := h.g3.c304
theorem i305 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 41 := h.g3.c305
theorem i306 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 39 ∨ ¬ v 42 := h.g3.c306
theorem i307 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 39 ∨ ¬ v 43 := h.g3.c307
theorem i308 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 16 ∨ ¬ v 39 ∨ ¬ v 44 := h.g3.c308
theorem i309 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 39 ∨ ¬ v 45 := h.g3.c309
theorem i310 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 41 := h.g3.c310
theorem i311 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 40 ∨ ¬ v 42 := h.g3.c311
theorem i312 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 40 ∨ ¬ v 43 := h.g3.c312
theorem i313 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 40 ∨ ¬ v 44 := h.g3.c313
theorem i314 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 40 ∨ ¬ v 45 := h.g3.c314
theorem i315 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 42 := h.g3.c315
theorem i316 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 43 := h.g3.c316
theorem i317 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 16 ∨ ¬ v 41 ∨ ¬ v 44 := h.g3.c317
theorem i318 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 45 := h.g3.c318
theorem i319 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 42 ∨ ¬ v 43 := h.g3.c319
theorem i320 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 42 ∨ ¬ v 44 := h.g3.c320
theorem i321 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 42 ∨ ¬ v 45 := h.g3.c321
theorem i322 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44 := h.g3.c322
theorem i323 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 45 := h.g3.c323
theorem i324 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 45 := h.g3.c324
theorem i326 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 46 ∨ ¬ v 48 := h.g3.c326
theorem i327 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 46 ∨ ¬ v 49 := h.g3.c327
theorem i328 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 50 := h.g3.c328
theorem i332 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 46 ∨ ¬ v 54 := h.g3.c332
theorem i334 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 47 ∨ ¬ v 49 := h.g3.c334
theorem i336 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 51 := h.g3.c336
theorem i339 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 47 ∨ ¬ v 54 := h.g3.c339
theorem i340 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 48 ∨ ¬ v 49 := h.g3.c340
theorem i341 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 48 ∨ ¬ v 50 := h.g3.c341
theorem i346 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 49 ∨ ¬ v 50 := h.g3.c346
theorem i347 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 51 := h.g3.c347
theorem i350 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 49 ∨ ¬ v 54 := h.g3.c350
theorem i351 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 50 ∨ ¬ v 51 := h.g3.c351
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 51 ∨ ¬ v 53 := h.g3.c356
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 55 ∨ ¬ v 57 := h.g3.c362
theorem i363 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 55 ∨ ¬ v 58 := h.g3.c363
theorem i364 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 55 ∨ ¬ v 59 := h.g3.c364
theorem i365 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 55 ∨ ¬ v 60 := h.g3.c365
theorem i366 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 55 ∨ ¬ v 61 := h.g3.c366
theorem i367 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 16 ∨ ¬ v 55 ∨ ¬ v 62 := h.g3.c367
theorem i368 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 18 ∨ ¬ v 55 ∨ ¬ v 63 := h.g3.c368
theorem i370 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 56 ∨ ¬ v 58 := h.g3.c370
theorem i371 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 10 ∨ ¬ v 56 ∨ ¬ v 59 := h.g3.c371
theorem i373 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 14 ∨ ¬ v 56 ∨ ¬ v 61 := h.g3.c373
theorem i374 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 16 ∨ ¬ v 56 ∨ ¬ v 62 := h.g3.c374
theorem i376 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 57 ∨ ¬ v 58 := h.g3.c376
theorem i377 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 57 ∨ ¬ v 59 := h.g4.c377
theorem i381 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 63 := h.g4.c381
theorem i382 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 58 ∨ ¬ v 59 := h.g4.c382
theorem i383 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 58 ∨ ¬ v 60 := h.g4.c383
theorem i385 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 58 ∨ ¬ v 62 := h.g4.c385
theorem i386 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 63 := h.g4.c386
theorem i397 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 28 ∨ ¬ v 29 := h.g4.c397
theorem i398 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 28 ∨ ¬ v 30 := h.g4.c398
theorem i399 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 31 := h.g4.c399
theorem i400 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 32 := h.g4.c400
theorem i401 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 33 := h.g4.c401
theorem i402 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 34 := h.g4.c402
theorem i403 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 35 := h.g4.c403
theorem i404 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 36 := h.g4.c404
theorem i405 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 30 := h.g4.c405
theorem i406 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 29 ∨ ¬ v 31 := h.g4.c406
theorem i407 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 32 := h.g4.c407
theorem i408 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 33 := h.g4.c408
theorem i409 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 34 := h.g4.c409
theorem i410 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 35 := h.g4.c410
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 36 := h.g4.c411
theorem i412 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 31 := h.g4.c412
theorem i413 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 32 := h.g4.c413
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 33 := h.g4.c414
theorem i415 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 34 := h.g4.c415
theorem i416 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 30 ∨ ¬ v 35 := h.g4.c416
theorem i417 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 36 := h.g4.c417
theorem i418 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 32 := h.g4.c418
theorem i419 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 33 := h.g4.c419
theorem i420 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 34 := h.g4.c420
theorem i421 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 35 := h.g4.c421
theorem i422 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 36 := h.g4.c422
theorem i423 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 33 := h.g4.c423
theorem i424 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 34 := h.g4.c424
theorem i425 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 32 ∨ ¬ v 35 := h.g4.c425
theorem i426 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 36 := h.g4.c426
theorem i427 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 34 := h.g4.c427
theorem i428 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 35 := h.g4.c428
theorem i429 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 36 := h.g4.c429
theorem i430 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 35 := h.g4.c430
theorem i431 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 36 := h.g4.c431
theorem i432 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 36 := h.g4.c432
theorem i433 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 38 := h.g4.c433
theorem i434 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 39 := h.g4.c434
theorem i435 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 37 ∨ ¬ v 40 := h.g4.c435
theorem i436 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 37 ∨ ¬ v 41 := h.g4.c436
theorem i437 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 42 := h.g4.c437
theorem i438 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 37 ∨ ¬ v 43 := h.g4.c438
theorem i439 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 44 := h.g4.c439
theorem i440 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 45 := h.g4.c440
theorem i441 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 39 := h.g4.c441
theorem i442 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 40 := h.g4.c442
theorem i443 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 41 := h.g4.c443
theorem i444 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 42 := h.g4.c444
theorem i445 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 43 := h.g4.c445
theorem i446 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 44 := h.g4.c446
theorem i447 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 27 ∨ ¬ v 38 ∨ ¬ v 45 := h.g4.c447
theorem i448 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 39 ∨ ¬ v 40 := h.g4.c448
theorem i449 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 41 := h.g4.c449
theorem i450 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 42 := h.g4.c450
theorem i451 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 43 := h.g4.c451
theorem i452 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 44 := h.g4.c452
theorem i453 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 39 ∨ ¬ v 45 := h.g4.c453
theorem i454 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 40 ∨ ¬ v 41 := h.g4.c454
theorem i455 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 42 := h.g4.c455
theorem i456 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 40 ∨ ¬ v 43 := h.g4.c456
theorem i457 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 40 ∨ ¬ v 44 := h.g4.c457
theorem i458 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 45 := h.g4.c458
theorem i459 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 42 := h.g4.c459
theorem i460 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 43 := h.g4.c460
theorem i461 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 44 := h.g4.c461
theorem i462 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 45 := h.g4.c462
theorem i463 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 42 ∨ ¬ v 43 := h.g4.c463
theorem i464 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 44 := h.g4.c464
theorem i465 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 45 := h.g4.c465
theorem i466 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 44 := h.g4.c466
theorem i467 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 45 := h.g4.c467
theorem i468 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 45 := h.g4.c468
theorem i469 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 47 := h.g4.c469
theorem i471 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 49 := h.g4.c471
theorem i472 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 46 ∨ ¬ v 50 := h.g5.c472
theorem i476 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 46 ∨ ¬ v 54 := h.g5.c476
theorem i477 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 48 := h.g5.c477
theorem i478 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 47 ∨ ¬ v 49 := h.g5.c478
theorem i479 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 47 ∨ ¬ v 50 := h.g5.c479
theorem i482 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 47 ∨ ¬ v 53 := h.g5.c482
theorem i484 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 48 ∨ ¬ v 49 := h.g5.c484
theorem i489 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 48 ∨ ¬ v 54 := h.g5.c489
theorem i492 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 52 := h.g5.c492
theorem i494 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 49 ∨ ¬ v 54 := h.g5.c494
theorem i505 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 55 ∨ ¬ v 56 := h.g5.c505
theorem i506 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 55 ∨ ¬ v 57 := h.g5.c506
theorem i507 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 55 ∨ ¬ v 58 := h.g5.c507
theorem i508 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 55 ∨ ¬ v 59 := h.g5.c508
theorem i512 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 27 ∨ ¬ v 55 ∨ ¬ v 63 := h.g5.c512
theorem i513 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 56 ∨ ¬ v 57 := h.g5.c513
theorem i514 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 56 ∨ ¬ v 58 := h.g5.c514
theorem i515 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 56 ∨ ¬ v 59 := h.g5.c515
theorem i516 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 56 ∨ ¬ v 60 := h.g5.c516
theorem i520 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 57 ∨ ¬ v 58 := h.g5.c520
theorem i521 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 57 ∨ ¬ v 59 := h.g5.c521
theorem i523 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 61 := h.g5.c523
theorem i525 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 63 := h.g5.c525
theorem i526 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 58 ∨ ¬ v 59 := h.g5.c526
theorem i528 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 58 ∨ ¬ v 61 := h.g5.c528
theorem i530 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 63 := h.g5.c530
theorem i541 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 37 ∨ ¬ v 38 := h.g5.c541
theorem i542 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 37 ∨ ¬ v 39 := h.g5.c542
theorem i543 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 40 := h.g5.c543
theorem i544 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 41 := h.g5.c544
theorem i545 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 37 ∨ ¬ v 42 := h.g5.c545
theorem i546 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 43 := h.g5.c546
theorem i547 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 44 := h.g5.c547
theorem i548 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 45 := h.g5.c548
theorem i549 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 39 := h.g5.c549
theorem i550 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 40 := h.g5.c550
theorem i551 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 41 := h.g5.c551
theorem i552 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 42 := h.g5.c552
theorem i553 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 43 := h.g5.c553
theorem i554 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 44 := h.g5.c554
theorem i555 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 45 := h.g5.c555
theorem i556 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 40 := h.g5.c556
theorem i557 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 41 := h.g5.c557
theorem i558 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 42 := h.g5.c558
theorem i559 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 43 := h.g5.c559
theorem i560 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 44 := h.g5.c560
theorem i561 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 45 := h.g5.c561
theorem i562 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 41 := h.g5.c562
theorem i563 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 42 := h.g5.c563
theorem i564 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 43 := h.g5.c564
theorem i565 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 44 := h.g5.c565
theorem i566 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 45 := h.g5.c566
theorem i567 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 42 := h.g5.c567
theorem i568 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 43 := h.g5.c568
theorem i569 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 44 := h.g5.c569
theorem i570 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 45 := h.g5.c570
theorem i571 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 43 := h.g5.c571
theorem i572 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 42 ∨ ¬ v 44 := h.g5.c572
theorem i573 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 45 := h.g5.c573
theorem i574 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 44 := h.g5.c574
theorem i575 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 45 := h.g5.c575
theorem i576 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 45 := h.g5.c576
theorem i577 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 46 ∨ ¬ v 47 := h.g5.c577
theorem i578 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 48 := h.g5.c578
theorem i579 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 46 ∨ ¬ v 49 := h.g5.c579
theorem i580 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 50 := h.g5.c580
theorem i581 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 51 := h.g5.c581
theorem i582 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 52 := h.g5.c582
theorem i584 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 46 ∨ ¬ v 54 := h.g5.c584
theorem i585 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 47 ∨ ¬ v 48 := h.g5.c585
theorem i586 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 47 ∨ ¬ v 49 := h.g5.c586
theorem i587 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 50 := h.g5.c587
theorem i588 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 51 := h.g5.c588
theorem i593 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 48 ∨ ¬ v 50 := h.g5.c593
theorem i594 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 48 ∨ ¬ v 51 := h.g5.c594
theorem i597 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 48 ∨ ¬ v 54 := h.g5.c597
theorem i598 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 49 ∨ ¬ v 50 := h.g5.c598
theorem i599 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 49 ∨ ¬ v 51 := h.g5.c599
theorem i600 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 49 ∨ ¬ v 52 := h.g5.c600
theorem i601 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 49 ∨ ¬ v 53 := h.g5.c601
theorem i602 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 49 ∨ ¬ v 54 := h.g6.c602
theorem i603 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 51 := h.g6.c603
theorem i606 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 50 ∨ ¬ v 54 := h.g6.c606
theorem i613 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 55 ∨ ¬ v 56 := h.g6.c613
theorem i614 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 55 ∨ ¬ v 57 := h.g6.c614
theorem i615 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 55 ∨ ¬ v 58 := h.g6.c615
theorem i616 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 59 := h.g6.c616
theorem i618 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 34 ∨ ¬ v 55 ∨ ¬ v 61 := h.g6.c618
theorem i622 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 56 ∨ ¬ v 58 := h.g6.c622
theorem i623 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 59 := h.g6.c623
theorem i624 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 56 ∨ ¬ v 60 := h.g6.c624
theorem i628 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 57 ∨ ¬ v 58 := h.g6.c628
theorem i629 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 57 ∨ ¬ v 59 := h.g6.c629
theorem i630 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 60 := h.g6.c630
theorem i634 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 58 ∨ ¬ v 59 := h.g6.c634
theorem i638 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 58 ∨ ¬ v 63 := h.g6.c638
theorem i639 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 59 ∨ ¬ v 60 := h.g6.c639
theorem i640 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 59 ∨ ¬ v 61 := h.g6.c640
theorem i641 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 59 ∨ ¬ v 62 := h.g6.c641
theorem i642 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 59 ∨ ¬ v 63 := h.g6.c642
theorem i645 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 63 := h.g6.c645
theorem i649 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 47 := h.g6.c649
theorem i651 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 49 := h.g6.c651
theorem i652 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 50 := h.g6.c652
theorem i656 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 54 := h.g6.c656
theorem i657 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 48 := h.g6.c657
theorem i658 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 49 := h.g6.c658
theorem i659 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 50 := h.g6.c659
theorem i660 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 51 := h.g6.c660
theorem i664 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 49 := h.g6.c664
theorem i665 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 50 := h.g6.c665
theorem i670 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 50 := h.g6.c670
theorem i671 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 49 ∨ ¬ v 51 := h.g6.c671
theorem i673 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 53 := h.g6.c673
theorem i675 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 51 := h.g6.c675
theorem i676 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 50 ∨ ¬ v 52 := h.g6.c676
theorem i678 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 50 ∨ ¬ v 54 := h.g6.c678
theorem i681 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 51 ∨ ¬ v 54 := h.g6.c681
theorem i685 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 55 ∨ ¬ v 56 := h.g6.c685
theorem i686 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 57 := h.g6.c686
theorem i687 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 55 ∨ ¬ v 58 := h.g6.c687
theorem i688 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 55 ∨ ¬ v 59 := h.g6.c688
theorem i690 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 55 ∨ ¬ v 61 := h.g6.c690
theorem i693 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 56 ∨ ¬ v 57 := h.g6.c693
theorem i694 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 58 := h.g6.c694
theorem i697 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 56 ∨ ¬ v 61 := h.g6.c697
theorem i698 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 56 ∨ ¬ v 62 := h.g6.c698
theorem i700 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 57 ∨ ¬ v 58 := h.g6.c700
theorem i701 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 59 := h.g6.c701
theorem i706 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 58 ∨ ¬ v 59 := h.g6.c706
theorem i707 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 60 := h.g6.c707
theorem i714 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 59 ∨ ¬ v 63 := h.g6.c714
theorem i737 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 50 ∨ ¬ v 57 ∨ ¬ v 59 := h.g6.c737
theorem i768 (v : Nat → Prop) (h : Inputs v) : v 75 ∨ v 76 ∨ v 77 ∨ v 78 ∨ v 79 ∨ v 80 := h.g6.c768
theorem i770 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 := h.g6.c770
theorem i777 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 65 := h.g6.c777
theorem i785 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 93 := h.g6.c785
theorem i786 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 94 ∨ v 3 := h.g6.c786
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 95 ∨ v 19 := h.g6.c787
theorem i788 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 96 ∨ v 28 := h.g6.c788
theorem i789 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 97 ∨ v 37 := h.g6.c789
theorem i790 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 98 ∨ v 46 := h.g6.c790
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 99 ∨ v 55 := h.g6.c791
theorem i792 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ v 100 := h.g6.c792
theorem i793 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 101 ∨ v 3 := h.g6.c793
theorem i794 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 102 ∨ v 19 := h.g6.c794
theorem i795 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 103 ∨ v 28 := h.g6.c795
theorem i797 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 105 ∨ v 46 := h.g6.c797
theorem i799 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ v 107 := h.g6.c799
theorem i800 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 108 ∨ v 3 := h.g6.c800
theorem i801 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 109 ∨ v 19 := h.g6.c801
theorem i802 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 110 ∨ v 28 := h.g6.c802
theorem i806 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ v 114 := h.g6.c806
theorem i807 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 115 ∨ v 3 := h.g6.c807
theorem i808 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 116 ∨ v 19 := h.g6.c808
theorem i809 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 117 ∨ v 28 := h.g6.c809
theorem i810 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 118 ∨ v 37 := h.g6.c810
theorem i824 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 122 ∨ v 123 ∨ v 124 ∨ v 125 ∨ v 126 := h.g6.c824
theorem i826 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 := h.g6.c826
theorem i833 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 87 := h.g6.c833
theorem i841 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ v 94 := h.g7.c841
theorem i842 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 93 ∨ v 2 := h.g7.c842
theorem i843 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 95 ∨ v 20 := h.g7.c843
theorem i846 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 98 ∨ v 47 := h.g7.c846
theorem i847 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 99 ∨ v 56 := h.g7.c847
theorem i848 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ v 101 := h.g7.c848
theorem i849 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 100 ∨ v 2 := h.g7.c849
theorem i850 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 102 ∨ v 20 := h.g7.c850
theorem i851 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 103 ∨ v 29 := h.g7.c851
theorem i852 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 104 ∨ v 38 := h.g7.c852
theorem i853 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 105 ∨ v 47 := h.g7.c853
theorem i854 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 106 ∨ v 56 := h.g7.c854
theorem i855 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 108 := h.g7.c855
theorem i856 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 107 ∨ v 2 := h.g7.c856
theorem i857 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 109 ∨ v 20 := h.g7.c857
theorem i858 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 110 ∨ v 29 := h.g7.c858
theorem i859 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 111 ∨ v 38 := h.g7.c859
theorem i860 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 112 ∨ v 47 := h.g7.c860
theorem i861 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 113 ∨ v 56 := h.g7.c861
theorem i862 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 115 := h.g7.c862
theorem i864 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 116 ∨ v 20 := h.g7.c864
theorem i865 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 117 ∨ v 29 := h.g7.c865
theorem i866 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 118 ∨ v 38 := h.g7.c866
theorem i880 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 128 ∨ v 129 ∨ v 130 ∨ v 131 ∨ v 132 := h.g7.c880
theorem i882 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 := h.g7.c882
theorem i889 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ v 88 := h.g7.c889
theorem i897 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ v 95 := h.g7.c897
theorem i898 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 93 ∨ v 5 := h.g7.c898
theorem i899 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 94 ∨ v 6 := h.g7.c899
theorem i900 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 96 ∨ v 30 := h.g7.c900
theorem i901 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 97 ∨ v 39 := h.g7.c901
theorem i904 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ v 102 := h.g7.c904
theorem i905 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 100 ∨ v 5 := h.g7.c905
theorem i906 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 101 ∨ v 6 := h.g7.c906
theorem i907 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 103 ∨ v 30 := h.g7.c907
theorem i908 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 104 ∨ v 39 := h.g7.c908
theorem i909 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 105 ∨ v 48 := h.g7.c909
theorem i910 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 106 ∨ v 57 := h.g7.c910
theorem i911 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ v 109 := h.g7.c911
theorem i912 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 107 ∨ v 5 := h.g7.c912
theorem i913 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 108 ∨ v 6 := h.g7.c913
theorem i914 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 110 ∨ v 30 := h.g7.c914
theorem i915 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 111 ∨ v 39 := h.g7.c915
theorem i916 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 112 ∨ v 48 := h.g7.c916
theorem i917 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 113 ∨ v 57 := h.g7.c917
theorem i918 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 116 := h.g7.c918
theorem i919 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 114 ∨ v 5 := h.g7.c919
theorem i921 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 117 ∨ v 30 := h.g7.c921
theorem i922 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 118 ∨ v 39 := h.g7.c922
theorem i936 (v : Nat → Prop) (h : Inputs v) : v 133 ∨ v 134 ∨ v 135 ∨ v 136 ∨ v 137 ∨ v 138 := h.g7.c936
theorem i938 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 := h.g7.c938
theorem i945 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ v 89 := h.g7.c945
theorem i953 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ v 96 := h.g7.c953
theorem i955 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 94 ∨ v 8 := h.g7.c955
theorem i956 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 95 ∨ v 22 := h.g7.c956
theorem i960 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 103 := h.g7.c960
theorem i961 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 100 ∨ v 7 := h.g7.c961
theorem i962 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 101 ∨ v 8 := h.g7.c962
theorem i963 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 102 ∨ v 22 := h.g7.c963
theorem i964 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 104 ∨ v 40 := h.g7.c964
theorem i967 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ v 110 := h.g7.c967
theorem i968 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 107 ∨ v 7 := h.g7.c968
theorem i969 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 108 ∨ v 8 := h.g7.c969
theorem i970 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 109 ∨ v 22 := h.g7.c970
theorem i971 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 111 ∨ v 40 := h.g7.c971
theorem i972 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 112 ∨ v 49 := h.g7.c972
theorem i973 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 113 ∨ v 58 := h.g7.c973
theorem i974 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 117 := h.g7.c974
theorem i975 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 114 ∨ v 7 := h.g7.c975
theorem i976 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 115 ∨ v 8 := h.g7.c976
theorem i977 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 116 ∨ v 22 := h.g7.c977
theorem i978 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 118 ∨ v 40 := h.g7.c978
theorem i979 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 119 ∨ v 49 := h.g7.c979
theorem i980 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 120 ∨ v 58 := h.g7.c980
theorem i992 (v : Nat → Prop) (h : Inputs v) : v 139 ∨ v 140 ∨ v 141 ∨ v 142 ∨ v 143 ∨ v 144 := h.g7.c992
theorem i994 (v : Nat → Prop) (h : Inputs v) : ¬ v 139 := h.g7.c994
theorem i1001 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ v 90 := h.g7.c1001
theorem i1009 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 97 := h.g7.c1009
theorem i1016 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 104 := h.g7.c1016
theorem i1017 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 100 ∨ v 9 := h.g7.c1017
theorem i1018 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 101 ∨ v 10 := h.g8.c1018
theorem i1019 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 102 ∨ v 23 := h.g8.c1019
theorem i1020 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 103 ∨ v 32 := h.g8.c1020
theorem i1023 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 111 := h.g8.c1023
theorem i1024 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 107 ∨ v 9 := h.g8.c1024
theorem i1025 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 108 ∨ v 10 := h.g8.c1025
theorem i1026 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 109 ∨ v 23 := h.g8.c1026
theorem i1027 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 110 ∨ v 32 := h.g8.c1027
theorem i1029 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 113 ∨ v 59 := h.g8.c1029
theorem i1030 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 118 := h.g8.c1030
theorem i1032 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 115 ∨ v 10 := h.g8.c1032
theorem i1033 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 116 ∨ v 23 := h.g8.c1033
theorem i1034 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 117 ∨ v 32 := h.g8.c1034
theorem i1035 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 119 ∨ v 50 := h.g8.c1035
theorem i1036 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 120 ∨ v 59 := h.g8.c1036
theorem i1048 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149 ∨ v 150 ∨ v 151 := h.g8.c1048
theorem i1050 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 := h.g8.c1050
theorem i1057 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ v 91 := h.g8.c1057
theorem i1065 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 98 := h.g8.c1065
theorem i1066 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 93 ∨ v 1 := h.g8.c1066
theorem i1072 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ v 105 := h.g8.c1072
theorem i1073 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 100 ∨ v 1 := h.g8.c1073
theorem i1074 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 101 ∨ v 3 := h.g8.c1074
theorem i1075 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 102 ∨ v 19 := h.g8.c1075
theorem i1076 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 103 ∨ v 28 := h.g8.c1076
theorem i1079 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 112 := h.g8.c1079
theorem i1081 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 108 ∨ v 3 := h.g8.c1081
theorem i1082 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 109 ∨ v 19 := h.g8.c1082
theorem i1083 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 110 ∨ v 28 := h.g8.c1083
theorem i1085 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 113 ∨ v 55 := h.g8.c1085
theorem i1086 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 119 := h.g8.c1086
theorem i1091 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 118 ∨ v 37 := h.g8.c1091
theorem i1093 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 153 ∨ v 154 ∨ v 155 ∨ v 156 ∨ v 157 ∨ v 158 := h.g8.c1093
theorem i1095 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 := h.g8.c1095
theorem i1102 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 91 := h.g8.c1102
theorem i1110 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 98 := h.g8.c1110
theorem i1111 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 93 ∨ v 2 := h.g8.c1111
theorem i1112 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 94 ∨ v 4 := h.g8.c1112
theorem i1116 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 99 ∨ v 56 := h.g8.c1116
theorem i1117 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 105 := h.g8.c1117
theorem i1118 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 100 ∨ v 2 := h.g8.c1118
theorem i1119 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 101 ∨ v 4 := h.g8.c1119
theorem i1120 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 102 ∨ v 20 := h.g8.c1120
theorem i1123 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 106 ∨ v 56 := h.g8.c1123
theorem i1124 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 112 := h.g8.c1124
theorem i1126 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 108 ∨ v 4 := h.g8.c1126
theorem i1127 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 109 ∨ v 20 := h.g8.c1127
theorem i1128 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 110 ∨ v 29 := h.g8.c1128
theorem i1131 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 119 := h.g8.c1131
theorem i1135 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 117 ∨ v 29 := h.g8.c1135
theorem i1136 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 118 ∨ v 38 := h.g8.c1136
theorem i1137 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 120 ∨ v 56 := h.g8.c1137
theorem i1138 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 160 ∨ v 161 ∨ v 162 ∨ v 163 ∨ v 164 ∨ v 165 := h.g8.c1138
theorem i1140 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 := h.g8.c1140
theorem i1147 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 91 := h.g8.c1147
theorem i1155 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 98 := h.g8.c1155
theorem i1156 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 93 ∨ v 5 := h.g8.c1156
theorem i1157 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 94 ∨ v 6 := h.g8.c1157
theorem i1162 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 105 := h.g8.c1162
theorem i1163 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 100 ∨ v 5 := h.g8.c1163
theorem i1164 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 101 ∨ v 6 := h.g8.c1164
theorem i1165 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 102 ∨ v 21 := h.g8.c1165
theorem i1169 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ v 112 := h.g8.c1169
theorem i1172 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 109 ∨ v 21 := h.g8.c1172
theorem i1173 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 110 ∨ v 30 := h.g8.c1173
theorem i1175 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 113 ∨ v 57 := h.g8.c1175
theorem i1176 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 119 := h.g8.c1176
theorem i1180 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 117 ∨ v 30 := h.g8.c1180
theorem i1181 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 118 ∨ v 39 := h.g8.c1181
theorem i1182 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 120 ∨ v 57 := h.g8.c1182
theorem i1183 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 167 ∨ v 168 ∨ v 169 ∨ v 170 ∨ v 171 ∨ v 172 := h.g8.c1183
theorem i1185 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 := h.g8.c1185
theorem i1192 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 91 := h.g8.c1192
theorem i1200 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 98 := h.g8.c1200
theorem i1201 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 93 ∨ v 7 := h.g8.c1201
theorem i1202 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 94 ∨ v 8 := h.g8.c1202
theorem i1206 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 99 ∨ v 58 := h.g8.c1206
theorem i1207 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 105 := h.g8.c1207
theorem i1208 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 100 ∨ v 7 := h.g8.c1208
theorem i1209 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 101 ∨ v 8 := h.g8.c1209
theorem i1210 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 102 ∨ v 22 := h.g9.c1210
theorem i1211 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 103 ∨ v 31 := h.g9.c1211
theorem i1213 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 106 ∨ v 58 := h.g9.c1213
theorem i1214 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 112 := h.g9.c1214
theorem i1217 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 109 ∨ v 22 := h.g9.c1217
theorem i1218 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 110 ∨ v 31 := h.g9.c1218
theorem i1221 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 119 := h.g9.c1221
theorem i1225 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 117 ∨ v 31 := h.g9.c1225
theorem i1226 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 118 ∨ v 40 := h.g9.c1226
theorem i1227 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 120 ∨ v 58 := h.g9.c1227
theorem i1228 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 174 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179 := h.g9.c1228
theorem i1230 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 := h.g9.c1230
theorem i1237 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 91 := h.g9.c1237
theorem i1245 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 98 := h.g9.c1245
theorem i1246 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 93 ∨ v 9 := h.g9.c1246
theorem i1247 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 94 ∨ v 10 := h.g9.c1247
theorem i1251 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 99 ∨ v 59 := h.g9.c1251
theorem i1252 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 105 := h.g9.c1252
theorem i1253 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 100 ∨ v 9 := h.g9.c1253
theorem i1254 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 101 ∨ v 10 := h.g9.c1254
theorem i1255 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 102 ∨ v 23 := h.g9.c1255
theorem i1259 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 112 := h.g9.c1259
theorem i1262 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 109 ∨ v 23 := h.g9.c1262
theorem i1263 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 110 ∨ v 32 := h.g9.c1263
theorem i1264 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 111 ∨ v 41 := h.g9.c1264
theorem i1265 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 113 ∨ v 59 := h.g9.c1265
theorem i1266 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 119 := h.g9.c1266
theorem i1271 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 118 ∨ v 41 := h.g9.c1271
theorem i1272 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 120 ∨ v 59 := h.g9.c1272
theorem i1273 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 ∨ v 185 ∨ v 186 := h.g9.c1273
theorem i1275 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 := h.g9.c1275
theorem i1282 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 91 := h.g9.c1282
theorem i1291 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 := h.g9.c1291
theorem i1298 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 105 := h.g9.c1298
theorem i1299 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 100 ∨ v 11 := h.g9.c1299
theorem i1300 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 101 ∨ v 12 := h.g9.c1300
theorem i1301 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 102 ∨ v 24 := h.g9.c1301
theorem i1304 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 106 ∨ v 60 := h.g9.c1304
theorem i1305 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 112 := h.g9.c1305
theorem i1308 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 109 ∨ v 24 := h.g9.c1308
theorem i1309 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 110 ∨ v 33 := h.g9.c1309
theorem i1312 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 119 := h.g9.c1312
theorem i1317 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 118 ∨ v 42 := h.g9.c1317
theorem i1318 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 120 ∨ v 60 := h.g9.c1318
theorem i1319 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 188 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 := h.g9.c1319
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 := h.g9.c1321
theorem i1328 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 91 := h.g9.c1328
theorem i1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 98 := h.g9.c1336
theorem i1337 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 93 ∨ v 13 := h.g9.c1337
theorem i1338 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 94 ∨ v 14 := h.g9.c1338
theorem i1342 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 99 ∨ v 61 := h.g9.c1342
theorem i1344 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 := h.g9.c1344
theorem i1351 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 112 := h.g9.c1351
theorem i1354 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 109 ∨ v 25 := h.g9.c1354
theorem i1355 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 110 ∨ v 34 := h.g9.c1355
theorem i1358 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 119 := h.g9.c1358
theorem i1362 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 117 ∨ v 34 := h.g9.c1362
theorem i1363 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 118 ∨ v 43 := h.g9.c1363
theorem i1365 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199 ∨ v 200 := h.g9.c1365
theorem i1367 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 := h.g9.c1367
theorem i1374 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 91 := h.g9.c1374
theorem i1382 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 98 := h.g9.c1382
theorem i1383 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 93 ∨ v 15 := h.g9.c1383
theorem i1384 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 94 ∨ v 16 := h.g9.c1384
theorem i1388 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 99 ∨ v 62 := h.g9.c1388
theorem i1389 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 105 := h.g9.c1389
theorem i1390 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 100 ∨ v 15 := h.g9.c1390
theorem i1391 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 101 ∨ v 16 := h.g9.c1391
theorem i1392 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 102 ∨ v 26 := h.g9.c1392
theorem i1397 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 := h.g9.c1397
theorem i1404 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 119 := h.g9.c1404
theorem i1409 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 118 ∨ v 44 := h.g9.c1409
theorem i1411 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 202 ∨ v 203 ∨ v 204 ∨ v 205 ∨ v 206 ∨ v 207 := h.g9.c1411
theorem i1413 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 := h.g9.c1413
theorem i1420 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 91 := h.g9.c1420
theorem i1428 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 98 := h.g9.c1428
theorem i1429 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 93 ∨ v 17 := h.g9.c1429
theorem i1430 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 94 ∨ v 18 := h.g9.c1430
theorem i1435 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 105 := h.g9.c1435
theorem i1437 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 101 ∨ v 18 := h.g9.c1437
theorem i1438 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 102 ∨ v 27 := h.g10.c1438
theorem i1442 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 112 := h.g10.c1442
theorem i1445 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 109 ∨ v 27 := h.g10.c1445
theorem i1446 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 110 ∨ v 36 := h.g10.c1446
theorem i1447 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 111 ∨ v 45 := h.g10.c1447
theorem i1450 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 := h.g10.c1450
theorem i1468 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 209 ∨ v 210 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214 := h.g10.c1468
theorem i1470 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 := h.g10.c1470
theorem i1477 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 92 := h.g10.c1477
theorem i1485 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 99 := h.g10.c1485
theorem i1486 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 93 ∨ v 1 := h.g10.c1486
theorem i1492 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 106 := h.g10.c1492
theorem i1493 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 100 ∨ v 1 := h.g10.c1493
theorem i1494 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 101 ∨ v 3 := h.g10.c1494
theorem i1495 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 102 ∨ v 19 := h.g10.c1495
theorem i1496 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 103 ∨ v 28 := h.g10.c1496
theorem i1499 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 113 := h.g10.c1499
theorem i1501 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 108 ∨ v 3 := h.g10.c1501
theorem i1502 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 109 ∨ v 19 := h.g10.c1502
theorem i1503 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 110 ∨ v 28 := h.g10.c1503
theorem i1505 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ ¬ v 112 ∨ v 46 := h.g10.c1505
theorem i1506 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 120 := h.g10.c1506
theorem i1510 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ ¬ v 117 ∨ v 28 := h.g10.c1510
theorem i1511 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ ¬ v 118 ∨ v 37 := h.g10.c1511
theorem i1512 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ ¬ v 119 ∨ v 46 := h.g10.c1512
theorem i1513 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221 := h.g10.c1513
theorem i1515 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 := h.g10.c1515
theorem i1522 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 92 := h.g10.c1522
theorem i1530 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 99 := h.g10.c1530
theorem i1531 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 93 ∨ v 2 := h.g10.c1531
theorem i1532 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 94 ∨ v 4 := h.g10.c1532
theorem i1536 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 98 ∨ v 47 := h.g10.c1536
theorem i1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 106 := h.g10.c1537
theorem i1539 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 101 ∨ v 4 := h.g10.c1539
theorem i1540 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 102 ∨ v 20 := h.g10.c1540
theorem i1541 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 103 ∨ v 29 := h.g10.c1541
theorem i1544 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 113 := h.g10.c1544
theorem i1546 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 108 ∨ v 4 := h.g10.c1546
theorem i1547 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 109 ∨ v 20 := h.g10.c1547
theorem i1548 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 110 ∨ v 29 := h.g10.c1548
theorem i1551 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 120 := h.g10.c1551
theorem i1555 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 117 ∨ v 29 := h.g10.c1555
theorem i1556 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 118 ∨ v 38 := h.g10.c1556
theorem i1557 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 119 ∨ v 47 := h.g10.c1557
theorem i1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 223 ∨ v 224 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 := h.g10.c1558
theorem i1560 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 := h.g10.c1560
theorem i1567 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 92 := h.g10.c1567
theorem i1575 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 99 := h.g10.c1575
theorem i1576 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 93 ∨ v 5 := h.g10.c1576
theorem i1577 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 94 ∨ v 6 := h.g10.c1577
theorem i1582 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 106 := h.g10.c1582
theorem i1583 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 100 ∨ v 5 := h.g10.c1583
theorem i1584 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 101 ∨ v 6 := h.g10.c1584
theorem i1585 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 102 ∨ v 21 := h.g10.c1585
theorem i1589 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 113 := h.g10.c1589
theorem i1592 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 109 ∨ v 21 := h.g10.c1592
theorem i1593 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 110 ∨ v 30 := h.g10.c1593
theorem i1595 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 112 ∨ v 48 := h.g10.c1595
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 120 := h.g10.c1596
theorem i1600 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 117 ∨ v 30 := h.g10.c1600
theorem i1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 118 ∨ v 39 := h.g10.c1601
theorem i1603 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234 ∨ v 235 := h.g10.c1603
theorem i1605 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 := h.g10.c1605
theorem i1612 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 92 := h.g10.c1612
theorem i1620 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 99 := h.g10.c1620
theorem i1621 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 93 ∨ v 7 := h.g10.c1621
theorem i1622 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 94 ∨ v 8 := h.g10.c1622
theorem i1626 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 98 ∨ v 49 := h.g10.c1626
theorem i1627 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 106 := h.g10.c1627
theorem i1628 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 100 ∨ v 7 := h.g10.c1628
theorem i1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 101 ∨ v 8 := h.g10.c1629
theorem i1630 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 102 ∨ v 22 := h.g10.c1630
theorem i1631 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 103 ∨ v 31 := h.g10.c1631
theorem i1633 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 105 ∨ v 49 := h.g10.c1633
theorem i1634 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 113 := h.g10.c1634
theorem i1637 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 109 ∨ v 22 := h.g10.c1637
theorem i1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 110 ∨ v 31 := h.g10.c1638
theorem i1640 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 112 ∨ v 49 := h.g10.c1640
theorem i1641 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 120 := h.g10.c1641
theorem i1645 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 117 ∨ v 31 := h.g10.c1645
theorem i1646 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 118 ∨ v 40 := h.g11.c1646
theorem i1647 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 119 ∨ v 49 := h.g11.c1647
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 237 ∨ v 238 ∨ v 239 ∨ v 240 ∨ v 241 ∨ v 242 := h.g11.c1648
theorem i1650 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 := h.g11.c1650
theorem i1657 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 92 := h.g11.c1657
theorem i1665 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 99 := h.g11.c1665
theorem i1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 93 ∨ v 9 := h.g11.c1666
theorem i1667 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 94 ∨ v 10 := h.g11.c1667
theorem i1671 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 98 ∨ v 50 := h.g11.c1671
theorem i1672 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 106 := h.g11.c1672
theorem i1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 101 ∨ v 10 := h.g11.c1674
theorem i1675 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 102 ∨ v 23 := h.g11.c1675
theorem i1679 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 113 := h.g11.c1679
theorem i1682 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 109 ∨ v 23 := h.g11.c1682
theorem i1683 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 110 ∨ v 32 := h.g11.c1683
theorem i1684 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 111 ∨ v 41 := h.g11.c1684
theorem i1686 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 120 := h.g11.c1686
theorem i1691 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 118 ∨ v 41 := h.g11.c1691
theorem i1692 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 119 ∨ v 50 := h.g11.c1692
theorem i1693 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 244 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249 := h.g11.c1693
theorem i1695 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 := h.g11.c1695
theorem i1702 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 92 := h.g11.c1702
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 := h.g11.c1711
theorem i1718 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 106 := h.g11.c1718
theorem i1720 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 101 ∨ v 12 := h.g11.c1720
theorem i1721 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 102 ∨ v 24 := h.g11.c1721
theorem i1724 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 105 ∨ v 51 := h.g11.c1724
theorem i1725 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 113 := h.g11.c1725
theorem i1728 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 109 ∨ v 24 := h.g11.c1728
theorem i1729 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 110 ∨ v 33 := h.g11.c1729
theorem i1731 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 112 ∨ v 51 := h.g11.c1731
theorem i1732 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 120 := h.g11.c1732
theorem i1737 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 118 ∨ v 42 := h.g11.c1737
theorem i1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254 ∨ v 255 ∨ v 256 := h.g11.c1739
theorem i1741 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 := h.g11.c1741
theorem i1748 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 92 := h.g11.c1748
theorem i1756 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 99 := h.g11.c1756
theorem i1757 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 93 ∨ v 13 := h.g11.c1757
theorem i1758 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 94 ∨ v 14 := h.g11.c1758
theorem i1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 98 ∨ v 52 := h.g11.c1762
theorem i1764 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 := h.g11.c1764
theorem i1771 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 113 := h.g11.c1771
theorem i1773 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 108 ∨ v 14 := h.g11.c1773
theorem i1774 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 109 ∨ v 25 := h.g11.c1774
theorem i1775 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 110 ∨ v 34 := h.g11.c1775
theorem i1776 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 111 ∨ v 43 := h.g11.c1776
theorem i1778 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 120 := h.g11.c1778
theorem i1782 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 117 ∨ v 34 := h.g11.c1782
theorem i1783 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 118 ∨ v 43 := h.g11.c1783
theorem i1785 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 258 ∨ v 259 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 := h.g11.c1785
theorem i1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 := h.g11.c1787
theorem i1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 92 := h.g11.c1794
theorem i1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 99 := h.g11.c1802
theorem i1803 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 93 ∨ v 15 := h.g11.c1803
theorem i1804 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 94 ∨ v 16 := h.g11.c1804
theorem i1808 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 98 ∨ v 53 := h.g11.c1808
theorem i1809 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 106 := h.g11.c1809
theorem i1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 100 ∨ v 15 := h.g11.c1810
theorem i1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 101 ∨ v 16 := h.g11.c1811
theorem i1812 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 102 ∨ v 26 := h.g11.c1812
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 := h.g11.c1817
theorem i1824 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 120 := h.g11.c1824
theorem i1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 117 ∨ v 35 := h.g11.c1828
theorem i1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 118 ∨ v 44 := h.g11.c1829
theorem i1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 119 ∨ v 53 := h.g11.c1830
theorem i1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269 ∨ v 270 := h.g11.c1831
theorem i1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 := h.g11.c1833
theorem i1840 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 92 := h.g11.c1840
theorem i1848 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 99 := h.g11.c1848
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 93 ∨ v 17 := h.g11.c1849
theorem i1854 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 98 ∨ v 54 := h.g11.c1854
theorem i1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 106 := h.g11.c1855
theorem i1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 100 ∨ v 17 := h.g11.c1856
theorem i1857 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 101 ∨ v 18 := h.g11.c1857
theorem i1858 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 102 ∨ v 27 := h.g11.c1858
theorem i1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 105 ∨ v 54 := h.g11.c1861
theorem i1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 113 := h.g11.c1862
theorem i1864 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 108 ∨ v 18 := h.g11.c1864
theorem i1865 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 109 ∨ v 27 := h.g11.c1865
theorem i1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 110 ∨ v 36 := h.g11.c1866
theorem i1868 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 112 ∨ v 54 := h.g12.c1868
theorem i1870 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 := h.g12.c1870
theorem i1877 (v : Nat → Prop) (h : Inputs v) : v 271 ∨ v 66 := h.g12.c1877
theorem i1885 (v : Nat → Prop) (h : Inputs v) : v 272 ∨ v 273 ∨ v 274 ∨ v 275 := h.g12.c1885
theorem i1886 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 271 := h.g12.c1886
theorem i1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 276 ∨ v 2 := h.g12.c1894
theorem i1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 277 ∨ v 5 := h.g12.c1895
theorem i1896 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 278 ∨ v 7 := h.g12.c1896
theorem i1897 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 279 ∨ v 9 := h.g12.c1897
theorem i1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 280 ∨ v 11 := h.g12.c1898
theorem i1899 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 281 ∨ v 13 := h.g12.c1899
theorem i1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 282 ∨ v 15 := h.g12.c1900
theorem i1901 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 283 ∨ v 17 := h.g12.c1901
theorem i1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 66 := h.g12.c1902
theorem i1904 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 67 ∨ v 2 := h.g12.c1904
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 68 ∨ v 5 := h.g12.c1905
theorem i1906 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 69 ∨ v 7 := h.g12.c1906
theorem i1907 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 70 ∨ v 9 := h.g12.c1907
theorem i1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 71 ∨ v 11 := h.g12.c1908
theorem i1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 72 ∨ v 13 := h.g12.c1909
theorem i1910 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 73 ∨ v 15 := h.g12.c1910
theorem i1911 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 74 ∨ v 17 := h.g12.c1911
theorem i1912 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 145 := h.g12.c1912
theorem i1913 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 152 ∨ v 2 := h.g12.c1913
theorem i1914 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 159 ∨ v 5 := h.g12.c1914
theorem i1915 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 166 ∨ v 7 := h.g12.c1915
theorem i1916 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 173 ∨ v 9 := h.g12.c1916
theorem i1917 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 180 ∨ v 11 := h.g12.c1917
theorem i1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 187 ∨ v 13 := h.g12.c1918
theorem i1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 194 ∨ v 15 := h.g12.c1919
theorem i1920 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ ¬ v 201 ∨ v 17 := h.g12.c1920
theorem i1921 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 208 := h.g12.c1921
theorem i1922 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 215 ∨ v 2 := h.g12.c1922
theorem i1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 222 ∨ v 5 := h.g12.c1923
theorem i1924 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 229 ∨ v 7 := h.g12.c1924
theorem i1925 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 236 ∨ v 9 := h.g12.c1925
theorem i1926 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 243 ∨ v 11 := h.g12.c1926
theorem i1927 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 250 ∨ v 13 := h.g12.c1927
theorem i1928 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 257 ∨ v 15 := h.g12.c1928
theorem i1929 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 264 ∨ v 17 := h.g12.c1929
theorem i1930 (v : Nat → Prop) (h : Inputs v) : v 276 ∨ v 67 := h.g12.c1930
theorem i1938 (v : Nat → Prop) (h : Inputs v) : v 284 ∨ v 285 ∨ v 286 ∨ v 287 := h.g12.c1938
theorem i1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 276 := h.g12.c1939
theorem i1947 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 271 ∨ v 3 := h.g12.c1947
theorem i1948 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 277 ∨ v 6 := h.g12.c1948
theorem i1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 278 ∨ v 8 := h.g12.c1949
theorem i1950 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 279 ∨ v 10 := h.g12.c1950
theorem i1951 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 280 ∨ v 12 := h.g12.c1951
theorem i1952 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 281 ∨ v 14 := h.g12.c1952
theorem i1953 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 282 ∨ v 16 := h.g12.c1953
theorem i1954 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 283 ∨ v 18 := h.g12.c1954
theorem i1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 67 := h.g12.c1955
theorem i1957 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 66 ∨ v 3 := h.g12.c1957
theorem i1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 68 ∨ v 6 := h.g12.c1958
theorem i1959 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 69 ∨ v 8 := h.g12.c1959
theorem i1960 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 70 ∨ v 10 := h.g12.c1960
theorem i1961 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 71 ∨ v 12 := h.g12.c1961
theorem i1962 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 72 ∨ v 14 := h.g12.c1962
theorem i1963 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 73 ∨ v 16 := h.g12.c1963
theorem i1964 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 74 ∨ v 18 := h.g12.c1964
theorem i1965 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 152 := h.g12.c1965
theorem i1966 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 145 ∨ v 3 := h.g12.c1966
theorem i1967 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 159 ∨ v 6 := h.g12.c1967
theorem i1968 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 166 ∨ v 8 := h.g12.c1968
theorem i1969 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 173 ∨ v 10 := h.g12.c1969
theorem i1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 180 ∨ v 12 := h.g12.c1970
theorem i1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 187 ∨ v 14 := h.g12.c1971
theorem i1972 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 194 ∨ v 16 := h.g12.c1972
theorem i1973 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 201 ∨ v 18 := h.g12.c1973
theorem i1974 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 215 := h.g12.c1974
theorem i1975 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 208 ∨ v 3 := h.g12.c1975
theorem i1976 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 222 ∨ v 6 := h.g12.c1976
theorem i1977 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 229 ∨ v 8 := h.g12.c1977
theorem i1978 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 236 ∨ v 10 := h.g12.c1978
theorem i1979 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 243 ∨ v 12 := h.g12.c1979
theorem i1980 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 250 ∨ v 14 := h.g12.c1980
theorem i1981 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 257 ∨ v 16 := h.g12.c1981
theorem i1982 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 264 ∨ v 18 := h.g12.c1982
theorem i1983 (v : Nat → Prop) (h : Inputs v) : v 277 ∨ v 68 := h.g12.c1983
theorem i1991 (v : Nat → Prop) (h : Inputs v) : v 288 ∨ v 289 ∨ v 290 ∨ v 291 := h.g12.c1991
theorem i1992 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 277 := h.g13.c1992
theorem i2000 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 271 ∨ v 19 := h.g13.c2000
theorem i2001 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 276 ∨ v 20 := h.g13.c2001
theorem i2002 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 278 ∨ v 22 := h.g13.c2002
theorem i2003 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 279 ∨ v 23 := h.g13.c2003
theorem i2004 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 280 ∨ v 24 := h.g13.c2004
theorem i2005 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 281 ∨ v 25 := h.g13.c2005
theorem i2006 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 282 ∨ v 26 := h.g13.c2006
theorem i2007 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 283 ∨ v 27 := h.g13.c2007
theorem i2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 68 := h.g13.c2008
theorem i2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 66 ∨ v 19 := h.g13.c2010
theorem i2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 67 ∨ v 20 := h.g13.c2011
theorem i2012 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 69 ∨ v 22 := h.g13.c2012
theorem i2013 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 70 ∨ v 23 := h.g13.c2013
theorem i2014 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 71 ∨ v 24 := h.g13.c2014
theorem i2015 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 72 ∨ v 25 := h.g13.c2015
theorem i2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 73 ∨ v 26 := h.g13.c2016
theorem i2017 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 74 ∨ v 27 := h.g13.c2017
theorem i2018 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 159 := h.g13.c2018
theorem i2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 145 ∨ v 19 := h.g13.c2019
theorem i2020 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 152 ∨ v 20 := h.g13.c2020
theorem i2021 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 166 ∨ v 22 := h.g13.c2021
theorem i2022 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 173 ∨ v 23 := h.g13.c2022
theorem i2023 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 180 ∨ v 24 := h.g13.c2023
theorem i2024 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 187 ∨ v 25 := h.g13.c2024
theorem i2025 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 194 ∨ v 26 := h.g13.c2025
theorem i2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 201 ∨ v 27 := h.g13.c2026
theorem i2027 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 222 := h.g13.c2027
theorem i2028 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 208 ∨ v 19 := h.g13.c2028
theorem i2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 215 ∨ v 20 := h.g13.c2029
theorem i2030 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 229 ∨ v 22 := h.g13.c2030
theorem i2031 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 236 ∨ v 23 := h.g13.c2031
theorem i2032 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 243 ∨ v 24 := h.g13.c2032
theorem i2033 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 250 ∨ v 25 := h.g13.c2033
theorem i2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 257 ∨ v 26 := h.g13.c2034
theorem i2035 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 264 ∨ v 27 := h.g13.c2035
theorem i2036 (v : Nat → Prop) (h : Inputs v) : v 278 ∨ v 69 := h.g13.c2036
theorem i2044 (v : Nat → Prop) (h : Inputs v) : v 292 ∨ v 293 ∨ v 294 ∨ v 295 := h.g13.c2044
theorem i2045 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 278 := h.g13.c2045
theorem i2053 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 271 ∨ v 28 := h.g13.c2053
theorem i2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 276 ∨ v 29 := h.g13.c2054
theorem i2055 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 277 ∨ v 30 := h.g13.c2055
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 279 ∨ v 32 := h.g13.c2056
theorem i2057 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 280 ∨ v 33 := h.g13.c2057
theorem i2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 281 ∨ v 34 := h.g13.c2058
theorem i2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 282 ∨ v 35 := h.g13.c2059
theorem i2060 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ ¬ v 283 ∨ v 36 := h.g13.c2060
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 69 := h.g13.c2061
theorem i2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 66 ∨ v 28 := h.g13.c2063
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 67 ∨ v 29 := h.g13.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 68 ∨ v 30 := h.g13.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 70 ∨ v 32 := h.g13.c2066
theorem i2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 71 ∨ v 33 := h.g13.c2067
theorem i2068 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 72 ∨ v 34 := h.g13.c2068
theorem i2069 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 73 ∨ v 35 := h.g13.c2069
theorem i2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 74 ∨ v 36 := h.g13.c2070
theorem i2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 166 := h.g13.c2071
theorem i2072 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 145 ∨ v 28 := h.g13.c2072
theorem i2073 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 152 ∨ v 29 := h.g13.c2073
theorem i2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 159 ∨ v 30 := h.g13.c2074
theorem i2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 173 ∨ v 32 := h.g13.c2075
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 180 ∨ v 33 := h.g13.c2076
theorem i2077 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 187 ∨ v 34 := h.g13.c2077
theorem i2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 194 ∨ v 35 := h.g13.c2078
theorem i2079 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 201 ∨ v 36 := h.g13.c2079
theorem i2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 229 := h.g13.c2080
theorem i2081 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 208 ∨ v 28 := h.g13.c2081
theorem i2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 215 ∨ v 29 := h.g13.c2082
theorem i2083 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 222 ∨ v 30 := h.g13.c2083
theorem i2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 236 ∨ v 32 := h.g13.c2084
theorem i2085 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 243 ∨ v 33 := h.g13.c2085
theorem i2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 250 ∨ v 34 := h.g13.c2086
theorem i2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 257 ∨ v 35 := h.g13.c2087
theorem i2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 264 ∨ v 36 := h.g13.c2088
theorem i2089 (v : Nat → Prop) (h : Inputs v) : v 279 ∨ v 70 := h.g13.c2089
theorem i2097 (v : Nat → Prop) (h : Inputs v) : v 296 ∨ v 297 ∨ v 298 ∨ v 299 := h.g13.c2097
theorem i2098 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 279 := h.g13.c2098
theorem i2106 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 271 ∨ v 37 := h.g13.c2106
theorem i2107 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 276 ∨ v 38 := h.g13.c2107
theorem i2108 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 277 ∨ v 39 := h.g13.c2108
theorem i2109 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 278 ∨ v 40 := h.g14.c2109
theorem i2110 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 280 ∨ v 42 := h.g14.c2110
theorem i2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 281 ∨ v 43 := h.g14.c2111
theorem i2112 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 282 ∨ v 44 := h.g14.c2112
theorem i2113 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 283 ∨ v 45 := h.g14.c2113
theorem i2114 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 70 := h.g14.c2114
theorem i2116 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 66 ∨ v 37 := h.g14.c2116
theorem i2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 67 ∨ v 38 := h.g14.c2117
theorem i2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 68 ∨ v 39 := h.g14.c2118
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 69 ∨ v 40 := h.g14.c2119
theorem i2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 71 ∨ v 42 := h.g14.c2120
theorem i2121 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 72 ∨ v 43 := h.g14.c2121
theorem i2122 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 73 ∨ v 44 := h.g14.c2122
theorem i2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 74 ∨ v 45 := h.g14.c2123
theorem i2124 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 173 := h.g14.c2124
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 145 ∨ v 37 := h.g14.c2125
theorem i2126 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 152 ∨ v 38 := h.g14.c2126
theorem i2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 159 ∨ v 39 := h.g14.c2127
theorem i2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 166 ∨ v 40 := h.g14.c2128
theorem i2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 180 ∨ v 42 := h.g14.c2129
theorem i2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 187 ∨ v 43 := h.g14.c2130
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 194 ∨ v 44 := h.g14.c2131
theorem i2132 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 201 ∨ v 45 := h.g14.c2132
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 236 := h.g14.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 208 ∨ v 37 := h.g14.c2134
theorem i2135 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 215 ∨ v 38 := h.g14.c2135
theorem i2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 222 ∨ v 39 := h.g14.c2136
theorem i2137 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 229 ∨ v 40 := h.g14.c2137
theorem i2138 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 243 ∨ v 42 := h.g14.c2138
theorem i2139 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 250 ∨ v 43 := h.g14.c2139
theorem i2140 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 257 ∨ v 44 := h.g14.c2140
theorem i2141 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 264 ∨ v 45 := h.g14.c2141
theorem i2142 (v : Nat → Prop) (h : Inputs v) : v 280 ∨ v 71 := h.g14.c2142
theorem i2150 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 := h.g14.c2150
theorem i2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 280 := h.g14.c2151
theorem i2159 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 271 ∨ v 1 := h.g14.c2159
theorem i2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 276 ∨ v 2 := h.g14.c2160
theorem i2161 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 277 ∨ v 5 := h.g14.c2161
theorem i2162 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 278 ∨ v 7 := h.g14.c2162
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 279 ∨ v 9 := h.g14.c2163
theorem i2164 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 281 ∨ v 13 := h.g14.c2164
theorem i2165 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 282 ∨ v 15 := h.g14.c2165
theorem i2166 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 283 ∨ v 17 := h.g14.c2166
theorem i2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 71 := h.g14.c2167
theorem i2169 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 66 ∨ v 1 := h.g14.c2169
theorem i2170 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 67 ∨ v 2 := h.g14.c2170
theorem i2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 68 ∨ v 5 := h.g14.c2171
theorem i2172 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 69 ∨ v 7 := h.g14.c2172
theorem i2173 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 70 ∨ v 9 := h.g14.c2173
theorem i2174 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 72 ∨ v 13 := h.g14.c2174
theorem i2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 73 ∨ v 15 := h.g14.c2175
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 74 ∨ v 17 := h.g14.c2176
theorem i2177 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 180 := h.g14.c2177
theorem i2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 145 ∨ v 1 := h.g14.c2178
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 152 ∨ v 2 := h.g14.c2179
theorem i2180 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 159 ∨ v 5 := h.g14.c2180
theorem i2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 166 ∨ v 7 := h.g14.c2181
theorem i2182 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 173 ∨ v 9 := h.g14.c2182
theorem i2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 187 ∨ v 13 := h.g14.c2183
theorem i2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 194 ∨ v 15 := h.g14.c2184
theorem i2185 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 201 ∨ v 17 := h.g14.c2185
theorem i2186 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 243 := h.g14.c2186
theorem i2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 208 ∨ v 1 := h.g14.c2187
theorem i2188 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 215 ∨ v 2 := h.g14.c2188
theorem i2189 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 222 ∨ v 5 := h.g14.c2189
theorem i2190 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 229 ∨ v 7 := h.g14.c2190
theorem i2191 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 236 ∨ v 9 := h.g14.c2191
theorem i2192 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 250 ∨ v 13 := h.g14.c2192
theorem i2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 257 ∨ v 15 := h.g14.c2193
theorem i2194 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 264 ∨ v 17 := h.g14.c2194
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 304 ∨ v 305 ∨ v 306 ∨ v 307 := h.g14.c2195
theorem i2196 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 280 := h.g14.c2196
theorem i2204 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 271 ∨ v 3 := h.g14.c2204
theorem i2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 276 ∨ v 4 := h.g14.c2205
theorem i2206 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 277 ∨ v 6 := h.g14.c2206
theorem i2207 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 278 ∨ v 8 := h.g14.c2207
theorem i2208 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 279 ∨ v 10 := h.g14.c2208
theorem i2209 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 281 ∨ v 14 := h.g14.c2209
theorem i2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 282 ∨ v 16 := h.g14.c2210
theorem i2211 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 283 ∨ v 18 := h.g14.c2211
theorem i2212 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 71 := h.g15.c2212
theorem i2214 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 66 ∨ v 3 := h.g15.c2214
theorem i2215 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 67 ∨ v 4 := h.g15.c2215
theorem i2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 68 ∨ v 6 := h.g15.c2216
theorem i2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 69 ∨ v 8 := h.g15.c2217
theorem i2218 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 70 ∨ v 10 := h.g15.c2218
theorem i2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 72 ∨ v 14 := h.g15.c2219
theorem i2220 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 73 ∨ v 16 := h.g15.c2220
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 74 ∨ v 18 := h.g15.c2221
theorem i2222 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 180 := h.g15.c2222
theorem i2223 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 145 ∨ v 3 := h.g15.c2223
theorem i2224 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 152 ∨ v 4 := h.g15.c2224
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 159 ∨ v 6 := h.g15.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 166 ∨ v 8 := h.g15.c2226
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 173 ∨ v 10 := h.g15.c2227
theorem i2228 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 187 ∨ v 14 := h.g15.c2228
theorem i2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 194 ∨ v 16 := h.g15.c2229
theorem i2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 201 ∨ v 18 := h.g15.c2230
theorem i2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 243 := h.g15.c2231
theorem i2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 208 ∨ v 3 := h.g15.c2232
theorem i2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 215 ∨ v 4 := h.g15.c2233
theorem i2234 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 222 ∨ v 6 := h.g15.c2234
theorem i2235 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 229 ∨ v 8 := h.g15.c2235
theorem i2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 236 ∨ v 10 := h.g15.c2236
theorem i2237 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 250 ∨ v 14 := h.g15.c2237
theorem i2238 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 257 ∨ v 16 := h.g15.c2238
theorem i2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 264 ∨ v 18 := h.g15.c2239
theorem i2240 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ v 308 ∨ v 309 ∨ v 310 ∨ v 311 := h.g15.c2240
theorem i2241 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 280 := h.g15.c2241
theorem i2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 271 ∨ v 19 := h.g15.c2249
theorem i2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 276 ∨ v 20 := h.g15.c2250
theorem i2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 277 ∨ v 21 := h.g15.c2251
theorem i2252 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 278 ∨ v 22 := h.g15.c2252
theorem i2253 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 279 ∨ v 23 := h.g15.c2253
theorem i2254 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 281 ∨ v 25 := h.g15.c2254
theorem i2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 282 ∨ v 26 := h.g15.c2255
theorem i2256 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 283 ∨ v 27 := h.g15.c2256
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 71 := h.g15.c2257
theorem i2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 66 ∨ v 19 := h.g15.c2259
theorem i2260 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 67 ∨ v 20 := h.g15.c2260
theorem i2261 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 68 ∨ v 21 := h.g15.c2261
theorem i2262 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 69 ∨ v 22 := h.g15.c2262
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 70 ∨ v 23 := h.g15.c2263
theorem i2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 72 ∨ v 25 := h.g15.c2264
theorem i2265 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 73 ∨ v 26 := h.g15.c2265
theorem i2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 74 ∨ v 27 := h.g15.c2266
theorem i2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 180 := h.g15.c2267
theorem i2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 145 ∨ v 19 := h.g15.c2268
theorem i2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 152 ∨ v 20 := h.g15.c2269
theorem i2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 159 ∨ v 21 := h.g15.c2270
theorem i2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 166 ∨ v 22 := h.g15.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 173 ∨ v 23 := h.g15.c2272
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 187 ∨ v 25 := h.g15.c2273
theorem i2274 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 194 ∨ v 26 := h.g15.c2274
theorem i2275 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 201 ∨ v 27 := h.g15.c2275
theorem i2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 243 := h.g15.c2276
theorem i2277 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 208 ∨ v 19 := h.g15.c2277
theorem i2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 215 ∨ v 20 := h.g15.c2278
theorem i2279 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 222 ∨ v 21 := h.g15.c2279
theorem i2280 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 229 ∨ v 22 := h.g15.c2280
theorem i2281 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 236 ∨ v 23 := h.g15.c2281
theorem i2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 250 ∨ v 25 := h.g15.c2282
theorem i2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 257 ∨ v 26 := h.g15.c2283
theorem i2284 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 264 ∨ v 27 := h.g15.c2284
theorem i2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ v 312 ∨ v 313 ∨ v 314 ∨ v 315 := h.g15.c2285
theorem i2286 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 280 := h.g15.c2286
theorem i2294 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 271 ∨ v 28 := h.g15.c2294
theorem i2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 276 ∨ v 29 := h.g15.c2295
theorem i2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 278 ∨ v 31 := h.g15.c2297
theorem i2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 66 ∨ v 28 := h.g15.c2304
theorem i2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 67 ∨ v 29 := h.g15.c2305
theorem i2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 69 ∨ v 31 := h.g15.c2307
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 70 ∨ v 32 := h.g15.c2308
theorem i2313 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 145 ∨ v 28 := h.g15.c2313
theorem i2314 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 152 ∨ v 29 := h.g15.c2314
theorem i2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ ¬ v 166 ∨ v 31 := h.g15.c2316
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 243 := h.g15.c2321
theorem i2322 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 208 ∨ v 28 := h.g15.c2322
theorem i2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 222 ∨ v 30 := h.g15.c2324
theorem i2325 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 229 ∨ v 31 := h.g15.c2325
theorem i2328 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 257 ∨ v 35 := h.g16.c2328
theorem i2375 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 := h.g16.c2375
theorem i2376 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 280 := h.g16.c2376
theorem i2384 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 271 ∨ v 46 := h.g16.c2384
theorem i2385 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 276 ∨ v 47 := h.g16.c2385
theorem i2386 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 277 ∨ v 48 := h.g16.c2386
theorem i2387 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 278 ∨ v 49 := h.g16.c2387
theorem i2388 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 279 ∨ v 50 := h.g16.c2388
theorem i2389 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 281 ∨ v 52 := h.g16.c2389
theorem i2391 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 283 ∨ v 54 := h.g16.c2391
theorem i2392 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 71 := h.g16.c2392
theorem i2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 66 ∨ v 46 := h.g16.c2394
theorem i2395 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 67 ∨ v 47 := h.g16.c2395
theorem i2396 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 68 ∨ v 48 := h.g16.c2396
theorem i2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 69 ∨ v 49 := h.g16.c2397
theorem i2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 70 ∨ v 50 := h.g16.c2398
theorem i2401 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 74 ∨ v 54 := h.g16.c2401
theorem i2403 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 := h.g16.c2403
theorem i2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 243 := h.g16.c2412
theorem i2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 215 ∨ v 47 := h.g16.c2414
theorem i2415 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 222 ∨ v 48 := h.g16.c2415
theorem i2417 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 236 ∨ v 50 := h.g16.c2417
theorem i2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 250 ∨ v 52 := h.g16.c2418
theorem i2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 257 ∨ v 53 := h.g16.c2419
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 264 ∨ v 54 := h.g16.c2420
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ v 324 ∨ v 325 ∨ v 326 ∨ v 327 := h.g16.c2421
theorem i2422 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 280 := h.g16.c2422
theorem i2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 271 ∨ v 55 := h.g16.c2430
theorem i2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 276 ∨ v 56 := h.g16.c2431
theorem i2432 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 277 ∨ v 57 := h.g16.c2432
theorem i2433 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 278 ∨ v 58 := h.g16.c2433
theorem i2434 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 279 ∨ v 59 := h.g16.c2434
theorem i2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 281 ∨ v 61 := h.g16.c2435
theorem i2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 282 ∨ v 62 := h.g16.c2436
theorem i2437 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 283 ∨ v 63 := h.g16.c2437
theorem i2438 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 71 := h.g16.c2438
theorem i2440 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 66 ∨ v 55 := h.g16.c2440
theorem i2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 67 ∨ v 56 := h.g16.c2441
theorem i2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 68 ∨ v 57 := h.g16.c2442
theorem i2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 69 ∨ v 58 := h.g16.c2443
theorem i2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 70 ∨ v 59 := h.g16.c2444
theorem i2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 72 ∨ v 61 := h.g16.c2445
theorem i2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 73 ∨ v 62 := h.g16.c2446
theorem i2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 74 ∨ v 63 := h.g16.c2447
theorem i2448 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 180 := h.g16.c2448
theorem i2450 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 152 ∨ v 56 := h.g16.c2450
theorem i2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 159 ∨ v 57 := h.g16.c2451
theorem i2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 166 ∨ v 58 := h.g16.c2452
theorem i2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 173 ∨ v 59 := h.g16.c2453
theorem i2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 187 ∨ v 61 := h.g16.c2454
theorem i2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 201 ∨ v 63 := h.g16.c2456
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 := h.g16.c2458
theorem i2467 (v : Nat → Prop) (h : Inputs v) : v 281 ∨ v 72 := h.g16.c2467
theorem i2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ v 328 ∨ v 329 ∨ v 330 ∨ v 331 := h.g16.c2475
theorem i2476 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 281 := h.g16.c2476
theorem i2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 271 ∨ v 1 := h.g16.c2484
theorem i2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 276 ∨ v 2 := h.g16.c2485
theorem i2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 277 ∨ v 5 := h.g16.c2486
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 278 ∨ v 7 := h.g16.c2487
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 279 ∨ v 9 := h.g16.c2488
theorem i2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 280 ∨ v 11 := h.g16.c2489
theorem i2490 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 282 ∨ v 15 := h.g16.c2490
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 283 ∨ v 17 := h.g16.c2491
theorem i2492 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 72 := h.g16.c2492
theorem i2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 66 ∨ v 1 := h.g16.c2494
theorem i2495 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 67 ∨ v 2 := h.g16.c2495
theorem i2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 68 ∨ v 5 := h.g16.c2496
theorem i2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 69 ∨ v 7 := h.g16.c2497
theorem i2498 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 70 ∨ v 9 := h.g16.c2498
theorem i2499 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 71 ∨ v 11 := h.g16.c2499
theorem i2500 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 73 ∨ v 15 := h.g16.c2500
theorem i2501 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 74 ∨ v 17 := h.g16.c2501
theorem i2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 187 := h.g16.c2502
theorem i2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 145 ∨ v 1 := h.g16.c2503
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 152 ∨ v 2 := h.g16.c2504
theorem i2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 159 ∨ v 5 := h.g16.c2505
theorem i2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 166 ∨ v 7 := h.g16.c2506
theorem i2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 173 ∨ v 9 := h.g16.c2507
theorem i2508 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 180 ∨ v 11 := h.g16.c2508
theorem i2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 194 ∨ v 15 := h.g16.c2509
theorem i2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 201 ∨ v 17 := h.g17.c2510
theorem i2511 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 250 := h.g17.c2511
theorem i2512 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 208 ∨ v 1 := h.g17.c2512
theorem i2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 215 ∨ v 2 := h.g17.c2513
theorem i2514 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 222 ∨ v 5 := h.g17.c2514
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 229 ∨ v 7 := h.g17.c2515
theorem i2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 236 ∨ v 9 := h.g17.c2516
theorem i2517 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 243 ∨ v 11 := h.g17.c2517
theorem i2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 257 ∨ v 15 := h.g17.c2518
theorem i2519 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 264 ∨ v 17 := h.g17.c2519
theorem i2520 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ v 332 ∨ v 333 ∨ v 334 ∨ v 335 := h.g17.c2520
theorem i2521 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 281 := h.g17.c2521
theorem i2529 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 271 ∨ v 3 := h.g17.c2529
theorem i2530 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 276 ∨ v 4 := h.g17.c2530
theorem i2531 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 277 ∨ v 6 := h.g17.c2531
theorem i2532 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 278 ∨ v 8 := h.g17.c2532
theorem i2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 279 ∨ v 10 := h.g17.c2533
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 280 ∨ v 12 := h.g17.c2534
theorem i2535 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 282 ∨ v 16 := h.g17.c2535
theorem i2536 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 283 ∨ v 18 := h.g17.c2536
theorem i2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 72 := h.g17.c2537
theorem i2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 66 ∨ v 3 := h.g17.c2539
theorem i2540 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 67 ∨ v 4 := h.g17.c2540
theorem i2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 68 ∨ v 6 := h.g17.c2541
theorem i2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 69 ∨ v 8 := h.g17.c2542
theorem i2543 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 70 ∨ v 10 := h.g17.c2543
theorem i2544 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 71 ∨ v 12 := h.g17.c2544
theorem i2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 73 ∨ v 16 := h.g17.c2545
theorem i2546 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ ¬ v 74 ∨ v 18 := h.g17.c2546
theorem i2547 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 187 := h.g17.c2547
theorem i2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 145 ∨ v 3 := h.g17.c2548
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 152 ∨ v 4 := h.g17.c2549
theorem i2550 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 159 ∨ v 6 := h.g17.c2550
theorem i2551 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 166 ∨ v 8 := h.g17.c2551
theorem i2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 173 ∨ v 10 := h.g17.c2552
theorem i2553 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 180 ∨ v 12 := h.g17.c2553
theorem i2554 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 194 ∨ v 16 := h.g17.c2554
theorem i2555 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ ¬ v 201 ∨ v 18 := h.g17.c2555
theorem i2556 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 250 := h.g17.c2556
theorem i2557 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 208 ∨ v 3 := h.g17.c2557
theorem i2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 215 ∨ v 4 := h.g17.c2558
theorem i2559 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 222 ∨ v 6 := h.g17.c2559
theorem i2560 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 229 ∨ v 8 := h.g17.c2560
theorem i2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 236 ∨ v 10 := h.g17.c2561
theorem i2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 243 ∨ v 12 := h.g17.c2562
theorem i2563 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 257 ∨ v 16 := h.g17.c2563
theorem i2564 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 264 ∨ v 18 := h.g17.c2564
theorem i2565 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339 := h.g17.c2565
theorem i2566 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 281 := h.g17.c2566
theorem i2574 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 271 ∨ v 19 := h.g17.c2574
theorem i2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 276 ∨ v 20 := h.g17.c2575
theorem i2576 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 277 ∨ v 21 := h.g17.c2576
theorem i2577 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 278 ∨ v 22 := h.g17.c2577
theorem i2578 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 279 ∨ v 23 := h.g17.c2578
theorem i2579 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 280 ∨ v 24 := h.g17.c2579
theorem i2580 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 282 ∨ v 26 := h.g17.c2580
theorem i2581 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 283 ∨ v 27 := h.g17.c2581
theorem i2582 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 72 := h.g17.c2582
theorem i2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 66 ∨ v 19 := h.g17.c2584
theorem i2585 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 67 ∨ v 20 := h.g17.c2585
theorem i2586 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 68 ∨ v 21 := h.g17.c2586
theorem i2587 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 69 ∨ v 22 := h.g17.c2587
theorem i2588 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 70 ∨ v 23 := h.g17.c2588
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 71 ∨ v 24 := h.g17.c2589
theorem i2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 73 ∨ v 26 := h.g17.c2590
theorem i2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 74 ∨ v 27 := h.g17.c2591
theorem i2592 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 187 := h.g17.c2592
theorem i2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 145 ∨ v 19 := h.g17.c2593
theorem i2594 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 152 ∨ v 20 := h.g17.c2594
theorem i2595 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 159 ∨ v 21 := h.g17.c2595
theorem i2596 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 166 ∨ v 22 := h.g17.c2596
theorem i2597 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 173 ∨ v 23 := h.g17.c2597
theorem i2598 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 180 ∨ v 24 := h.g17.c2598
theorem i2599 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 194 ∨ v 26 := h.g17.c2599
theorem i2600 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 201 ∨ v 27 := h.g17.c2600
theorem i2601 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 250 := h.g17.c2601
theorem i2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 208 ∨ v 19 := h.g17.c2602
theorem i2603 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 215 ∨ v 20 := h.g17.c2603
theorem i2604 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 222 ∨ v 21 := h.g17.c2604
theorem i2605 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 229 ∨ v 22 := h.g17.c2605
theorem i2606 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 236 ∨ v 23 := h.g18.c2606
theorem i2607 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 243 ∨ v 24 := h.g18.c2607
theorem i2608 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 257 ∨ v 26 := h.g18.c2608
theorem i2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 264 ∨ v 27 := h.g18.c2609
theorem i2610 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 := h.g18.c2610
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 281 := h.g18.c2611
theorem i2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 271 ∨ v 28 := h.g18.c2619
theorem i2620 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 276 ∨ v 29 := h.g18.c2620
theorem i2621 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 277 ∨ v 30 := h.g18.c2621
theorem i2622 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 278 ∨ v 31 := h.g18.c2622
theorem i2623 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 279 ∨ v 32 := h.g18.c2623
theorem i2624 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 280 ∨ v 33 := h.g18.c2624
theorem i2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 282 ∨ v 35 := h.g18.c2625
theorem i2626 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 283 ∨ v 36 := h.g18.c2626
theorem i2627 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 72 := h.g18.c2627
theorem i2629 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 66 ∨ v 28 := h.g18.c2629
theorem i2630 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 67 ∨ v 29 := h.g18.c2630
theorem i2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 68 ∨ v 30 := h.g18.c2631
theorem i2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 69 ∨ v 31 := h.g18.c2632
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 70 ∨ v 32 := h.g18.c2633
theorem i2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 71 ∨ v 33 := h.g18.c2634
theorem i2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 73 ∨ v 35 := h.g18.c2635
theorem i2636 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 74 ∨ v 36 := h.g18.c2636
theorem i2637 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 187 := h.g18.c2637
theorem i2638 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 145 ∨ v 28 := h.g18.c2638
theorem i2639 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 152 ∨ v 29 := h.g18.c2639
theorem i2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 159 ∨ v 30 := h.g18.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 166 ∨ v 31 := h.g18.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 173 ∨ v 32 := h.g18.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 180 ∨ v 33 := h.g18.c2643
theorem i2644 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 194 ∨ v 35 := h.g18.c2644
theorem i2645 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 201 ∨ v 36 := h.g18.c2645
theorem i2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 250 := h.g18.c2646
theorem i2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 208 ∨ v 28 := h.g18.c2647
theorem i2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 215 ∨ v 29 := h.g18.c2648
theorem i2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 222 ∨ v 30 := h.g18.c2649
theorem i2650 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 229 ∨ v 31 := h.g18.c2650
theorem i2651 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 236 ∨ v 32 := h.g18.c2651
theorem i2652 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 243 ∨ v 33 := h.g18.c2652
theorem i2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 257 ∨ v 35 := h.g18.c2653
theorem i2654 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 264 ∨ v 36 := h.g18.c2654
theorem i2655 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 344 ∨ v 345 ∨ v 346 ∨ v 347 := h.g18.c2655
theorem i2656 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 281 := h.g18.c2656
theorem i2664 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 271 ∨ v 37 := h.g18.c2664
theorem i2665 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 276 ∨ v 38 := h.g18.c2665
theorem i2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 277 ∨ v 39 := h.g18.c2666
theorem i2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 279 ∨ v 41 := h.g18.c2668
theorem i2669 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 280 ∨ v 42 := h.g18.c2669
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 283 ∨ v 45 := h.g18.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 72 := h.g18.c2672
theorem i2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 66 ∨ v 37 := h.g18.c2674
theorem i2675 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 67 ∨ v 38 := h.g18.c2675
theorem i2676 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 68 ∨ v 39 := h.g18.c2676
theorem i2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 69 ∨ v 40 := h.g18.c2677
theorem i2678 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 70 ∨ v 41 := h.g18.c2678
theorem i2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 71 ∨ v 42 := h.g18.c2679
theorem i2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 73 ∨ v 44 := h.g18.c2680
theorem i2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ ¬ v 74 ∨ v 45 := h.g18.c2681
theorem i2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 187 := h.g18.c2682
theorem i2683 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 145 ∨ v 37 := h.g18.c2683
theorem i2684 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 152 ∨ v 38 := h.g18.c2684
theorem i2685 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 159 ∨ v 39 := h.g18.c2685
theorem i2686 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 166 ∨ v 40 := h.g18.c2686
theorem i2687 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 173 ∨ v 41 := h.g18.c2687
theorem i2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 180 ∨ v 42 := h.g18.c2688
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 201 ∨ v 45 := h.g18.c2690
theorem i2691 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 250 := h.g18.c2691
theorem i2692 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 208 ∨ v 37 := h.g18.c2692
theorem i2693 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 215 ∨ v 38 := h.g18.c2693
theorem i2694 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 222 ∨ v 39 := h.g18.c2694
theorem i2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 229 ∨ v 40 := h.g18.c2695
theorem i2696 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 236 ∨ v 41 := h.g18.c2696
theorem i2697 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 243 ∨ v 42 := h.g18.c2697
theorem i2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 264 ∨ v 45 := h.g18.c2699
theorem i2700 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 348 ∨ v 349 ∨ v 350 ∨ v 351 := h.g18.c2700
theorem i2701 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 281 := h.g18.c2701
theorem i2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 271 ∨ v 46 := h.g18.c2709
theorem i2710 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 276 ∨ v 47 := h.g18.c2710
theorem i2711 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 277 ∨ v 48 := h.g18.c2711
theorem i2712 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 278 ∨ v 49 := h.g18.c2712
theorem i2713 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 279 ∨ v 50 := h.g19.c2713
theorem i2714 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 280 ∨ v 51 := h.g19.c2714
theorem i2716 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 283 ∨ v 54 := h.g19.c2716
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 72 := h.g19.c2717
theorem i2719 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 66 ∨ v 46 := h.g19.c2719
theorem i2720 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 67 ∨ v 47 := h.g19.c2720
theorem i2721 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 68 ∨ v 48 := h.g19.c2721
theorem i2722 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 69 ∨ v 49 := h.g19.c2722
theorem i2723 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 70 ∨ v 50 := h.g19.c2723
theorem i2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 71 ∨ v 51 := h.g19.c2724
theorem i2725 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 73 ∨ v 53 := h.g19.c2725
theorem i2726 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 74 ∨ v 54 := h.g19.c2726
theorem i2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 := h.g19.c2728
theorem i2737 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 250 := h.g19.c2737
theorem i2738 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 208 ∨ v 46 := h.g19.c2738
theorem i2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 229 ∨ v 49 := h.g19.c2741
theorem i2744 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 257 ∨ v 53 := h.g19.c2744
theorem i2745 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 264 ∨ v 54 := h.g19.c2745
theorem i2746 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 352 ∨ v 353 ∨ v 354 ∨ v 355 := h.g19.c2746
theorem i2747 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 281 := h.g19.c2747
theorem i2755 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 271 ∨ v 55 := h.g19.c2755
theorem i2756 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 276 ∨ v 56 := h.g19.c2756
theorem i2757 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 277 ∨ v 57 := h.g19.c2757
theorem i2758 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 278 ∨ v 58 := h.g19.c2758
theorem i2759 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 279 ∨ v 59 := h.g19.c2759
theorem i2760 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 280 ∨ v 60 := h.g19.c2760
theorem i2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 282 ∨ v 62 := h.g19.c2761
theorem i2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 283 ∨ v 63 := h.g19.c2762
theorem i2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 72 := h.g19.c2763
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 66 ∨ v 55 := h.g19.c2765
theorem i2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 67 ∨ v 56 := h.g19.c2766
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 69 ∨ v 58 := h.g19.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 70 ∨ v 59 := h.g19.c2769
theorem i2770 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 71 ∨ v 60 := h.g19.c2770
theorem i2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 74 ∨ v 63 := h.g19.c2772
theorem i2773 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 187 := h.g19.c2773
theorem i2777 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 166 ∨ v 58 := h.g19.c2777
theorem i2779 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 180 ∨ v 60 := h.g19.c2779
theorem i2781 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 201 ∨ v 63 := h.g19.c2781
theorem i2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 := h.g19.c2783
theorem i2792 (v : Nat → Prop) (h : Inputs v) : v 282 ∨ v 73 := h.g19.c2792
theorem i2800 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 := h.g19.c2800
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 282 := h.g19.c2801
theorem i2809 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 271 ∨ v 1 := h.g19.c2809
theorem i2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 276 ∨ v 2 := h.g19.c2810
theorem i2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 277 ∨ v 5 := h.g19.c2811
theorem i2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 278 ∨ v 7 := h.g19.c2812
theorem i2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 279 ∨ v 9 := h.g19.c2813
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 280 ∨ v 11 := h.g19.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 281 ∨ v 13 := h.g19.c2815
theorem i2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 283 ∨ v 17 := h.g19.c2816
theorem i2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 73 := h.g19.c2817
theorem i2819 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 66 ∨ v 1 := h.g19.c2819
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 67 ∨ v 2 := h.g19.c2820
theorem i2821 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 68 ∨ v 5 := h.g19.c2821
theorem i2822 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 69 ∨ v 7 := h.g19.c2822
theorem i2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 70 ∨ v 9 := h.g19.c2823
theorem i2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 71 ∨ v 11 := h.g19.c2824
theorem i2825 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 72 ∨ v 13 := h.g19.c2825
theorem i2826 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 74 ∨ v 17 := h.g19.c2826
theorem i2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 194 := h.g19.c2827
theorem i2828 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 145 ∨ v 1 := h.g19.c2828
theorem i2829 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 152 ∨ v 2 := h.g19.c2829
theorem i2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 159 ∨ v 5 := h.g19.c2830
theorem i2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 166 ∨ v 7 := h.g19.c2831
theorem i2832 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 173 ∨ v 9 := h.g19.c2832
theorem i2833 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 180 ∨ v 11 := h.g19.c2833
theorem i2834 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 187 ∨ v 13 := h.g19.c2834
theorem i2835 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 201 ∨ v 17 := h.g19.c2835
theorem i2836 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 257 := h.g19.c2836
theorem i2837 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 208 ∨ v 1 := h.g19.c2837
theorem i2838 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 215 ∨ v 2 := h.g19.c2838
theorem i2839 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 222 ∨ v 5 := h.g19.c2839
theorem i2840 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 229 ∨ v 7 := h.g19.c2840
theorem i2841 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 236 ∨ v 9 := h.g19.c2841
theorem i2842 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 243 ∨ v 11 := h.g19.c2842
theorem i2843 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 250 ∨ v 13 := h.g19.c2843
theorem i2844 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 264 ∨ v 17 := h.g19.c2844
theorem i2845 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 := h.g19.c2845
theorem i2846 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 282 := h.g19.c2846
theorem i2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 271 ∨ v 3 := h.g20.c2854
theorem i2855 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 276 ∨ v 4 := h.g20.c2855
theorem i2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 277 ∨ v 6 := h.g20.c2856
theorem i2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 278 ∨ v 8 := h.g20.c2857
theorem i2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 279 ∨ v 10 := h.g20.c2858
theorem i2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 280 ∨ v 12 := h.g20.c2859
theorem i2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 281 ∨ v 14 := h.g20.c2860
theorem i2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 283 ∨ v 18 := h.g20.c2861
theorem i2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 73 := h.g20.c2862
theorem i2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 66 ∨ v 3 := h.g20.c2864
theorem i2865 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 67 ∨ v 4 := h.g20.c2865
theorem i2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 68 ∨ v 6 := h.g20.c2866
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 69 ∨ v 8 := h.g20.c2867
theorem i2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 70 ∨ v 10 := h.g20.c2868
theorem i2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 71 ∨ v 12 := h.g20.c2869
theorem i2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 72 ∨ v 14 := h.g20.c2870
theorem i2871 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 74 ∨ v 18 := h.g20.c2871
theorem i2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 194 := h.g20.c2872
theorem i2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 145 ∨ v 3 := h.g20.c2873
theorem i2874 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 152 ∨ v 4 := h.g20.c2874
theorem i2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 159 ∨ v 6 := h.g20.c2875
theorem i2876 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 166 ∨ v 8 := h.g20.c2876
theorem i2877 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 173 ∨ v 10 := h.g20.c2877
theorem i2878 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 180 ∨ v 12 := h.g20.c2878
theorem i2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 187 ∨ v 14 := h.g20.c2879
theorem i2880 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 201 ∨ v 18 := h.g20.c2880
theorem i2881 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 257 := h.g20.c2881
theorem i2882 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 208 ∨ v 3 := h.g20.c2882
theorem i2883 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 215 ∨ v 4 := h.g20.c2883
theorem i2884 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 222 ∨ v 6 := h.g20.c2884
theorem i2885 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 229 ∨ v 8 := h.g20.c2885
theorem i2886 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 236 ∨ v 10 := h.g20.c2886
theorem i2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 243 ∨ v 12 := h.g20.c2887
theorem i2888 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 250 ∨ v 14 := h.g20.c2888
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 264 ∨ v 18 := h.g20.c2889
theorem i2890 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ v 364 ∨ v 365 ∨ v 366 ∨ v 367 := h.g20.c2890
theorem i2891 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 282 := h.g20.c2891
theorem i2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 271 ∨ v 19 := h.g20.c2899
theorem i2900 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 276 ∨ v 20 := h.g20.c2900
theorem i2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 277 ∨ v 21 := h.g20.c2901
theorem i2902 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 278 ∨ v 22 := h.g20.c2902
theorem i2903 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 279 ∨ v 23 := h.g20.c2903
theorem i2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 280 ∨ v 24 := h.g20.c2904
theorem i2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 281 ∨ v 25 := h.g20.c2905
theorem i2906 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ ¬ v 283 ∨ v 27 := h.g20.c2906
theorem i2907 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 73 := h.g20.c2907
theorem i2909 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 66 ∨ v 19 := h.g20.c2909
theorem i2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 67 ∨ v 20 := h.g20.c2910
theorem i2911 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 68 ∨ v 21 := h.g20.c2911
theorem i2912 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 69 ∨ v 22 := h.g20.c2912
theorem i2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 70 ∨ v 23 := h.g20.c2913
theorem i2914 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 71 ∨ v 24 := h.g20.c2914
theorem i2915 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 72 ∨ v 25 := h.g20.c2915
theorem i2916 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 74 ∨ v 27 := h.g20.c2916
theorem i2917 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 194 := h.g20.c2917
theorem i2918 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 145 ∨ v 19 := h.g20.c2918
theorem i2919 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 152 ∨ v 20 := h.g20.c2919
theorem i2920 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 159 ∨ v 21 := h.g20.c2920
theorem i2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 166 ∨ v 22 := h.g20.c2921
theorem i2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 173 ∨ v 23 := h.g20.c2922
theorem i2923 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 180 ∨ v 24 := h.g20.c2923
theorem i2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 187 ∨ v 25 := h.g20.c2924
theorem i2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 201 ∨ v 27 := h.g20.c2925
theorem i2926 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 257 := h.g20.c2926
theorem i2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 208 ∨ v 19 := h.g20.c2927
theorem i2928 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 215 ∨ v 20 := h.g20.c2928
theorem i2929 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 222 ∨ v 21 := h.g20.c2929
theorem i2930 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 229 ∨ v 22 := h.g20.c2930
theorem i2931 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 236 ∨ v 23 := h.g20.c2931
theorem i2932 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 243 ∨ v 24 := h.g20.c2932
theorem i2933 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 250 ∨ v 25 := h.g20.c2933
theorem i2934 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 264 ∨ v 27 := h.g20.c2934
theorem i2935 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ v 368 ∨ v 369 ∨ v 370 ∨ v 371 := h.g20.c2935
theorem i2936 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 282 := h.g20.c2936
theorem i2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 271 ∨ v 28 := h.g20.c2944
theorem i2945 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 276 ∨ v 29 := h.g20.c2945
theorem i2946 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 277 ∨ v 30 := h.g20.c2946
theorem i2947 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 278 ∨ v 31 := h.g20.c2947
theorem i2948 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 279 ∨ v 32 := h.g20.c2948
theorem i2949 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 280 ∨ v 33 := h.g20.c2949
theorem i2950 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 281 ∨ v 34 := h.g21.c2950
theorem i2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 283 ∨ v 36 := h.g21.c2951
theorem i2952 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 73 := h.g21.c2952
theorem i2954 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 66 ∨ v 28 := h.g21.c2954
theorem i2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 67 ∨ v 29 := h.g21.c2955
theorem i2956 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 68 ∨ v 30 := h.g21.c2956
theorem i2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 69 ∨ v 31 := h.g21.c2957
theorem i2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 70 ∨ v 32 := h.g21.c2958
theorem i2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 71 ∨ v 33 := h.g21.c2959
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 72 ∨ v 34 := h.g21.c2960
theorem i2961 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 74 ∨ v 36 := h.g21.c2961
theorem i2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 194 := h.g21.c2962
theorem i2963 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 145 ∨ v 28 := h.g21.c2963
theorem i2964 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 152 ∨ v 29 := h.g21.c2964
theorem i2965 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 159 ∨ v 30 := h.g21.c2965
theorem i2966 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 166 ∨ v 31 := h.g21.c2966
theorem i2967 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 173 ∨ v 32 := h.g21.c2967
theorem i2968 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 180 ∨ v 33 := h.g21.c2968
theorem i2969 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 187 ∨ v 34 := h.g21.c2969
theorem i2970 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ ¬ v 201 ∨ v 36 := h.g21.c2970
theorem i2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 257 := h.g21.c2971
theorem i2972 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 208 ∨ v 28 := h.g21.c2972
theorem i2973 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 215 ∨ v 29 := h.g21.c2973
theorem i2974 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 222 ∨ v 30 := h.g21.c2974
theorem i2975 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 229 ∨ v 31 := h.g21.c2975
theorem i2976 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 236 ∨ v 32 := h.g21.c2976
theorem i2977 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 243 ∨ v 33 := h.g21.c2977
theorem i2978 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 250 ∨ v 34 := h.g21.c2978
theorem i2979 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 264 ∨ v 36 := h.g21.c2979
theorem i2980 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ v 372 ∨ v 373 ∨ v 374 ∨ v 375 := h.g21.c2980
theorem i2981 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 282 := h.g21.c2981
theorem i2989 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 271 ∨ v 37 := h.g21.c2989
theorem i2990 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 276 ∨ v 38 := h.g21.c2990
theorem i2991 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 277 ∨ v 39 := h.g21.c2991
theorem i2992 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 278 ∨ v 40 := h.g21.c2992
theorem i2993 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 279 ∨ v 41 := h.g21.c2993
theorem i2994 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 280 ∨ v 42 := h.g21.c2994
theorem i2995 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 281 ∨ v 43 := h.g21.c2995
theorem i2996 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 283 ∨ v 45 := h.g21.c2996
theorem i2997 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 73 := h.g21.c2997
theorem i2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 66 ∨ v 37 := h.g21.c2999
theorem i3000 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 67 ∨ v 38 := h.g21.c3000
theorem i3001 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 68 ∨ v 39 := h.g21.c3001
theorem i3002 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 69 ∨ v 40 := h.g21.c3002
theorem i3003 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 70 ∨ v 41 := h.g21.c3003
theorem i3004 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 71 ∨ v 42 := h.g21.c3004
theorem i3005 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 72 ∨ v 43 := h.g21.c3005
theorem i3006 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ ¬ v 74 ∨ v 45 := h.g21.c3006
theorem i3007 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 194 := h.g21.c3007
theorem i3008 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 145 ∨ v 37 := h.g21.c3008
theorem i3009 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 152 ∨ v 38 := h.g21.c3009
theorem i3010 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 159 ∨ v 39 := h.g21.c3010
theorem i3011 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 166 ∨ v 40 := h.g21.c3011
theorem i3012 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 173 ∨ v 41 := h.g21.c3012
theorem i3013 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 180 ∨ v 42 := h.g21.c3013
theorem i3014 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 187 ∨ v 43 := h.g21.c3014
theorem i3015 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ ¬ v 201 ∨ v 45 := h.g21.c3015
theorem i3016 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 257 := h.g21.c3016
theorem i3017 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 208 ∨ v 37 := h.g21.c3017
theorem i3018 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 215 ∨ v 38 := h.g21.c3018
theorem i3019 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 222 ∨ v 39 := h.g21.c3019
theorem i3020 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 229 ∨ v 40 := h.g21.c3020
theorem i3021 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 236 ∨ v 41 := h.g21.c3021
theorem i3022 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 243 ∨ v 42 := h.g21.c3022
theorem i3023 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 250 ∨ v 43 := h.g21.c3023
theorem i3024 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 264 ∨ v 45 := h.g21.c3024
theorem i3025 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379 := h.g21.c3025
theorem i3026 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 282 := h.g21.c3026
theorem i3034 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 271 ∨ v 46 := h.g21.c3034
theorem i3035 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 276 ∨ v 47 := h.g21.c3035
theorem i3037 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 278 ∨ v 49 := h.g21.c3037
theorem i3038 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 279 ∨ v 50 := h.g21.c3038
theorem i3039 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 280 ∨ v 51 := h.g21.c3039
theorem i3040 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 281 ∨ v 52 := h.g21.c3040
theorem i3041 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 283 ∨ v 54 := h.g21.c3041
theorem i3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 73 := h.g21.c3042
theorem i3044 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 66 ∨ v 46 := h.g21.c3044
theorem i3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 67 ∨ v 47 := h.g21.c3045
theorem i3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 70 ∨ v 50 := h.g21.c3048
theorem i3049 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 71 ∨ v 51 := h.g21.c3049
theorem i3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 72 ∨ v 52 := h.g22.c3050
theorem i3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 74 ∨ v 54 := h.g22.c3051
theorem i3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 := h.g22.c3053
theorem i3062 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 257 := h.g22.c3062
theorem i3063 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 208 ∨ v 46 := h.g22.c3063
theorem i3064 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 215 ∨ v 47 := h.g22.c3064
theorem i3067 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 236 ∨ v 50 := h.g22.c3067
theorem i3068 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 243 ∨ v 51 := h.g22.c3068
theorem i3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 264 ∨ v 54 := h.g22.c3070
theorem i3071 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 := h.g22.c3071
theorem i3072 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 282 := h.g22.c3072
theorem i3080 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 271 ∨ v 55 := h.g22.c3080
theorem i3081 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 276 ∨ v 56 := h.g22.c3081
theorem i3082 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 277 ∨ v 57 := h.g22.c3082
theorem i3083 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 278 ∨ v 58 := h.g22.c3083
theorem i3084 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 279 ∨ v 59 := h.g22.c3084
theorem i3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 280 ∨ v 60 := h.g22.c3085
theorem i3086 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 281 ∨ v 61 := h.g22.c3086
theorem i3087 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 283 ∨ v 63 := h.g22.c3087
theorem i3088 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 73 := h.g22.c3088
theorem i3090 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 66 ∨ v 55 := h.g22.c3090
theorem i3091 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 67 ∨ v 56 := h.g22.c3091
theorem i3092 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 68 ∨ v 57 := h.g22.c3092
theorem i3093 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 69 ∨ v 58 := h.g22.c3093
theorem i3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 70 ∨ v 59 := h.g22.c3094
theorem i3095 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 71 ∨ v 60 := h.g22.c3095
theorem i3096 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 72 ∨ v 61 := h.g22.c3096
theorem i3097 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 74 ∨ v 63 := h.g22.c3097
theorem i3098 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 194 := h.g22.c3098
theorem i3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 145 ∨ v 55 := h.g22.c3099
theorem i3100 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 152 ∨ v 56 := h.g22.c3100
theorem i3103 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 173 ∨ v 59 := h.g22.c3103
theorem i3104 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 180 ∨ v 60 := h.g22.c3104
theorem i3105 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 187 ∨ v 61 := h.g22.c3105
theorem i3106 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 201 ∨ v 63 := h.g22.c3106
theorem i3108 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 := h.g22.c3108
theorem i3117 (v : Nat → Prop) (h : Inputs v) : v 283 ∨ v 74 := h.g22.c3117
theorem i3125 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 384 ∨ v 385 ∨ v 386 ∨ v 387 := h.g22.c3125
theorem i3126 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ v 283 := h.g22.c3126
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 385 ∨ ¬ v 66 ∨ v 1 := h.g22.c3144
theorem i3153 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ ¬ v 145 ∨ v 1 := h.g22.c3153
theorem i3161 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 264 := h.g22.c3161
theorem i3170 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ v 388 ∨ v 389 ∨ v 390 ∨ v 391 := h.g22.c3170
theorem i3171 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ v 283 := h.g22.c3171
theorem i3180 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 276 ∨ v 4 := h.g22.c3180
theorem i3181 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 277 ∨ v 6 := h.g22.c3181
theorem i3182 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 278 ∨ v 8 := h.g22.c3182
theorem i3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 279 ∨ v 10 := h.g22.c3183
theorem i3187 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ v 74 := h.g22.c3187
theorem i3191 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ ¬ v 68 ∨ v 6 := h.g22.c3191
theorem i3192 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ ¬ v 69 ∨ v 8 := h.g22.c3192
theorem i3193 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ ¬ v 70 ∨ v 10 := h.g22.c3193
theorem i3197 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ v 201 := h.g22.c3197
theorem i3199 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ ¬ v 152 ∨ v 4 := h.g22.c3199
theorem i3207 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 208 ∨ v 3 := h.g22.c3207
theorem i3209 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 222 ∨ v 6 := h.g22.c3209
theorem i3210 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 229 ∨ v 8 := h.g22.c3210
theorem i3211 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 236 ∨ v 10 := h.g22.c3211
theorem i3215 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 392 ∨ v 393 ∨ v 394 ∨ v 395 := h.g22.c3215
theorem i3216 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 283 := h.g22.c3216
theorem i3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 271 ∨ v 19 := h.g22.c3224
theorem i3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 276 ∨ v 20 := h.g22.c3225
theorem i3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 277 ∨ v 21 := h.g22.c3226
theorem i3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 279 ∨ v 23 := h.g22.c3228
theorem i3229 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 280 ∨ v 24 := h.g22.c3229
theorem i3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 281 ∨ v 25 := h.g22.c3230
theorem i3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 282 ∨ v 26 := h.g22.c3231
theorem i3232 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 74 := h.g22.c3232
theorem i3234 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 66 ∨ v 19 := h.g22.c3234
theorem i3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 67 ∨ v 20 := h.g22.c3235
theorem i3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 68 ∨ v 21 := h.g22.c3236
theorem i3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 69 ∨ v 22 := h.g22.c3237
theorem i3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 71 ∨ v 24 := h.g22.c3239
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 72 ∨ v 25 := h.g22.c3240
theorem i3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 73 ∨ v 26 := h.g22.c3241
theorem i3242 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 201 := h.g22.c3242
theorem i3243 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 145 ∨ v 19 := h.g22.c3243
theorem i3244 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 152 ∨ v 20 := h.g22.c3244
theorem i3245 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 159 ∨ v 21 := h.g22.c3245
theorem i3247 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 173 ∨ v 23 := h.g22.c3247
theorem i3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 180 ∨ v 24 := h.g23.c3248
theorem i3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 187 ∨ v 25 := h.g23.c3249
theorem i3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 194 ∨ v 26 := h.g23.c3250
theorem i3251 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 264 := h.g23.c3251
theorem i3252 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 208 ∨ v 19 := h.g23.c3252
theorem i3253 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 215 ∨ v 20 := h.g23.c3253
theorem i3254 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 222 ∨ v 21 := h.g23.c3254
theorem i3255 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 229 ∨ v 22 := h.g23.c3255
theorem i3256 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 236 ∨ v 23 := h.g23.c3256
theorem i3257 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 243 ∨ v 24 := h.g23.c3257
theorem i3258 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 250 ∨ v 25 := h.g23.c3258
theorem i3259 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 257 ∨ v 26 := h.g23.c3259
theorem i3260 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ v 396 ∨ v 397 ∨ v 398 ∨ v 399 := h.g23.c3260
theorem i3261 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 283 := h.g23.c3261
theorem i3269 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 271 ∨ v 28 := h.g23.c3269
theorem i3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 276 ∨ v 29 := h.g23.c3270
theorem i3271 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 277 ∨ v 30 := h.g23.c3271
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 278 ∨ v 31 := h.g23.c3272
theorem i3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 279 ∨ v 32 := h.g23.c3273
theorem i3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 280 ∨ v 33 := h.g23.c3274
theorem i3275 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 281 ∨ v 34 := h.g23.c3275
theorem i3276 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 282 ∨ v 35 := h.g23.c3276
theorem i3277 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 74 := h.g23.c3277
theorem i3279 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 66 ∨ v 28 := h.g23.c3279
theorem i3280 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 67 ∨ v 29 := h.g23.c3280
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 68 ∨ v 30 := h.g23.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 69 ∨ v 31 := h.g23.c3282
theorem i3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 70 ∨ v 32 := h.g23.c3283
theorem i3284 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 71 ∨ v 33 := h.g23.c3284
theorem i3285 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 72 ∨ v 34 := h.g23.c3285
theorem i3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 73 ∨ v 35 := h.g23.c3286
theorem i3287 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 201 := h.g23.c3287
theorem i3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 145 ∨ v 28 := h.g23.c3288
theorem i3289 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 152 ∨ v 29 := h.g23.c3289
theorem i3290 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 159 ∨ v 30 := h.g23.c3290
theorem i3291 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 166 ∨ v 31 := h.g23.c3291
theorem i3292 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 173 ∨ v 32 := h.g23.c3292
theorem i3293 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 180 ∨ v 33 := h.g23.c3293
theorem i3294 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 187 ∨ v 34 := h.g23.c3294
theorem i3295 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 194 ∨ v 35 := h.g23.c3295
theorem i3296 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 264 := h.g23.c3296
theorem i3297 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 208 ∨ v 28 := h.g23.c3297
theorem i3298 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 215 ∨ v 29 := h.g23.c3298
theorem i3299 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 222 ∨ v 30 := h.g23.c3299
theorem i3300 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 229 ∨ v 31 := h.g23.c3300
theorem i3301 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 236 ∨ v 32 := h.g23.c3301
theorem i3302 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 243 ∨ v 33 := h.g23.c3302
theorem i3303 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 250 ∨ v 34 := h.g23.c3303
theorem i3304 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 257 ∨ v 35 := h.g23.c3304
theorem i3305 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403 := h.g23.c3305
theorem i3306 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 283 := h.g23.c3306
theorem i3314 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 271 ∨ v 37 := h.g23.c3314
theorem i3315 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 276 ∨ v 38 := h.g23.c3315
theorem i3316 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 277 ∨ v 39 := h.g23.c3316
theorem i3317 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 278 ∨ v 40 := h.g23.c3317
theorem i3318 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 279 ∨ v 41 := h.g23.c3318
theorem i3319 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 280 ∨ v 42 := h.g23.c3319
theorem i3320 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 281 ∨ v 43 := h.g23.c3320
theorem i3321 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 282 ∨ v 44 := h.g23.c3321
theorem i3322 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 74 := h.g23.c3322
theorem i3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 66 ∨ v 37 := h.g23.c3324
theorem i3325 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 67 ∨ v 38 := h.g23.c3325
theorem i3326 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 68 ∨ v 39 := h.g23.c3326
theorem i3327 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 69 ∨ v 40 := h.g23.c3327
theorem i3328 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 70 ∨ v 41 := h.g23.c3328
theorem i3329 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 71 ∨ v 42 := h.g23.c3329
theorem i3330 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 72 ∨ v 43 := h.g23.c3330
theorem i3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 73 ∨ v 44 := h.g23.c3331
theorem i3332 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 201 := h.g23.c3332
theorem i3333 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 145 ∨ v 37 := h.g23.c3333
theorem i3334 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 152 ∨ v 38 := h.g23.c3334
theorem i3335 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 159 ∨ v 39 := h.g23.c3335
theorem i3336 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 166 ∨ v 40 := h.g23.c3336
theorem i3337 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 173 ∨ v 41 := h.g23.c3337
theorem i3338 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 180 ∨ v 42 := h.g23.c3338
theorem i3339 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 187 ∨ v 43 := h.g23.c3339
theorem i3340 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 194 ∨ v 44 := h.g23.c3340
theorem i3341 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ v 264 := h.g23.c3341
theorem i3342 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 208 ∨ v 37 := h.g23.c3342
theorem i3343 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 215 ∨ v 38 := h.g23.c3343
theorem i3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 222 ∨ v 39 := h.g24.c3344
theorem i3345 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 229 ∨ v 40 := h.g24.c3345
theorem i3346 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 236 ∨ v 41 := h.g24.c3346
theorem i3347 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 243 ∨ v 42 := h.g24.c3347
theorem i3348 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 250 ∨ v 43 := h.g24.c3348
theorem i3349 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 257 ∨ v 44 := h.g24.c3349
theorem i3350 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ v 404 ∨ v 405 ∨ v 406 ∨ v 407 := h.g24.c3350
theorem i3351 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ v 283 := h.g24.c3351
theorem i3359 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 271 ∨ v 46 := h.g24.c3359
theorem i3360 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 276 ∨ v 47 := h.g24.c3360
theorem i3361 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 277 ∨ v 48 := h.g24.c3361
theorem i3362 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 278 ∨ v 49 := h.g24.c3362
theorem i3364 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 280 ∨ v 51 := h.g24.c3364
theorem i3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 281 ∨ v 52 := h.g24.c3365
theorem i3366 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 282 ∨ v 53 := h.g24.c3366
theorem i3367 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 74 := h.g24.c3367
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 66 ∨ v 46 := h.g24.c3369
theorem i3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 67 ∨ v 47 := h.g24.c3370
theorem i3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 68 ∨ v 48 := h.g24.c3371
theorem i3372 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 69 ∨ v 49 := h.g24.c3372
theorem i3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 70 ∨ v 50 := h.g24.c3373
theorem i3374 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 71 ∨ v 51 := h.g24.c3374
theorem i3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 72 ∨ v 52 := h.g24.c3375
theorem i3378 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 := h.g24.c3378
theorem i3387 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 264 := h.g24.c3387
theorem i3389 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 215 ∨ v 47 := h.g24.c3389
theorem i3391 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 229 ∨ v 49 := h.g24.c3391
theorem i3393 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 243 ∨ v 51 := h.g24.c3393
theorem i3395 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 257 ∨ v 53 := h.g24.c3395
theorem i3396 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 408 ∨ v 409 ∨ v 410 ∨ v 411 := h.g24.c3396
theorem i3397 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 283 := h.g24.c3397
theorem i3405 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 271 ∨ v 55 := h.g24.c3405
theorem i3406 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 276 ∨ v 56 := h.g24.c3406
theorem i3407 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 277 ∨ v 57 := h.g24.c3407
theorem i3408 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 278 ∨ v 58 := h.g24.c3408
theorem i3409 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 279 ∨ v 59 := h.g24.c3409
theorem i3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 280 ∨ v 60 := h.g24.c3410
theorem i3411 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 281 ∨ v 61 := h.g24.c3411
theorem i3412 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 282 ∨ v 62 := h.g24.c3412
theorem i3413 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 74 := h.g24.c3413
theorem i3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 66 ∨ v 55 := h.g24.c3415
theorem i3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 67 ∨ v 56 := h.g24.c3416
theorem i3417 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 68 ∨ v 57 := h.g24.c3417
theorem i3418 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 69 ∨ v 58 := h.g24.c3418
theorem i3419 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 70 ∨ v 59 := h.g24.c3419
theorem i3421 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 72 ∨ v 61 := h.g24.c3421
theorem i3422 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 73 ∨ v 62 := h.g24.c3422
theorem i3423 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ v 201 := h.g24.c3423
theorem i3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ ¬ v 152 ∨ v 56 := h.g24.c3425
theorem i3427 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ ¬ v 166 ∨ v 58 := h.g24.c3427
theorem i3430 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ ¬ v 187 ∨ v 61 := h.g24.c3430
theorem i3433 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 := h.g24.c3433
theorem i3457 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 273 ∨ ¬ v 284 := h.g24.c3457
theorem i3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 274 ∨ ¬ v 284 := h.g24.c3458
theorem i3459 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 275 ∨ ¬ v 284 := h.g24.c3459
theorem i3460 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 274 ∨ ¬ v 285 := h.g24.c3460
theorem i3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 275 ∨ ¬ v 285 := h.g24.c3461
theorem i3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 123 ∨ ¬ v 275 ∨ ¬ v 286 := h.g24.c3462
theorem i3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 123 := h.g24.c3465
theorem i3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 273 ∨ ¬ v 284 := h.g24.c3466
theorem i3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 274 ∨ ¬ v 284 := h.g24.c3467
theorem i3468 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 275 ∨ ¬ v 284 := h.g24.c3468
theorem i3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 274 ∨ ¬ v 285 := h.g24.c3469
theorem i3470 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 275 ∨ ¬ v 285 := h.g24.c3470
theorem i3471 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 124 ∨ ¬ v 275 ∨ ¬ v 286 := h.g24.c3471
theorem i3474 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 123 := h.g24.c3474
theorem i3475 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 124 := h.g24.c3475
theorem i3476 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 273 ∨ ¬ v 284 := h.g24.c3476
theorem i3477 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 274 ∨ ¬ v 284 := h.g24.c3477
theorem i3478 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 275 ∨ ¬ v 284 := h.g24.c3478
theorem i3479 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 274 ∨ ¬ v 285 := h.g24.c3479
theorem i3480 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 275 ∨ ¬ v 285 := h.g24.c3480
theorem i3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 125 ∨ ¬ v 275 ∨ ¬ v 286 := h.g24.c3481
theorem i3484 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 123 := h.g24.c3484
theorem i3485 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 124 := h.g24.c3485
theorem i3486 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 125 := h.g24.c3486
theorem i3508 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 273 ∨ ¬ v 288 := h.g24.c3508
theorem i3509 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 274 ∨ ¬ v 288 := h.g24.c3509
theorem i3510 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 275 ∨ ¬ v 288 := h.g24.c3510
theorem i3511 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 129 ∨ ¬ v 274 ∨ ¬ v 289 := h.g24.c3511
theorem i3516 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 129 := h.g25.c3516
theorem i3517 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 130 ∨ ¬ v 273 ∨ ¬ v 288 := h.g25.c3517
theorem i3520 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 130 ∨ ¬ v 274 ∨ ¬ v 289 := h.g25.c3520
theorem i3525 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 129 := h.g25.c3525
theorem i3526 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 130 := h.g25.c3526
theorem i3528 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 131 ∨ ¬ v 274 ∨ ¬ v 288 := h.g25.c3528
theorem i3529 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 131 ∨ ¬ v 275 ∨ ¬ v 288 := h.g25.c3529
theorem i3530 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 131 ∨ ¬ v 274 ∨ ¬ v 289 := h.g25.c3530
theorem i3535 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 129 := h.g25.c3535
theorem i3536 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 130 := h.g25.c3536
theorem i3537 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 131 := h.g25.c3537
theorem i3567 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 135 := h.g25.c3567
theorem i3573 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 136 ∨ ¬ v 275 ∨ ¬ v 294 := h.g25.c3573
theorem i3576 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 135 := h.g25.c3576
theorem i3577 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 136 := h.g25.c3577
theorem i3579 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 137 ∨ ¬ v 274 ∨ ¬ v 292 := h.g25.c3579
theorem i3580 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 137 ∨ ¬ v 275 ∨ ¬ v 292 := h.g25.c3580
theorem i3583 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 137 ∨ ¬ v 275 ∨ ¬ v 294 := h.g25.c3583
theorem i3586 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 135 := h.g25.c3586
theorem i3588 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 137 := h.g25.c3588
theorem i3592 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 138 ∨ ¬ v 274 ∨ ¬ v 293 := h.g25.c3592
theorem i3618 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 141 := h.g25.c3618
theorem i3627 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 141 := h.g25.c3627
theorem i3628 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 142 := h.g25.c3628
theorem i3637 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 141 := h.g25.c3637
theorem i3661 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 285 ∨ ¬ v 288 := h.g25.c3661
theorem i3662 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 286 ∨ ¬ v 288 := h.g25.c3662
theorem i3663 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 287 ∨ ¬ v 288 := h.g25.c3663
theorem i3664 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 286 ∨ ¬ v 289 := h.g25.c3664
theorem i3665 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 287 ∨ ¬ v 289 := h.g25.c3665
theorem i3666 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 129 ∨ ¬ v 287 ∨ ¬ v 290 := h.g25.c3666
theorem i3669 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 129 := h.g25.c3669
theorem i3670 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 285 ∨ ¬ v 288 := h.g25.c3670
theorem i3671 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 286 ∨ ¬ v 288 := h.g25.c3671
theorem i3672 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 287 ∨ ¬ v 288 := h.g25.c3672
theorem i3673 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 286 ∨ ¬ v 289 := h.g25.c3673
theorem i3674 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 287 ∨ ¬ v 289 := h.g25.c3674
theorem i3675 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 130 ∨ ¬ v 287 ∨ ¬ v 290 := h.g25.c3675
theorem i3678 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 129 := h.g25.c3678
theorem i3679 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 130 := h.g25.c3679
theorem i3680 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 285 ∨ ¬ v 288 := h.g25.c3680
theorem i3681 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 286 ∨ ¬ v 288 := h.g25.c3681
theorem i3682 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 287 ∨ ¬ v 288 := h.g25.c3682
theorem i3683 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 286 ∨ ¬ v 289 := h.g25.c3683
theorem i3684 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 287 ∨ ¬ v 289 := h.g25.c3684
theorem i3685 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 131 ∨ ¬ v 287 ∨ ¬ v 290 := h.g25.c3685
theorem i3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 129 := h.g25.c3688
theorem i3689 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 130 := h.g25.c3689
theorem i3690 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 131 := h.g25.c3690
theorem i3691 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 132 ∨ ¬ v 285 ∨ ¬ v 288 := h.g25.c3691
theorem i3720 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 135 := h.g25.c3720
theorem i3721 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 285 ∨ ¬ v 292 := h.g25.c3721
theorem i3722 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 286 ∨ ¬ v 292 := h.g25.c3722
theorem i3723 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 287 ∨ ¬ v 292 := h.g25.c3723
theorem i3724 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 286 ∨ ¬ v 293 := h.g25.c3724
theorem i3725 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 287 ∨ ¬ v 293 := h.g25.c3725
theorem i3726 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 136 ∨ ¬ v 287 ∨ ¬ v 294 := h.g25.c3726
theorem i3729 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 135 := h.g25.c3729
theorem i3730 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 136 := h.g25.c3730
theorem i3731 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 285 ∨ ¬ v 292 := h.g25.c3731
theorem i3732 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 286 ∨ ¬ v 292 := h.g25.c3732
theorem i3734 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 286 ∨ ¬ v 293 := h.g25.c3734
theorem i3735 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 137 ∨ ¬ v 287 ∨ ¬ v 293 := h.g25.c3735
theorem i3739 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 135 := h.g25.c3739
theorem i3740 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 136 := h.g25.c3740
theorem i3741 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 137 := h.g25.c3741
theorem i3743 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 138 ∨ ¬ v 286 ∨ ¬ v 292 := h.g25.c3743
theorem i3745 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 138 ∨ ¬ v 286 ∨ ¬ v 293 := h.g25.c3745
theorem i3771 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 141 := h.g25.c3771
theorem i3772 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 285 ∨ ¬ v 296 := h.g25.c3772
theorem i3773 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 286 ∨ ¬ v 296 := h.g25.c3773
theorem i3775 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 286 ∨ ¬ v 297 := h.g25.c3775
theorem i3777 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 142 ∨ ¬ v 287 ∨ ¬ v 298 := h.g25.c3777
theorem i3780 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 141 := h.g25.c3780
theorem i3781 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 142 := h.g25.c3781
theorem i3782 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 143 ∨ ¬ v 285 ∨ ¬ v 296 := h.g25.c3782
theorem i3790 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 141 := h.g25.c3790
theorem i3791 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 142 := h.g25.c3791
theorem i3794 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 144 ∨ ¬ v 286 ∨ ¬ v 296 := h.g25.c3794
theorem i3796 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 144 ∨ ¬ v 286 ∨ ¬ v 297 := h.g25.c3796
theorem i3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 144 ∨ ¬ v 287 ∨ ¬ v 298 := h.g26.c3798
theorem i3822 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 135 := h.g26.c3822
theorem i3823 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 289 ∨ ¬ v 292 := h.g26.c3823
theorem i3824 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 290 ∨ ¬ v 292 := h.g26.c3824
theorem i3825 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 291 ∨ ¬ v 292 := h.g26.c3825
theorem i3826 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 290 ∨ ¬ v 293 := h.g26.c3826
theorem i3827 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 291 ∨ ¬ v 293 := h.g26.c3827
theorem i3828 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 136 ∨ ¬ v 291 ∨ ¬ v 294 := h.g26.c3828
theorem i3831 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 135 := h.g26.c3831
theorem i3832 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 136 := h.g26.c3832
theorem i3833 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 289 ∨ ¬ v 292 := h.g26.c3833
theorem i3834 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 290 ∨ ¬ v 292 := h.g26.c3834
theorem i3835 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 291 ∨ ¬ v 292 := h.g26.c3835
theorem i3836 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 290 ∨ ¬ v 293 := h.g26.c3836
theorem i3837 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 291 ∨ ¬ v 293 := h.g26.c3837
theorem i3838 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 291 ∨ ¬ v 294 := h.g26.c3838
theorem i3841 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 135 := h.g26.c3841
theorem i3842 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 136 := h.g26.c3842
theorem i3843 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 137 := h.g26.c3843
theorem i3844 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 289 ∨ ¬ v 292 := h.g26.c3844
theorem i3845 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 290 ∨ ¬ v 292 := h.g26.c3845
theorem i3846 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 291 ∨ ¬ v 292 := h.g26.c3846
theorem i3847 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 290 ∨ ¬ v 293 := h.g26.c3847
theorem i3848 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 291 ∨ ¬ v 293 := h.g26.c3848
theorem i3849 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 138 ∨ ¬ v 291 ∨ ¬ v 294 := h.g26.c3849
theorem i3873 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 141 := h.g26.c3873
theorem i3878 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 142 ∨ ¬ v 291 ∨ ¬ v 297 := h.g26.c3878
theorem i3879 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 142 ∨ ¬ v 291 ∨ ¬ v 298 := h.g26.c3879
theorem i3882 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 141 := h.g26.c3882
theorem i3883 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 142 := h.g26.c3883
theorem i3884 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 289 ∨ ¬ v 296 := h.g26.c3884
theorem i3885 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 290 ∨ ¬ v 296 := h.g26.c3885
theorem i3887 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 290 ∨ ¬ v 297 := h.g26.c3887
theorem i3888 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 291 ∨ ¬ v 297 := h.g26.c3888
theorem i3889 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 143 ∨ ¬ v 291 ∨ ¬ v 298 := h.g26.c3889
theorem i3892 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 141 := h.g26.c3892
theorem i3893 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 142 := h.g26.c3893
theorem i3894 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 143 := h.g26.c3894
theorem i3896 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 144 ∨ ¬ v 290 ∨ ¬ v 296 := h.g26.c3896
theorem i3899 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 144 ∨ ¬ v 291 ∨ ¬ v 297 := h.g26.c3899
theorem i3925 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 293 ∨ ¬ v 296 := h.g26.c3925
theorem i3926 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 294 ∨ ¬ v 296 := h.g26.c3926
theorem i3927 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 295 ∨ ¬ v 296 := h.g26.c3927
theorem i3928 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 294 ∨ ¬ v 297 := h.g26.c3928
theorem i3929 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 295 ∨ ¬ v 297 := h.g26.c3929
theorem i3930 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 142 ∨ ¬ v 295 ∨ ¬ v 298 := h.g26.c3930
theorem i3933 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 141 := h.g26.c3933
theorem i3934 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 142 := h.g26.c3934
theorem i3935 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 293 ∨ ¬ v 296 := h.g26.c3935
theorem i3936 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 294 ∨ ¬ v 296 := h.g26.c3936
theorem i3937 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 295 ∨ ¬ v 296 := h.g26.c3937
theorem i3938 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 294 ∨ ¬ v 297 := h.g26.c3938
theorem i3939 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 295 ∨ ¬ v 297 := h.g26.c3939
theorem i3940 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 143 ∨ ¬ v 295 ∨ ¬ v 298 := h.g26.c3940
theorem i3944 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 142 := h.g26.c3944
theorem i3945 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 143 := h.g26.c3945
theorem i3946 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 293 ∨ ¬ v 296 := h.g26.c3946
theorem i3947 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 294 ∨ ¬ v 296 := h.g26.c3947
theorem i3948 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 295 ∨ ¬ v 296 := h.g26.c3948
theorem i3949 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 294 ∨ ¬ v 297 := h.g26.c3949
theorem i3950 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 295 ∨ ¬ v 297 := h.g26.c3950
theorem i3951 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ ¬ v 144 ∨ ¬ v 295 ∨ ¬ v 298 := h.g26.c3951
theorem i3952 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 := h.g26.c3952
theorem i3953 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 := h.g26.c3953
theorem i3954 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 := h.g26.c3954
theorem i3955 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 := h.g26.c3955
theorem i3956 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 := h.g26.c3956
theorem i3957 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 := h.g26.c3957
theorem i3958 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 := h.g26.c3958
end Cached8101.SNTrace
