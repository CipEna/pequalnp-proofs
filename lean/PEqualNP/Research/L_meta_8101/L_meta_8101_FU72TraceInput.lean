import PEqualNP.Defs

namespace Cached8101.FU72Trace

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

theorem u8x4 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x5 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x6 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n7 rest))))))))))))))))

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

theorem u11x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (n10 rest)))))))))))))))))))))

theorem u12x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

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

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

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

theorem u19x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p13 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (n19 rest)))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n20 : ¬ p20) : p19 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (n26 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (n29 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u32x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (False.elim (n31 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u33x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (False.elim (n32 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u34x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (False.elim (n33 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u35x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (False.elim (n34 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u44x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) (n31 : ¬ p31) (n32 : ¬ p32) (n33 : ¬ p33) (n34 : ¬ p34) (n35 : ¬ p35) (n36 : ¬ p36) (n37 : ¬ p37) (n38 : ¬ p38) (n39 : ¬ p39) (n40 : ¬ p40) (n41 : ¬ p41) (n42 : ¬ p42) (n43 : ¬ p43) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (Or.elim rest (fun x => False.elim (n30 x)) (fun rest => (Or.elim rest (fun x => False.elim (n31 x)) (fun rest => (Or.elim rest (fun x => False.elim (n32 x)) (fun rest => (Or.elim rest (fun x => False.elim (n33 x)) (fun rest => (Or.elim rest (fun x => False.elim (n34 x)) (fun rest => (Or.elim rest (fun x => False.elim (n35 x)) (fun rest => (Or.elim rest (fun x => False.elim (n36 x)) (fun rest => (Or.elim rest (fun x => False.elim (n37 x)) (fun rest => (Or.elim rest (fun x => False.elim (n38 x)) (fun rest => (Or.elim rest (fun x => False.elim (n39 x)) (fun rest => (Or.elim rest (fun x => False.elim (n40 x)) (fun rest => (Or.elim rest (fun x => False.elim (n41 x)) (fun rest => (Or.elim rest (fun x => False.elim (n42 x)) (fun rest => (False.elim (n43 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c44 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 8
  c45 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 8
  c146 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21
  c149 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 24
  c166 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22
  c186 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22
  c187 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 23
  c212 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29
  c213 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 30
  c214 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 31
  c250 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30
  c297 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 38
  c335 : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 40
  c345 : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 40
  c352 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45
  c354 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 47
  c356 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45
  c358 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 47
  c359 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 48
  c361 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 47
  c362 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 48
  c368 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 47
  c369 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 48
  c372 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48
  c377 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47
  c378 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c381 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48
  c384 : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48
  c386 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45
  c389 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 48
  c391 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47
  c397 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47
  c407 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47
  c408 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c411 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48
  c414 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48
  c418 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48
  c546 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 12
  c547 : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 13
  c549 : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 15
  c550 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 11 ∨ ¬ v 16
  c569 : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 20
  c570 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 21
  c572 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 23
  c573 : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 24
  c596 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 26 ∨ ¬ v 27
  c652 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 42 ∨ ¬ v 43
  c661 : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 47
  c764 : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 75
  c770 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 75 ∨ ¬ v 76
  c773 : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 75 ∨ ¬ v 79
  c787 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 20
  c788 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 21
  c790 : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 23
  c791 : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 24
  c803 : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 21
  c804 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 22
  c805 : ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 23
  c806 : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 24
  c814 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 27
  c829 : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 27 ∨ ¬ v 31
  c842 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 35
  c843 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36
  c854 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 36
  c870 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 43
  c871 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 44
  c882 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 44
  c926 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 59
  c927 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 60
  c938 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 60
  c954 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 65 ∨ ¬ v 67
  c982 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 73 ∨ ¬ v 75
  c983 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 73 ∨ ¬ v 76
  c994 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 75 ∨ ¬ v 76
  c1009 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 26
  c1012 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 29
  c1014 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 31
  c1015 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 32
  c1018 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 29
  c1020 : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 31

structure Input1 (v : Nat → Prop) : Prop where
  c1021 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 32
  c1037 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 34
  c1039 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 36
  c1045 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 36
  c1065 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42
  c1067 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 44
  c1070 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 41 ∨ ¬ v 47
  c1071 : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 48
  c1073 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 42 ∨ ¬ v 44
  c1074 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 42 ∨ ¬ v 45
  c1077 : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 42 ∨ ¬ v 48
  c1083 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45
  c1086 : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 48
  c1121 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 58
  c1129 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60
  c1149 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 65 ∨ ¬ v 66
  c1157 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 66 ∨ ¬ v 68
  c1158 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 66 ∨ ¬ v 69
  c1167 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 69
  c1177 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 74
  c1182 : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 73 ∨ ¬ v 79
  c1185 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 76
  c1186 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 74 ∨ ¬ v 77
  c1195 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 76 ∨ ¬ v 77
  c1205 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 34
  c1206 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 35
  c1211 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 40
  c1212 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 35
  c1222 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 40
  c1233 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 42
  c1234 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 43
  c1236 : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 45
  c1239 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 41 ∨ ¬ v 48
  c1240 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 43
  c1242 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 45
  c1247 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 45
  c1250 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 48
  c1283 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 53 ∨ ¬ v 54
  c1284 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 53 ∨ ¬ v 55
  c1286 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55
  c1289 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 58
  c1290 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 59
  c1296 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 59
  c1317 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 65 ∨ ¬ v 66
  c1323 : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 65 ∨ ¬ v 72
  c1324 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 66 ∨ ¬ v 67
  c1331 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 69
  c1334 : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 67 ∨ ¬ v 72
  c1352 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 75
  c1359 : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 77
  c1373 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 42
  c1374 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 43
  c1375 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 44
  c1379 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 48
  c1381 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 44
  c1386 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 44
  c1389 : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 47
  c1390 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 48
  c1435 : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 57 ∨ ¬ v 64
  c1446 : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 59 ∨ ¬ v 64
  c1459 : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 65 ∨ ¬ v 68
  c1498 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 75 ∨ ¬ v 76
  c1526 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 52
  c1531 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 53
  c1533 : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 52 ∨ ¬ v 55
  c1534 : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 56
  c1536 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 55
  c1537 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 53 ∨ ¬ v 56
  c1540 : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 55 ∨ ¬ v 56
  c1543 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 57 ∨ ¬ v 60
  c1547 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 57 ∨ ¬ v 64
  c1558 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 59 ∨ ¬ v 64
  c1575 : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 65 ∨ ¬ v 72
  c1586 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 67 ∨ ¬ v 72
  c1647 : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 62
  c1648 : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 61 ∨ ¬ v 63
  c1650 : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63
  c1674 : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 68 ∨ ¬ v 72
  c1676 : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 69 ∨ ¬ v 71
  c1677 : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 69 ∨ ¬ v 72

structure Input2 (v : Nat → Prop) : Prop where
  c1680 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 71 ∨ ¬ v 72
  c1699 : ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 76 ∨ ¬ v 77
  c1701 : ¬ v 52 ∨ ¬ v 55 ∨ ¬ v 76 ∨ ¬ v 79
  c1702 : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 76 ∨ ¬ v 80
  c1704 : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 77 ∨ ¬ v 79
  c1705 : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 77 ∨ ¬ v 80
  c1708 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 79 ∨ ¬ v 80
  c1711 : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 65 ∨ ¬ v 68
  c1715 : ¬ v 57 ∨ ¬ v 64 ∨ ¬ v 65 ∨ ¬ v 72
  c1726 : ¬ v 59 ∨ ¬ v 64 ∨ ¬ v 67 ∨ ¬ v 72
  c1793 : ¬ v 81 ∨ ¬ v 82
  c1794 : ¬ v 81 ∨ ¬ v 83
  c1795 : ¬ v 81 ∨ ¬ v 84
  c1796 : ¬ v 81 ∨ ¬ v 85
  c1798 : ¬ v 81 ∨ ¬ v 87
  c1799 : ¬ v 81 ∨ ¬ v 88
  c1800 : ¬ v 82 ∨ ¬ v 83
  c1801 : ¬ v 82 ∨ ¬ v 84
  c1802 : ¬ v 82 ∨ ¬ v 85
  c1803 : ¬ v 82 ∨ ¬ v 86
  c1804 : ¬ v 82 ∨ ¬ v 87
  c1805 : ¬ v 82 ∨ ¬ v 88
  c1806 : ¬ v 83 ∨ ¬ v 84
  c1807 : ¬ v 83 ∨ ¬ v 85
  c1808 : ¬ v 83 ∨ ¬ v 86
  c1809 : ¬ v 83 ∨ ¬ v 87
  c1810 : ¬ v 83 ∨ ¬ v 88
  c1811 : ¬ v 84 ∨ ¬ v 85
  c1813 : ¬ v 84 ∨ ¬ v 87
  c1814 : ¬ v 84 ∨ ¬ v 88
  c1816 : ¬ v 85 ∨ ¬ v 87
  c1817 : ¬ v 85 ∨ ¬ v 88
  c1820 : ¬ v 87 ∨ ¬ v 88
  c1821 : ¬ v 89 ∨ ¬ v 90
  c1822 : ¬ v 89 ∨ ¬ v 91
  c1823 : ¬ v 89 ∨ ¬ v 92
  c1824 : ¬ v 89 ∨ ¬ v 93
  c1825 : ¬ v 89 ∨ ¬ v 94
  c1826 : ¬ v 89 ∨ ¬ v 95
  c1827 : ¬ v 89 ∨ ¬ v 96
  c1828 : ¬ v 90 ∨ ¬ v 91
  c1829 : ¬ v 90 ∨ ¬ v 92
  c1830 : ¬ v 90 ∨ ¬ v 93
  c1831 : ¬ v 90 ∨ ¬ v 94
  c1832 : ¬ v 90 ∨ ¬ v 95
  c1833 : ¬ v 90 ∨ ¬ v 96
  c1834 : ¬ v 91 ∨ ¬ v 92
  c1835 : ¬ v 91 ∨ ¬ v 93
  c1837 : ¬ v 91 ∨ ¬ v 95
  c1838 : ¬ v 91 ∨ ¬ v 96
  c1839 : ¬ v 92 ∨ ¬ v 93
  c1841 : ¬ v 92 ∨ ¬ v 95
  c1842 : ¬ v 92 ∨ ¬ v 96
  c1844 : ¬ v 93 ∨ ¬ v 95
  c1845 : ¬ v 93 ∨ ¬ v 96
  c1847 : ¬ v 94 ∨ ¬ v 96
  c1848 : ¬ v 95 ∨ ¬ v 96
  c1849 : ¬ v 97 ∨ ¬ v 98
  c1850 : ¬ v 97 ∨ ¬ v 99
  c1851 : ¬ v 97 ∨ ¬ v 100
  c1852 : ¬ v 97 ∨ ¬ v 101
  c1853 : ¬ v 97 ∨ ¬ v 102
  c1856 : ¬ v 98 ∨ ¬ v 99
  c1857 : ¬ v 98 ∨ ¬ v 100
  c1862 : ¬ v 99 ∨ ¬ v 100
  c1863 : ¬ v 99 ∨ ¬ v 101
  c1864 : ¬ v 99 ∨ ¬ v 102
  c1867 : ¬ v 100 ∨ ¬ v 101
  c1868 : ¬ v 100 ∨ ¬ v 102
  c1871 : ¬ v 101 ∨ ¬ v 102
  c1877 : ¬ v 105 ∨ ¬ v 106
  c1879 : ¬ v 105 ∨ ¬ v 108
  c1880 : ¬ v 105 ∨ ¬ v 109
  c1881 : ¬ v 105 ∨ ¬ v 110
  c1884 : ¬ v 106 ∨ ¬ v 107
  c1885 : ¬ v 106 ∨ ¬ v 108
  c1886 : ¬ v 106 ∨ ¬ v 109
  c1887 : ¬ v 106 ∨ ¬ v 110
  c1890 : ¬ v 107 ∨ ¬ v 108
  c1891 : ¬ v 107 ∨ ¬ v 109

structure Input3 (v : Nat → Prop) : Prop where
  c1892 : ¬ v 107 ∨ ¬ v 110
  c1895 : ¬ v 108 ∨ ¬ v 109
  c1896 : ¬ v 108 ∨ ¬ v 110
  c1899 : ¬ v 109 ∨ ¬ v 110
  c1905 : ¬ v 113 ∨ ¬ v 114
  c1908 : ¬ v 113 ∨ ¬ v 117
  c1909 : ¬ v 113 ∨ ¬ v 118
  c1912 : ¬ v 114 ∨ ¬ v 115
  c1914 : ¬ v 114 ∨ ¬ v 117
  c1915 : ¬ v 114 ∨ ¬ v 118
  c1918 : ¬ v 115 ∨ ¬ v 116
  c1919 : ¬ v 115 ∨ ¬ v 117
  c1920 : ¬ v 115 ∨ ¬ v 118
  c1923 : ¬ v 116 ∨ ¬ v 117
  c1924 : ¬ v 116 ∨ ¬ v 118
  c1927 : ¬ v 117 ∨ ¬ v 118
  c1942 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123
  c2003 : ¬ v 151 ∨ ¬ v 125
  c2005 : ¬ v 152 ∨ v 97
  c2008 : ¬ v 153 ∨ v 105
  c2011 : ¬ v 154 ∨ v 113
  c2016 : ¬ v 155 ∨ v 82
  c2017 : ¬ v 156 ∨ v 123
  c2019 : ¬ v 156 ∨ v 90
  c2020 : v 2 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154 ∨ v 155 ∨ v 156
  c2022 : ¬ v 157 ∨ ¬ v 126
  c2024 : ¬ v 158 ∨ v 97
  c2027 : ¬ v 159 ∨ v 105
  c2030 : ¬ v 160 ∨ v 113
  c2034 : ¬ v 161 ∨ ¬ v 137
  c2035 : ¬ v 161 ∨ v 83
  c2036 : ¬ v 162 ∨ v 123
  c2037 : ¬ v 162 ∨ ¬ v 145
  c2038 : ¬ v 162 ∨ v 91
  c2039 : v 3 ∨ v 157 ∨ v 158 ∨ v 159 ∨ v 160 ∨ v 161 ∨ v 162
  c2041 : ¬ v 163 ∨ ¬ v 127
  c2042 : ¬ v 163 ∨ v 52
  c2043 : ¬ v 164 ∨ v 97
  c2044 : ¬ v 164 ∨ ¬ v 100
  c2046 : ¬ v 165 ∨ v 105
  c2049 : ¬ v 166 ∨ v 113
  c2054 : ¬ v 167 ∨ v 84
  c2055 : ¬ v 168 ∨ v 123
  c2056 : ¬ v 168 ∨ ¬ v 146
  c2057 : ¬ v 168 ∨ v 92
  c2058 : v 4 ∨ v 163 ∨ v 164 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168
  c2061 : ¬ v 169 ∨ v 53
  c2062 : ¬ v 170 ∨ v 97
  c2066 : ¬ v 171 ∨ ¬ v 109
  c2068 : ¬ v 172 ∨ v 113
  c2073 : ¬ v 173 ∨ v 85
  c2074 : ¬ v 174 ∨ v 123
  c2076 : ¬ v 174 ∨ v 93
  c2077 : v 5 ∨ v 169 ∨ v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174
  c2080 : ¬ v 175 ∨ v 54
  c2081 : ¬ v 176 ∨ v 97
  c2084 : ¬ v 177 ∨ v 105
  c2088 : ¬ v 178 ∨ ¬ v 118
  c2092 : ¬ v 179 ∨ v 86
  c2095 : ¬ v 180 ∨ v 94
  c2096 : v 6 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179 ∨ v 180
  c2099 : ¬ v 181 ∨ v 55
  c2100 : ¬ v 182 ∨ v 97
  c2103 : ¬ v 183 ∨ v 105
  c2106 : ¬ v 184 ∨ v 113
  c2111 : ¬ v 185 ∨ v 87
  c2114 : ¬ v 186 ∨ v 95
  c2115 : v 7 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 ∨ v 185 ∨ v 186
  c2118 : ¬ v 187 ∨ v 56
  c2119 : ¬ v 188 ∨ v 97
  c2122 : ¬ v 189 ∨ v 105
  c2125 : ¬ v 190 ∨ v 113
  c2130 : ¬ v 191 ∨ v 88
  c2131 : ¬ v 192 ∨ v 123
  c2133 : ¬ v 192 ∨ v 96
  c2134 : v 8 ∨ v 187 ∨ v 188 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192
  c2144 : ¬ v 125 ∨ ¬ v 136 ∨ ¬ v 144
  c2156 : ¬ v 193 ∨ ¬ v 121 ∨ v 9
  c2163 : ¬ v 194 ∨ v 98
  c2171 : ¬ v 195 ∨ v 106

structure Input4 (v : Nat → Prop) : Prop where
  c2179 : ¬ v 196 ∨ v 114
  c2187 : ¬ v 197 ∨ v 136
  c2188 : ¬ v 197 ∨ ¬ v 122 ∨ v 9
  c2192 : ¬ v 197 ∨ ¬ v 140 ∨ v 14
  c2195 : ¬ v 198 ∨ v 144
  c2196 : ¬ v 198 ∨ ¬ v 123 ∨ v 9
  c2203 : v 193 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198
  c2205 : ¬ v 199 ∨ ¬ v 121
  c2207 : ¬ v 200 ∨ v 98
  c2210 : ¬ v 201 ∨ v 106
  c2213 : ¬ v 202 ∨ v 114
  c2216 : ¬ v 203 ∨ v 136
  c2218 : ¬ v 203 ∨ v 81
  c2219 : ¬ v 204 ∨ v 144
  c2221 : ¬ v 204 ∨ v 89
  c2222 : v 9 ∨ v 199 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204
  c2224 : ¬ v 205 ∨ ¬ v 126
  c2225 : ¬ v 205 ∨ v 51
  c2226 : ¬ v 206 ∨ v 98
  c2227 : ¬ v 206 ∨ ¬ v 99
  c2229 : ¬ v 207 ∨ v 106
  c2232 : ¬ v 208 ∨ v 114
  c2233 : ¬ v 208 ∨ ¬ v 115
  c2235 : ¬ v 209 ∨ v 136
  c2236 : ¬ v 209 ∨ ¬ v 137
  c2237 : ¬ v 209 ∨ v 83
  c2238 : ¬ v 210 ∨ v 144
  c2239 : ¬ v 210 ∨ ¬ v 145
  c2240 : ¬ v 210 ∨ v 91
  c2241 : v 11 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209 ∨ v 210
  c2243 : ¬ v 211 ∨ ¬ v 127
  c2244 : ¬ v 211 ∨ v 52
  c2245 : ¬ v 212 ∨ v 98
  c2246 : ¬ v 212 ∨ ¬ v 100
  c2248 : ¬ v 213 ∨ v 106
  c2251 : ¬ v 214 ∨ v 114
  c2254 : ¬ v 215 ∨ v 136
  c2255 : ¬ v 215 ∨ ¬ v 138
  c2256 : ¬ v 215 ∨ v 84
  c2257 : ¬ v 216 ∨ v 144
  c2258 : ¬ v 216 ∨ ¬ v 146
  c2259 : ¬ v 216 ∨ v 92
  c2260 : v 12 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214 ∨ v 215 ∨ v 216
  c2263 : ¬ v 217 ∨ v 53
  c2264 : ¬ v 218 ∨ v 98
  c2267 : ¬ v 219 ∨ v 106
  c2268 : ¬ v 219 ∨ ¬ v 109
  c2270 : ¬ v 220 ∨ v 114
  c2273 : ¬ v 221 ∨ v 136
  c2275 : ¬ v 221 ∨ v 85
  c2276 : ¬ v 222 ∨ v 144
  c2278 : ¬ v 222 ∨ v 93
  c2279 : v 13 ∨ v 217 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221 ∨ v 222
  c2301 : ¬ v 229 ∨ v 55
  c2302 : ¬ v 230 ∨ v 98
  c2305 : ¬ v 231 ∨ v 106
  c2308 : ¬ v 232 ∨ v 114
  c2311 : ¬ v 233 ∨ v 136
  c2313 : ¬ v 233 ∨ v 87
  c2314 : ¬ v 234 ∨ v 144
  c2316 : ¬ v 234 ∨ v 95
  c2317 : v 15 ∨ v 229 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234
  c2320 : ¬ v 235 ∨ v 56
  c2321 : ¬ v 236 ∨ v 98
  c2324 : ¬ v 237 ∨ v 106
  c2327 : ¬ v 238 ∨ v 114
  c2330 : ¬ v 239 ∨ v 136
  c2332 : ¬ v 239 ∨ v 88
  c2333 : ¬ v 240 ∨ v 144
  c2335 : ¬ v 240 ∨ v 96
  c2336 : v 16 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239 ∨ v 240
  c2343 : ¬ v 126 ∨ ¬ v 107 ∨ ¬ v 145
  c2344 : ¬ v 126 ∨ ¬ v 115 ∨ ¬ v 137
  c2346 : ¬ v 126 ∨ ¬ v 137 ∨ ¬ v 145
  c2358 : ¬ v 241 ∨ ¬ v 121 ∨ v 17
  c2359 : ¬ v 241 ∨ ¬ v 125 ∨ v 18
  c2365 : ¬ v 242 ∨ v 99
  c2373 : ¬ v 243 ∨ v 107
  c2381 : ¬ v 244 ∨ v 115
  c2389 : ¬ v 245 ∨ v 137

structure Input5 (v : Nat → Prop) : Prop where
  c2390 : ¬ v 245 ∨ ¬ v 122 ∨ v 17
  c2393 : ¬ v 245 ∨ ¬ v 139 ∨ v 21
  c2394 : ¬ v 245 ∨ ¬ v 140 ∨ v 22
  c2397 : ¬ v 246 ∨ v 145
  c2399 : ¬ v 246 ∨ ¬ v 144 ∨ v 18
  c2405 : v 241 ∨ v 242 ∨ v 243 ∨ v 244 ∨ v 245 ∨ v 246
  c2407 : ¬ v 247 ∨ ¬ v 121
  c2409 : ¬ v 248 ∨ v 99
  c2412 : ¬ v 249 ∨ v 107
  c2415 : ¬ v 250 ∨ v 115
  c2418 : ¬ v 251 ∨ v 137
  c2420 : ¬ v 251 ∨ v 81
  c2421 : ¬ v 252 ∨ v 145
  c2422 : ¬ v 252 ∨ ¬ v 123
  c2423 : ¬ v 252 ∨ v 89
  c2424 : v 17 ∨ v 247 ∨ v 248 ∨ v 249 ∨ v 250 ∨ v 251 ∨ v 252
  c2425 : ¬ v 253 ∨ v 126
  c2426 : ¬ v 253 ∨ ¬ v 125
  c2428 : ¬ v 254 ∨ v 99
  c2431 : ¬ v 255 ∨ v 107
  c2432 : ¬ v 255 ∨ ¬ v 106
  c2434 : ¬ v 256 ∨ v 115
  c2435 : ¬ v 256 ∨ ¬ v 114
  c2437 : ¬ v 257 ∨ v 137
  c2438 : ¬ v 257 ∨ ¬ v 136
  c2439 : ¬ v 257 ∨ v 82
  c2440 : ¬ v 258 ∨ v 145
  c2441 : ¬ v 258 ∨ ¬ v 144
  c2442 : ¬ v 258 ∨ v 90
  c2443 : v 18 ∨ v 253 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258
  c2444 : ¬ v 259 ∨ v 126
  c2445 : ¬ v 259 ∨ ¬ v 127
  c2446 : ¬ v 259 ∨ v 52
  c2447 : ¬ v 260 ∨ v 99
  c2448 : ¬ v 260 ∨ ¬ v 100
  c2450 : ¬ v 261 ∨ v 107
  c2453 : ¬ v 262 ∨ v 115
  c2456 : ¬ v 263 ∨ v 137
  c2457 : ¬ v 263 ∨ ¬ v 138
  c2458 : ¬ v 263 ∨ v 84
  c2459 : ¬ v 264 ∨ v 145
  c2460 : ¬ v 264 ∨ ¬ v 146
  c2461 : ¬ v 264 ∨ v 92
  c2462 : v 20 ∨ v 259 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264
  c2464 : ¬ v 265 ∨ ¬ v 128
  c2465 : ¬ v 265 ∨ v 53
  c2466 : ¬ v 266 ∨ v 99
  c2469 : ¬ v 267 ∨ v 107
  c2470 : ¬ v 267 ∨ ¬ v 109
  c2472 : ¬ v 268 ∨ v 115
  c2473 : ¬ v 268 ∨ ¬ v 117
  c2475 : ¬ v 269 ∨ v 137
  c2477 : ¬ v 269 ∨ v 85
  c2478 : ¬ v 270 ∨ v 145
  c2480 : ¬ v 270 ∨ v 93
  c2481 : v 21 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269 ∨ v 270
  c2483 : ¬ v 271 ∨ ¬ v 129
  c2485 : ¬ v 272 ∨ v 99
  c2488 : ¬ v 273 ∨ v 107
  c2491 : ¬ v 274 ∨ v 115
  c2496 : ¬ v 275 ∨ v 86
  c2497 : ¬ v 276 ∨ v 145
  c2499 : ¬ v 276 ∨ v 94
  c2500 : v 22 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276
  c2503 : ¬ v 277 ∨ v 55
  c2504 : ¬ v 278 ∨ v 99
  c2507 : ¬ v 279 ∨ v 107
  c2510 : ¬ v 280 ∨ v 115
  c2513 : ¬ v 281 ∨ v 137
  c2515 : ¬ v 281 ∨ v 87
  c2516 : ¬ v 282 ∨ v 145
  c2518 : ¬ v 282 ∨ v 95
  c2519 : v 23 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280 ∨ v 281 ∨ v 282
  c2522 : ¬ v 283 ∨ v 56
  c2523 : ¬ v 284 ∨ v 99
  c2526 : ¬ v 285 ∨ v 107
  c2529 : ¬ v 286 ∨ v 115
  c2532 : ¬ v 287 ∨ v 137
  c2534 : ¬ v 287 ∨ v 88
  c2535 : ¬ v 288 ∨ v 145

structure Input6 (v : Nat → Prop) : Prop where
  c2537 : ¬ v 288 ∨ v 96
  c2538 : v 24 ∨ v 283 ∨ v 284 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288
  c2548 : ¬ v 127 ∨ ¬ v 138 ∨ ¬ v 146
  c2560 : ¬ v 289 ∨ ¬ v 121 ∨ v 25
  c2561 : ¬ v 289 ∨ ¬ v 125 ∨ v 26
  c2562 : ¬ v 289 ∨ ¬ v 126 ∨ v 27
  c2567 : ¬ v 290 ∨ v 100
  c2575 : ¬ v 291 ∨ v 108
  c2583 : ¬ v 292 ∨ v 116
  c2591 : ¬ v 293 ∨ v 138
  c2602 : ¬ v 294 ∨ ¬ v 145 ∨ v 27
  c2603 : ¬ v 294 ∨ ¬ v 147 ∨ v 29
  c2604 : ¬ v 294 ∨ ¬ v 148 ∨ v 30
  c2607 : v 289 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293 ∨ v 294
  c2608 : ¬ v 295 ∨ v 127
  c2609 : ¬ v 295 ∨ ¬ v 121
  c2611 : ¬ v 296 ∨ v 100
  c2612 : ¬ v 296 ∨ ¬ v 97
  c2613 : ¬ v 296 ∨ v 57
  c2614 : ¬ v 297 ∨ v 108
  c2617 : ¬ v 298 ∨ v 116
  c2620 : ¬ v 299 ∨ v 138
  c2622 : ¬ v 299 ∨ v 81
  c2623 : ¬ v 300 ∨ v 146
  c2625 : ¬ v 300 ∨ v 89
  c2626 : v 25 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299 ∨ v 300
  c2627 : ¬ v 301 ∨ v 127
  c2628 : ¬ v 301 ∨ ¬ v 125
  c2630 : ¬ v 302 ∨ v 100
  c2633 : ¬ v 303 ∨ v 108
  c2634 : ¬ v 303 ∨ ¬ v 106
  c2636 : ¬ v 304 ∨ v 116
  c2639 : ¬ v 305 ∨ v 138
  c2640 : ¬ v 305 ∨ ¬ v 136
  c2641 : ¬ v 305 ∨ v 82
  c2642 : ¬ v 306 ∨ v 146
  c2644 : ¬ v 306 ∨ v 90
  c2645 : v 26 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 ∨ v 305 ∨ v 306
  c2646 : ¬ v 307 ∨ v 127
  c2647 : ¬ v 307 ∨ ¬ v 126
  c2649 : ¬ v 308 ∨ v 100
  c2651 : ¬ v 308 ∨ v 59
  c2652 : ¬ v 309 ∨ v 108
  c2655 : ¬ v 310 ∨ v 116
  c2658 : ¬ v 311 ∨ v 138
  c2659 : ¬ v 311 ∨ ¬ v 137
  c2660 : ¬ v 311 ∨ v 83
  c2661 : ¬ v 312 ∨ v 146
  c2662 : ¬ v 312 ∨ ¬ v 145
  c2663 : ¬ v 312 ∨ v 91
  c2664 : v 27 ∨ v 307 ∨ v 308 ∨ v 309 ∨ v 310 ∨ v 311 ∨ v 312
  c2665 : ¬ v 313 ∨ v 127
  c2666 : ¬ v 313 ∨ ¬ v 128
  c2667 : ¬ v 313 ∨ v 53
  c2668 : ¬ v 314 ∨ v 100
  c2670 : ¬ v 314 ∨ v 61
  c2671 : ¬ v 315 ∨ v 108
  c2672 : ¬ v 315 ∨ ¬ v 109
  c2674 : ¬ v 316 ∨ v 116
  c2677 : ¬ v 317 ∨ v 138
  c2679 : ¬ v 317 ∨ v 85
  c2682 : ¬ v 318 ∨ v 93
  c2683 : v 29 ∨ v 313 ∨ v 314 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318
  c2684 : ¬ v 319 ∨ v 127
  c2685 : ¬ v 319 ∨ ¬ v 129
  c2687 : ¬ v 320 ∨ v 100
  c2689 : ¬ v 320 ∨ v 62
  c2690 : ¬ v 321 ∨ v 108
  c2693 : ¬ v 322 ∨ v 116
  c2694 : ¬ v 322 ∨ ¬ v 118
  c2698 : ¬ v 323 ∨ v 86
  c2701 : ¬ v 324 ∨ v 94
  c2702 : v 30 ∨ v 319 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324
  c2703 : ¬ v 325 ∨ v 127
  c2705 : ¬ v 325 ∨ v 55
  c2706 : ¬ v 326 ∨ v 100
  c2708 : ¬ v 326 ∨ v 63
  c2709 : ¬ v 327 ∨ v 108
  c2712 : ¬ v 328 ∨ v 116
  c2715 : ¬ v 329 ∨ v 138

structure Input7 (v : Nat → Prop) : Prop where
  c2717 : ¬ v 329 ∨ v 87
  c2718 : ¬ v 330 ∨ v 146
  c2720 : ¬ v 330 ∨ v 95
  c2721 : v 31 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328 ∨ v 329 ∨ v 330
  c2722 : ¬ v 331 ∨ v 127
  c2724 : ¬ v 331 ∨ v 56
  c2725 : ¬ v 332 ∨ v 100
  c2727 : ¬ v 332 ∨ v 64
  c2728 : ¬ v 333 ∨ v 108
  c2731 : ¬ v 334 ∨ v 116
  c2734 : ¬ v 335 ∨ v 138
  c2736 : ¬ v 335 ∨ v 88
  c2739 : ¬ v 336 ∨ v 96
  c2740 : v 32 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336
  c2750 : ¬ v 128 ∨ ¬ v 139 ∨ ¬ v 147
  c2756 : ¬ v 101 ∨ ¬ v 139 ∨ ¬ v 147
  c2810 : ¬ v 343 ∨ v 128
  c2811 : ¬ v 343 ∨ ¬ v 121
  c2813 : ¬ v 344 ∨ v 101
  c2814 : ¬ v 344 ∨ ¬ v 97
  c2815 : ¬ v 344 ∨ v 57
  c2816 : ¬ v 345 ∨ v 109
  c2818 : ¬ v 345 ∨ v 65
  c2819 : ¬ v 346 ∨ v 117
  c2820 : ¬ v 346 ∨ ¬ v 113
  c2822 : ¬ v 347 ∨ v 139
  c2824 : ¬ v 347 ∨ v 81
  c2825 : ¬ v 348 ∨ v 147
  c2827 : ¬ v 348 ∨ v 89
  c2828 : v 33 ∨ v 343 ∨ v 344 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348
  c2829 : ¬ v 349 ∨ v 128
  c2830 : ¬ v 349 ∨ ¬ v 125
  c2832 : ¬ v 350 ∨ v 101
  c2834 : ¬ v 350 ∨ v 58
  c2835 : ¬ v 351 ∨ v 109
  c2836 : ¬ v 351 ∨ ¬ v 106
  c2838 : ¬ v 352 ∨ v 117
  c2841 : ¬ v 353 ∨ v 139
  c2843 : ¬ v 353 ∨ v 82
  c2844 : ¬ v 354 ∨ v 147
  c2846 : ¬ v 354 ∨ v 90
  c2847 : v 34 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354
  c2848 : ¬ v 355 ∨ v 128
  c2849 : ¬ v 355 ∨ ¬ v 126
  c2851 : ¬ v 356 ∨ v 101
  c2853 : ¬ v 356 ∨ v 59
  c2854 : ¬ v 357 ∨ v 109
  c2855 : ¬ v 357 ∨ ¬ v 107
  c2856 : ¬ v 357 ∨ v 67
  c2857 : ¬ v 358 ∨ v 117
  c2858 : ¬ v 358 ∨ ¬ v 115
  c2860 : ¬ v 359 ∨ v 139
  c2861 : ¬ v 359 ∨ ¬ v 137
  c2862 : ¬ v 359 ∨ v 83
  c2863 : ¬ v 360 ∨ v 147
  c2864 : ¬ v 360 ∨ ¬ v 145
  c2865 : ¬ v 360 ∨ v 91
  c2866 : v 35 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 ∨ v 360
  c2867 : ¬ v 361 ∨ v 128
  c2868 : ¬ v 361 ∨ ¬ v 127
  c2870 : ¬ v 362 ∨ v 101
  c2872 : ¬ v 362 ∨ v 60
  c2873 : ¬ v 363 ∨ v 109
  c2875 : ¬ v 363 ∨ v 68
  c2876 : ¬ v 364 ∨ v 117
  c2879 : ¬ v 365 ∨ v 139
  c2880 : ¬ v 365 ∨ ¬ v 138
  c2881 : ¬ v 365 ∨ v 84
  c2882 : ¬ v 366 ∨ v 147
  c2883 : ¬ v 366 ∨ ¬ v 146
  c2884 : ¬ v 366 ∨ v 92
  c2885 : v 36 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 ∨ v 365 ∨ v 366
  c2886 : ¬ v 367 ∨ v 128
  c2889 : ¬ v 368 ∨ v 101
  c2892 : ¬ v 369 ∨ v 109
  c2895 : ¬ v 370 ∨ v 117
  c2899 : ¬ v 371 ∨ ¬ v 140
  c2900 : ¬ v 371 ∨ v 86
  c2902 : ¬ v 372 ∨ ¬ v 148
  c2903 : ¬ v 372 ∨ v 94

structure Input8 (v : Nat → Prop) : Prop where
  c2904 : v 38 ∨ v 367 ∨ v 368 ∨ v 369 ∨ v 370 ∨ v 371 ∨ v 372
  c2905 : ¬ v 373 ∨ v 128
  c2908 : ¬ v 374 ∨ v 101
  c2911 : ¬ v 375 ∨ v 109
  c2914 : ¬ v 376 ∨ v 117
  c2919 : ¬ v 377 ∨ v 87
  c2922 : ¬ v 378 ∨ v 95
  c2923 : v 39 ∨ v 373 ∨ v 374 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378
  c2924 : ¬ v 379 ∨ v 128
  c2927 : ¬ v 380 ∨ v 101
  c2930 : ¬ v 381 ∨ v 109
  c2932 : ¬ v 381 ∨ v 72
  c2933 : ¬ v 382 ∨ v 117
  c2938 : ¬ v 383 ∨ v 88
  c2941 : ¬ v 384 ∨ v 96
  c2942 : v 40 ∨ v 379 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384
  c2944 : ¬ v 129 ∨ ¬ v 102 ∨ ¬ v 118
  c2951 : ¬ v 129 ∨ ¬ v 118 ∨ ¬ v 148
  c2956 : ¬ v 102 ∨ ¬ v 118 ∨ ¬ v 140
  c2957 : ¬ v 102 ∨ ¬ v 118 ∨ ¬ v 148
  c2959 : ¬ v 110 ∨ ¬ v 118 ∨ ¬ v 140
  c2962 : ¬ v 118 ∨ ¬ v 140 ∨ ¬ v 148
  c3012 : ¬ v 391 ∨ v 129
  c3013 : ¬ v 391 ∨ ¬ v 121
  c3015 : ¬ v 392 ∨ v 102
  c3016 : ¬ v 392 ∨ ¬ v 97
  c3018 : ¬ v 393 ∨ v 110
  c3019 : ¬ v 393 ∨ ¬ v 105
  c3020 : ¬ v 393 ∨ v 65
  c3021 : ¬ v 394 ∨ v 118
  c3022 : ¬ v 394 ∨ ¬ v 113
  c3023 : ¬ v 394 ∨ v 73
  c3024 : ¬ v 395 ∨ v 140
  c3025 : ¬ v 395 ∨ ¬ v 122
  c3026 : ¬ v 395 ∨ v 81
  c3027 : ¬ v 396 ∨ v 148
  c3029 : ¬ v 396 ∨ v 89
  c3030 : v 41 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394 ∨ v 395 ∨ v 396
  c3031 : ¬ v 397 ∨ v 129
  c3032 : ¬ v 397 ∨ ¬ v 125
  c3034 : ¬ v 398 ∨ v 102
  c3037 : ¬ v 399 ∨ v 110
  c3039 : ¬ v 399 ∨ v 66
  c3040 : ¬ v 400 ∨ v 118
  c3042 : ¬ v 400 ∨ v 74
  c3045 : ¬ v 401 ∨ v 82
  c3046 : ¬ v 402 ∨ v 148
  c3048 : ¬ v 402 ∨ v 90
  c3049 : v 42 ∨ v 397 ∨ v 398 ∨ v 399 ∨ v 400 ∨ v 401 ∨ v 402
  c3050 : ¬ v 403 ∨ v 129
  c3051 : ¬ v 403 ∨ ¬ v 126
  c3053 : ¬ v 404 ∨ v 102
  c3056 : ¬ v 405 ∨ v 110
  c3058 : ¬ v 405 ∨ v 67
  c3059 : ¬ v 406 ∨ v 118
  c3060 : ¬ v 406 ∨ ¬ v 115
  c3061 : ¬ v 406 ∨ v 75
  c3062 : ¬ v 407 ∨ v 140
  c3063 : ¬ v 407 ∨ ¬ v 137
  c3064 : ¬ v 407 ∨ v 83
  c3065 : ¬ v 408 ∨ v 148
  c3066 : ¬ v 408 ∨ ¬ v 145
  c3067 : ¬ v 408 ∨ v 91
  c3068 : v 43 ∨ v 403 ∨ v 404 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408
  c3069 : ¬ v 409 ∨ v 129
  c3070 : ¬ v 409 ∨ ¬ v 127
  c3072 : ¬ v 410 ∨ v 102
  c3075 : ¬ v 411 ∨ v 110
  c3077 : ¬ v 411 ∨ v 68
  c3078 : ¬ v 412 ∨ v 118
  c3079 : ¬ v 412 ∨ ¬ v 116
  c3080 : ¬ v 412 ∨ v 76
  c3081 : ¬ v 413 ∨ v 140
  c3082 : ¬ v 413 ∨ ¬ v 138
  c3083 : ¬ v 413 ∨ v 84
  c3084 : ¬ v 414 ∨ v 148
  c3085 : ¬ v 414 ∨ ¬ v 146
  c3086 : ¬ v 414 ∨ v 92
  c3087 : v 44 ∨ v 409 ∨ v 410 ∨ v 411 ∨ v 412 ∨ v 413 ∨ v 414
  c3088 : ¬ v 415 ∨ v 129

structure Input9 (v : Nat → Prop) : Prop where
  c3089 : ¬ v 415 ∨ ¬ v 128
  c3091 : ¬ v 416 ∨ v 102
  c3094 : ¬ v 417 ∨ v 110
  c3096 : ¬ v 417 ∨ v 69
  c3097 : ¬ v 418 ∨ v 118
  c3098 : ¬ v 418 ∨ ¬ v 117
  c3099 : ¬ v 418 ∨ v 77
  c3100 : ¬ v 419 ∨ v 140
  c3101 : ¬ v 419 ∨ ¬ v 139
  c3102 : ¬ v 419 ∨ v 85
  c3103 : ¬ v 420 ∨ v 148
  c3104 : ¬ v 420 ∨ ¬ v 147
  c3105 : ¬ v 420 ∨ v 93
  c3106 : v 45 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418 ∨ v 419 ∨ v 420
  c3107 : ¬ v 421 ∨ v 129
  c3110 : ¬ v 422 ∨ v 102
  c3113 : ¬ v 423 ∨ v 110
  c3115 : ¬ v 423 ∨ v 71
  c3116 : ¬ v 424 ∨ v 118
  c3118 : ¬ v 424 ∨ v 79
  c3119 : ¬ v 425 ∨ v 140
  c3121 : ¬ v 425 ∨ v 87
  c3122 : ¬ v 426 ∨ v 148
  c3124 : ¬ v 426 ∨ v 95
  c3125 : v 47 ∨ v 421 ∨ v 422 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426
  c3126 : ¬ v 427 ∨ v 129
  c3129 : ¬ v 428 ∨ v 102
  c3132 : ¬ v 429 ∨ v 110
  c3134 : ¬ v 429 ∨ v 72
  c3135 : ¬ v 430 ∨ v 118
  c3137 : ¬ v 430 ∨ v 80
  c3138 : ¬ v 431 ∨ v 140
  c3140 : ¬ v 431 ∨ v 88
  c3141 : ¬ v 432 ∨ v 148
  c3143 : ¬ v 432 ∨ v 96
  c3144 : v 48 ∨ v 427 ∨ v 428 ∨ v 429 ∨ v 430 ∨ v 431 ∨ v 432
  c3145 : ¬ v 125 ∨ v 121
  c3147 : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 98 ∨ v 97
  c3150 : ¬ v 121 ∨ ¬ v 125 ∨ v 97 ∨ v 98 ∨ ¬ v 106 ∨ v 105
  c3156 : ¬ v 121 ∨ ¬ v 125 ∨ v 97 ∨ v 98 ∨ v 105 ∨ v 106 ∨ ¬ v 114 ∨ v 113
  c3168 : ¬ v 121 ∨ ¬ v 125 ∨ v 97 ∨ v 98 ∨ v 105 ∨ v 106 ∨ v 113 ∨ v 114 ∨ ¬ v 136 ∨ v 122
  c3176 : ¬ v 126 ∨ v 125
  c3177 : v 125 ∨ v 126 ∨ ¬ v 99 ∨ v 98
  c3178 : ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 99 ∨ v 98
  c3181 : ¬ v 125 ∨ ¬ v 126 ∨ v 98 ∨ v 99 ∨ ¬ v 107 ∨ v 106
  c3187 : ¬ v 125 ∨ ¬ v 126 ∨ v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ ¬ v 115 ∨ v 114
  c3199 : ¬ v 125 ∨ ¬ v 126 ∨ v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ v 114 ∨ v 115 ∨ ¬ v 137 ∨ v 136
  c3207 : ¬ v 127 ∨ v 126
  c3208 : v 126 ∨ v 127 ∨ ¬ v 100 ∨ v 99
  c3209 : ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 100 ∨ v 99
  c3210 : v 126 ∨ v 127 ∨ v 99 ∨ v 100 ∨ ¬ v 108 ∨ v 107
  c3212 : ¬ v 126 ∨ ¬ v 127 ∨ v 99 ∨ v 100 ∨ ¬ v 108 ∨ v 107
  c3218 : ¬ v 126 ∨ ¬ v 127 ∨ v 99 ∨ v 100 ∨ v 107 ∨ v 108 ∨ ¬ v 116 ∨ v 115
  c3230 : ¬ v 126 ∨ ¬ v 127 ∨ v 99 ∨ v 100 ∨ v 107 ∨ v 108 ∨ v 115 ∨ v 116 ∨ ¬ v 138 ∨ v 137
  c3238 : ¬ v 128 ∨ v 127
  c3239 : v 127 ∨ v 128 ∨ ¬ v 101 ∨ v 100
  c3240 : ¬ v 127 ∨ ¬ v 128 ∨ ¬ v 101 ∨ v 100
  c3241 : v 127 ∨ v 128 ∨ v 100 ∨ v 101 ∨ ¬ v 109 ∨ v 108
  c3243 : ¬ v 127 ∨ ¬ v 128 ∨ v 100 ∨ v 101 ∨ ¬ v 109 ∨ v 108
  c3245 : v 127 ∨ v 128 ∨ v 100 ∨ v 101 ∨ v 108 ∨ v 109 ∨ ¬ v 117 ∨ v 116
  c3249 : ¬ v 127 ∨ ¬ v 128 ∨ v 100 ∨ v 101 ∨ v 108 ∨ v 109 ∨ ¬ v 117 ∨ v 116
  c3261 : ¬ v 127 ∨ ¬ v 128 ∨ v 100 ∨ v 101 ∨ v 108 ∨ v 109 ∨ v 116 ∨ v 117 ∨ ¬ v 139 ∨ v 138
  c3269 : ¬ v 129 ∨ v 128
  c3270 : v 128 ∨ v 129 ∨ ¬ v 102 ∨ v 101
  c3272 : v 128 ∨ v 129 ∨ v 101 ∨ v 102 ∨ ¬ v 110 ∨ v 109
  c3274 : ¬ v 128 ∨ ¬ v 129 ∨ v 101 ∨ v 102 ∨ ¬ v 110 ∨ v 109
  c3276 : v 128 ∨ v 129 ∨ v 101 ∨ v 102 ∨ v 109 ∨ v 110 ∨ ¬ v 118 ∨ v 117
  c3280 : ¬ v 128 ∨ ¬ v 129 ∨ v 101 ∨ v 102 ∨ v 109 ∨ v 110 ∨ ¬ v 118 ∨ v 117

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
theorem neg44x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p0 := fun z => h (Or.inl z)
theorem neg44x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p1 := fun z => h (Or.inr (Or.inl z))
theorem neg44x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p2 := fun z => h (Or.inr (Or.inr (Or.inl z)))
theorem neg44x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p3 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))
theorem neg44x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p4 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))
theorem neg44x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p5 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))
theorem neg44x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p6 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))
theorem neg44x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p7 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))
theorem neg44x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p8 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))
theorem neg44x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p9 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))
theorem neg44x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p10 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))
theorem neg44x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p11 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))
theorem neg44x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p12 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))
theorem neg44x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p13 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))
theorem neg44x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p14 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))
theorem neg44x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p15 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))
theorem neg44x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p16 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))
theorem neg44x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p17 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))
theorem neg44x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p18 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))
theorem neg44x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p19 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))
theorem neg44x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p20 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))
theorem neg44x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p21 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))
theorem neg44x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p22 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))
theorem neg44x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p23 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))
theorem neg44x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p24 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))
theorem neg44x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p25 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))
theorem neg44x26 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p26 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))
theorem neg44x27 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p27 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))
theorem neg44x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p28 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))
theorem neg44x29 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p29 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))
theorem neg44x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p30 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))
theorem neg44x31 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p31 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))
theorem neg44x32 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p32 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))
theorem neg44x33 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p33 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))
theorem neg44x34 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p34 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))
theorem neg44x35 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p35 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))
theorem neg44x36 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p36 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))
theorem neg44x37 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p37 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))
theorem neg44x38 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p38 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))
theorem neg44x39 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p39 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))
theorem neg44x40 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p40 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))
theorem neg44x41 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p41 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z))))))))))))))))))))))))))))))))))))))))))
theorem neg44x42 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p42 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl z)))))))))))))))))))))))))))))))))))))))))))
theorem neg44x43 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42 p43 : Prop} (h : ¬ (p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30 ∨ p31 ∨ p32 ∨ p33 ∨ p34 ∨ p35 ∨ p36 ∨ p37 ∨ p38 ∨ p39 ∨ p40 ∨ p41 ∨ p42 ∨ p43)) : ¬ p43 := fun z => h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr z)))))))))))))))))))))))))))))))))))))))))))
theorem i44 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 8 := h.g0.c44
theorem i45 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 8 := h.g0.c45
theorem i146 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c146
theorem i149 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 24 := h.g0.c149
theorem i166 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c166
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c186
theorem i187 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 23 := h.g0.c187
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 := h.g0.c212
theorem i213 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 30 := h.g0.c213
theorem i214 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 31 := h.g0.c214
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c250
theorem i297 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 38 := h.g0.c297
theorem i335 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 40 := h.g0.c335
theorem i345 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 40 := h.g0.c345
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 := h.g0.c352
theorem i354 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 47 := h.g0.c354
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c356
theorem i358 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 47 := h.g0.c358
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c359
theorem i361 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c361
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c362
theorem i368 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 47 := h.g0.c368
theorem i369 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c369
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c372
theorem i377 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c377
theorem i378 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c378
theorem i381 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c381
theorem i384 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c384
theorem i386 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c386
theorem i389 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c389
theorem i391 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c391
theorem i397 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c397
theorem i407 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 := h.g0.c407
theorem i408 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c408
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c411
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c414
theorem i418 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 48 := h.g0.c418
theorem i546 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 11 ∨ ¬ v 12 := h.g0.c546
theorem i547 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 13 := h.g0.c547
theorem i549 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 15 := h.g0.c549
theorem i550 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 11 ∨ ¬ v 16 := h.g0.c550
theorem i569 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 4 ∨ ¬ v 18 ∨ ¬ v 20 := h.g0.c569
theorem i570 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 18 ∨ ¬ v 21 := h.g0.c570
theorem i572 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 18 ∨ ¬ v 23 := h.g0.c572
theorem i573 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 8 ∨ ¬ v 18 ∨ ¬ v 24 := h.g0.c573
theorem i596 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 26 ∨ ¬ v 27 := h.g0.c596
theorem i652 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 42 ∨ ¬ v 43 := h.g0.c652
theorem i661 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 43 ∨ ¬ v 47 := h.g0.c661
theorem i764 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 74 ∨ ¬ v 75 := h.g0.c764
theorem i770 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 75 ∨ ¬ v 76 := h.g0.c770
theorem i773 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 7 ∨ ¬ v 75 ∨ ¬ v 79 := h.g0.c773
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 17 ∨ ¬ v 20 := h.g0.c787
theorem i788 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 17 ∨ ¬ v 21 := h.g0.c788
theorem i790 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 17 ∨ ¬ v 23 := h.g0.c790
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 24 := h.g0.c791
theorem i803 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c803
theorem i804 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 22 := h.g0.c804
theorem i805 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 23 := h.g0.c805
theorem i806 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 24 := h.g0.c806
theorem i814 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 25 ∨ ¬ v 27 := h.g0.c814
theorem i829 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 27 ∨ ¬ v 31 := h.g0.c829
theorem i842 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 33 ∨ ¬ v 35 := h.g0.c842
theorem i843 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 36 := h.g0.c843
theorem i854 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 35 ∨ ¬ v 36 := h.g0.c854
theorem i870 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 43 := h.g0.c870
theorem i871 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 41 ∨ ¬ v 44 := h.g0.c871
theorem i882 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 44 := h.g0.c882
theorem i926 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 59 := h.g0.c926
theorem i927 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 60 := h.g0.c927
theorem i938 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 59 ∨ ¬ v 60 := h.g0.c938
theorem i954 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 65 ∨ ¬ v 67 := h.g0.c954
theorem i982 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 73 ∨ ¬ v 75 := h.g0.c982
theorem i983 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 73 ∨ ¬ v 76 := h.g0.c983
theorem i994 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 75 ∨ ¬ v 76 := h.g0.c994
theorem i1009 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 25 ∨ ¬ v 26 := h.g0.c1009
theorem i1012 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 25 ∨ ¬ v 29 := h.g0.c1012
theorem i1014 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 31 := h.g0.c1014
theorem i1015 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 32 := h.g0.c1015
theorem i1018 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 29 := h.g0.c1018
theorem i1020 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 31 := h.g0.c1020
theorem i1021 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 32 := h.g1.c1021
theorem i1037 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 33 ∨ ¬ v 34 := h.g1.c1037
theorem i1039 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 36 := h.g1.c1039
theorem i1045 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 34 ∨ ¬ v 36 := h.g1.c1045
theorem i1065 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 41 ∨ ¬ v 42 := h.g1.c1065
theorem i1067 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 41 ∨ ¬ v 44 := h.g1.c1067
theorem i1070 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 41 ∨ ¬ v 47 := h.g1.c1070
theorem i1071 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 24 ∨ ¬ v 41 ∨ ¬ v 48 := h.g1.c1071
theorem i1073 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 42 ∨ ¬ v 44 := h.g1.c1073
theorem i1074 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 42 ∨ ¬ v 45 := h.g1.c1074
theorem i1077 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 24 ∨ ¬ v 42 ∨ ¬ v 48 := h.g1.c1077
theorem i1083 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 45 := h.g1.c1083
theorem i1086 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 48 := h.g1.c1086
theorem i1121 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 57 ∨ ¬ v 58 := h.g1.c1121
theorem i1129 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 58 ∨ ¬ v 60 := h.g1.c1129
theorem i1149 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 65 ∨ ¬ v 66 := h.g1.c1149
theorem i1157 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 66 ∨ ¬ v 68 := h.g1.c1157
theorem i1158 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 66 ∨ ¬ v 69 := h.g1.c1158
theorem i1167 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 68 ∨ ¬ v 69 := h.g1.c1167
theorem i1177 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 73 ∨ ¬ v 74 := h.g1.c1177
theorem i1182 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 23 ∨ ¬ v 73 ∨ ¬ v 79 := h.g1.c1182
theorem i1185 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 74 ∨ ¬ v 76 := h.g1.c1185
theorem i1186 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 74 ∨ ¬ v 77 := h.g1.c1186
theorem i1195 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 76 ∨ ¬ v 77 := h.g1.c1195
theorem i1205 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 33 ∨ ¬ v 34 := h.g1.c1205
theorem i1206 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 33 ∨ ¬ v 35 := h.g1.c1206
theorem i1211 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 40 := h.g1.c1211
theorem i1212 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c1212
theorem i1222 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 40 := h.g1.c1222
theorem i1233 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 41 ∨ ¬ v 42 := h.g1.c1233
theorem i1234 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 41 ∨ ¬ v 43 := h.g1.c1234
theorem i1236 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 29 ∨ ¬ v 41 ∨ ¬ v 45 := h.g1.c1236
theorem i1239 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 41 ∨ ¬ v 48 := h.g1.c1239
theorem i1240 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 42 ∨ ¬ v 43 := h.g1.c1240
theorem i1242 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 42 ∨ ¬ v 45 := h.g1.c1242
theorem i1247 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 43 ∨ ¬ v 45 := h.g1.c1247
theorem i1250 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 48 := h.g1.c1250
theorem i1283 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 53 ∨ ¬ v 54 := h.g1.c1283
theorem i1284 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 53 ∨ ¬ v 55 := h.g1.c1284
theorem i1286 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55 := h.g1.c1286
theorem i1289 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 57 ∨ ¬ v 58 := h.g1.c1289
theorem i1290 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 57 ∨ ¬ v 59 := h.g1.c1290
theorem i1296 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 58 ∨ ¬ v 59 := h.g1.c1296
theorem i1317 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 65 ∨ ¬ v 66 := h.g1.c1317
theorem i1323 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 32 ∨ ¬ v 65 ∨ ¬ v 72 := h.g1.c1323
theorem i1324 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 66 ∨ ¬ v 67 := h.g1.c1324
theorem i1331 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 67 ∨ ¬ v 69 := h.g1.c1331
theorem i1334 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 32 ∨ ¬ v 67 ∨ ¬ v 72 := h.g1.c1334
theorem i1352 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 74 ∨ ¬ v 75 := h.g1.c1352
theorem i1359 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 75 ∨ ¬ v 77 := h.g1.c1359
theorem i1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 41 ∨ ¬ v 42 := h.g1.c1373
theorem i1374 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 43 := h.g1.c1374
theorem i1375 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 44 := h.g1.c1375
theorem i1379 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 48 := h.g1.c1379
theorem i1381 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 44 := h.g1.c1381
theorem i1386 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 43 ∨ ¬ v 44 := h.g1.c1386
theorem i1389 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 47 := h.g1.c1389
theorem i1390 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 48 := h.g1.c1390
theorem i1435 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 40 ∨ ¬ v 57 ∨ ¬ v 64 := h.g1.c1435
theorem i1446 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 59 ∨ ¬ v 64 := h.g1.c1446
theorem i1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 65 ∨ ¬ v 68 := h.g1.c1459
theorem i1498 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 75 ∨ ¬ v 76 := h.g1.c1498
theorem i1526 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 51 ∨ ¬ v 52 := h.g1.c1526
theorem i1531 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 52 ∨ ¬ v 53 := h.g1.c1531
theorem i1533 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 47 ∨ ¬ v 52 ∨ ¬ v 55 := h.g1.c1533
theorem i1534 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 56 := h.g1.c1534
theorem i1536 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 55 := h.g1.c1536
theorem i1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 53 ∨ ¬ v 56 := h.g1.c1537
theorem i1540 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 55 ∨ ¬ v 56 := h.g1.c1540
theorem i1543 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 57 ∨ ¬ v 60 := h.g1.c1543
theorem i1547 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 57 ∨ ¬ v 64 := h.g1.c1547
theorem i1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 59 ∨ ¬ v 64 := h.g1.c1558
theorem i1575 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 48 ∨ ¬ v 65 ∨ ¬ v 72 := h.g1.c1575
theorem i1586 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 67 ∨ ¬ v 72 := h.g1.c1586
theorem i1647 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 61 ∨ ¬ v 62 := h.g1.c1647
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 61 ∨ ¬ v 63 := h.g1.c1648
theorem i1650 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c1650
theorem i1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 68 ∨ ¬ v 72 := h.g1.c1674
theorem i1676 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 69 ∨ ¬ v 71 := h.g1.c1676
theorem i1677 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 69 ∨ ¬ v 72 := h.g1.c1677
theorem i1680 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 71 ∨ ¬ v 72 := h.g2.c1680
theorem i1699 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 76 ∨ ¬ v 77 := h.g2.c1699
theorem i1701 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 55 ∨ ¬ v 76 ∨ ¬ v 79 := h.g2.c1701
theorem i1702 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 56 ∨ ¬ v 76 ∨ ¬ v 80 := h.g2.c1702
theorem i1704 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 55 ∨ ¬ v 77 ∨ ¬ v 79 := h.g2.c1704
theorem i1705 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 56 ∨ ¬ v 77 ∨ ¬ v 80 := h.g2.c1705
theorem i1708 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 79 ∨ ¬ v 80 := h.g2.c1708
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 65 ∨ ¬ v 68 := h.g2.c1711
theorem i1715 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 64 ∨ ¬ v 65 ∨ ¬ v 72 := h.g2.c1715
theorem i1726 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 64 ∨ ¬ v 67 ∨ ¬ v 72 := h.g2.c1726
theorem i1793 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 82 := h.g2.c1793
theorem i1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 83 := h.g2.c1794
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 84 := h.g2.c1795
theorem i1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 85 := h.g2.c1796
theorem i1798 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 87 := h.g2.c1798
theorem i1799 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 88 := h.g2.c1799
theorem i1800 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 83 := h.g2.c1800
theorem i1801 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 84 := h.g2.c1801
theorem i1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 85 := h.g2.c1802
theorem i1803 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 86 := h.g2.c1803
theorem i1804 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 87 := h.g2.c1804
theorem i1805 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 88 := h.g2.c1805
theorem i1806 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 84 := h.g2.c1806
theorem i1807 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 85 := h.g2.c1807
theorem i1808 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 86 := h.g2.c1808
theorem i1809 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 87 := h.g2.c1809
theorem i1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 88 := h.g2.c1810
theorem i1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 85 := h.g2.c1811
theorem i1813 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 87 := h.g2.c1813
theorem i1814 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 88 := h.g2.c1814
theorem i1816 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 87 := h.g2.c1816
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 88 := h.g2.c1817
theorem i1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 88 := h.g2.c1820
theorem i1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 := h.g2.c1821
theorem i1822 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 91 := h.g2.c1822
theorem i1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 92 := h.g2.c1823
theorem i1824 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 93 := h.g2.c1824
theorem i1825 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 94 := h.g2.c1825
theorem i1826 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 := h.g2.c1826
theorem i1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 96 := h.g2.c1827
theorem i1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 91 := h.g2.c1828
theorem i1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 92 := h.g2.c1829
theorem i1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 93 := h.g2.c1830
theorem i1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 94 := h.g2.c1831
theorem i1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 := h.g2.c1832
theorem i1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 96 := h.g2.c1833
theorem i1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 92 := h.g2.c1834
theorem i1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 93 := h.g2.c1835
theorem i1837 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 95 := h.g2.c1837
theorem i1838 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 96 := h.g2.c1838
theorem i1839 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 93 := h.g2.c1839
theorem i1841 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 95 := h.g2.c1841
theorem i1842 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 96 := h.g2.c1842
theorem i1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 95 := h.g2.c1844
theorem i1845 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 96 := h.g2.c1845
theorem i1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 96 := h.g2.c1847
theorem i1848 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 := h.g2.c1848
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 := h.g2.c1849
theorem i1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 99 := h.g2.c1850
theorem i1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 100 := h.g2.c1851
theorem i1852 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 101 := h.g2.c1852
theorem i1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 102 := h.g2.c1853
theorem i1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 99 := h.g2.c1856
theorem i1857 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 100 := h.g2.c1857
theorem i1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 100 := h.g2.c1862
theorem i1863 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 101 := h.g2.c1863
theorem i1864 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 102 := h.g2.c1864
theorem i1867 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 101 := h.g2.c1867
theorem i1868 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 102 := h.g2.c1868
theorem i1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 := h.g2.c1871
theorem i1877 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 106 := h.g2.c1877
theorem i1879 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 108 := h.g2.c1879
theorem i1880 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 109 := h.g2.c1880
theorem i1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 110 := h.g2.c1881
theorem i1884 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 107 := h.g2.c1884
theorem i1885 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 108 := h.g2.c1885
theorem i1886 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 109 := h.g2.c1886
theorem i1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 110 := h.g2.c1887
theorem i1890 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 108 := h.g2.c1890
theorem i1891 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 109 := h.g2.c1891
theorem i1892 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 110 := h.g3.c1892
theorem i1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 := h.g3.c1895
theorem i1896 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 := h.g3.c1896
theorem i1899 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 := h.g3.c1899
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 114 := h.g3.c1905
theorem i1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 117 := h.g3.c1908
theorem i1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 113 ∨ ¬ v 118 := h.g3.c1909
theorem i1912 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 115 := h.g3.c1912
theorem i1914 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 117 := h.g3.c1914
theorem i1915 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 118 := h.g3.c1915
theorem i1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 116 := h.g3.c1918
theorem i1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 117 := h.g3.c1919
theorem i1920 (v : Nat → Prop) (h : Inputs v) : ¬ v 115 ∨ ¬ v 118 := h.g3.c1920
theorem i1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 117 := h.g3.c1923
theorem i1924 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 118 := h.g3.c1924
theorem i1927 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 118 := h.g3.c1927
theorem i1942 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 := h.g3.c1942
theorem i2003 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 125 := h.g3.c2003
theorem i2005 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ v 97 := h.g3.c2005
theorem i2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ v 105 := h.g3.c2008
theorem i2011 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 113 := h.g3.c2011
theorem i2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ v 82 := h.g3.c2016
theorem i2017 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 123 := h.g3.c2017
theorem i2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 90 := h.g3.c2019
theorem i2020 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154 ∨ v 155 ∨ v 156 := h.g3.c2020
theorem i2022 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 126 := h.g3.c2022
theorem i2024 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 97 := h.g3.c2024
theorem i2027 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 105 := h.g3.c2027
theorem i2030 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ v 113 := h.g3.c2030
theorem i2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 137 := h.g3.c2034
theorem i2035 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 83 := h.g3.c2035
theorem i2036 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 123 := h.g3.c2036
theorem i2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 145 := h.g3.c2037
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ v 91 := h.g3.c2038
theorem i2039 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 157 ∨ v 158 ∨ v 159 ∨ v 160 ∨ v 161 ∨ v 162 := h.g3.c2039
theorem i2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 127 := h.g3.c2041
theorem i2042 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ v 52 := h.g3.c2042
theorem i2043 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ v 97 := h.g3.c2043
theorem i2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 164 ∨ ¬ v 100 := h.g3.c2044
theorem i2046 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 105 := h.g3.c2046
theorem i2049 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 113 := h.g3.c2049
theorem i2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 84 := h.g3.c2054
theorem i2055 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 123 := h.g3.c2055
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 146 := h.g3.c2056
theorem i2057 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 92 := h.g3.c2057
theorem i2058 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 163 ∨ v 164 ∨ v 165 ∨ v 166 ∨ v 167 ∨ v 168 := h.g3.c2058
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 53 := h.g3.c2061
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 97 := h.g3.c2062
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 109 := h.g3.c2066
theorem i2068 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 113 := h.g3.c2068
theorem i2073 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 85 := h.g3.c2073
theorem i2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 123 := h.g3.c2074
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 93 := h.g3.c2076
theorem i2077 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 169 ∨ v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174 := h.g3.c2077
theorem i2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 54 := h.g3.c2080
theorem i2081 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 97 := h.g3.c2081
theorem i2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 105 := h.g3.c2084
theorem i2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 118 := h.g3.c2088
theorem i2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 86 := h.g3.c2092
theorem i2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 94 := h.g3.c2095
theorem i2096 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179 ∨ v 180 := h.g3.c2096
theorem i2099 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 55 := h.g3.c2099
theorem i2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 97 := h.g3.c2100
theorem i2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 105 := h.g3.c2103
theorem i2106 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 113 := h.g3.c2106
theorem i2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 87 := h.g3.c2111
theorem i2114 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 95 := h.g3.c2114
theorem i2115 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 ∨ v 185 ∨ v 186 := h.g3.c2115
theorem i2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 56 := h.g3.c2118
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 97 := h.g3.c2119
theorem i2122 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 105 := h.g3.c2122
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 113 := h.g3.c2125
theorem i2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 88 := h.g3.c2130
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 123 := h.g3.c2131
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 96 := h.g3.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 187 ∨ v 188 ∨ v 189 ∨ v 190 ∨ v 191 ∨ v 192 := h.g3.c2134
theorem i2144 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 136 ∨ ¬ v 144 := h.g3.c2144
theorem i2156 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 121 ∨ v 9 := h.g3.c2156
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 98 := h.g3.c2163
theorem i2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 106 := h.g3.c2171
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 114 := h.g4.c2179
theorem i2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 136 := h.g4.c2187
theorem i2188 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 122 ∨ v 9 := h.g4.c2188
theorem i2192 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 140 ∨ v 14 := h.g4.c2192
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 144 := h.g4.c2195
theorem i2196 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 123 ∨ v 9 := h.g4.c2196
theorem i2203 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ v 194 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 := h.g4.c2203
theorem i2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 121 := h.g4.c2205
theorem i2207 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 98 := h.g4.c2207
theorem i2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 106 := h.g4.c2210
theorem i2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 114 := h.g4.c2213
theorem i2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 136 := h.g4.c2216
theorem i2218 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 81 := h.g4.c2218
theorem i2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 144 := h.g4.c2219
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 89 := h.g4.c2221
theorem i2222 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 199 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204 := h.g4.c2222
theorem i2224 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 126 := h.g4.c2224
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 51 := h.g4.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 98 := h.g4.c2226
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 99 := h.g4.c2227
theorem i2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 106 := h.g4.c2229
theorem i2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 114 := h.g4.c2232
theorem i2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 115 := h.g4.c2233
theorem i2235 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 136 := h.g4.c2235
theorem i2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 137 := h.g4.c2236
theorem i2237 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 83 := h.g4.c2237
theorem i2238 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 144 := h.g4.c2238
theorem i2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ ¬ v 145 := h.g4.c2239
theorem i2240 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 91 := h.g4.c2240
theorem i2241 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209 ∨ v 210 := h.g4.c2241
theorem i2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ ¬ v 127 := h.g4.c2243
theorem i2244 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 52 := h.g4.c2244
theorem i2245 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 98 := h.g4.c2245
theorem i2246 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ ¬ v 100 := h.g4.c2246
theorem i2248 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 106 := h.g4.c2248
theorem i2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 114 := h.g4.c2251
theorem i2254 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 136 := h.g4.c2254
theorem i2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 138 := h.g4.c2255
theorem i2256 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ v 84 := h.g4.c2256
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 144 := h.g4.c2257
theorem i2258 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 146 := h.g4.c2258
theorem i2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 92 := h.g4.c2259
theorem i2260 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214 ∨ v 215 ∨ v 216 := h.g4.c2260
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 53 := h.g4.c2263
theorem i2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 98 := h.g4.c2264
theorem i2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 106 := h.g4.c2267
theorem i2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 109 := h.g4.c2268
theorem i2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 114 := h.g4.c2270
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 136 := h.g4.c2273
theorem i2275 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 85 := h.g4.c2275
theorem i2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 144 := h.g4.c2276
theorem i2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 93 := h.g4.c2278
theorem i2279 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 217 ∨ v 218 ∨ v 219 ∨ v 220 ∨ v 221 ∨ v 222 := h.g4.c2279
theorem i2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 55 := h.g4.c2301
theorem i2302 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 98 := h.g4.c2302
theorem i2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 106 := h.g4.c2305
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 114 := h.g4.c2308
theorem i2311 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 136 := h.g4.c2311
theorem i2313 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 87 := h.g4.c2313
theorem i2314 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 144 := h.g4.c2314
theorem i2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 95 := h.g4.c2316
theorem i2317 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 229 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234 := h.g4.c2317
theorem i2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 56 := h.g4.c2320
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 98 := h.g4.c2321
theorem i2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 106 := h.g4.c2324
theorem i2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 114 := h.g4.c2327
theorem i2330 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 136 := h.g4.c2330
theorem i2332 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 88 := h.g4.c2332
theorem i2333 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 144 := h.g4.c2333
theorem i2335 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 96 := h.g4.c2335
theorem i2336 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239 ∨ v 240 := h.g4.c2336
theorem i2343 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 107 ∨ ¬ v 145 := h.g4.c2343
theorem i2344 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 115 ∨ ¬ v 137 := h.g4.c2344
theorem i2346 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 137 ∨ ¬ v 145 := h.g4.c2346
theorem i2358 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 121 ∨ v 17 := h.g4.c2358
theorem i2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 125 ∨ v 18 := h.g4.c2359
theorem i2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 99 := h.g4.c2365
theorem i2373 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 107 := h.g4.c2373
theorem i2381 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 115 := h.g4.c2381
theorem i2389 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 137 := h.g4.c2389
theorem i2390 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 122 ∨ v 17 := h.g5.c2390
theorem i2393 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 139 ∨ v 21 := h.g5.c2393
theorem i2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 140 ∨ v 22 := h.g5.c2394
theorem i2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 145 := h.g5.c2397
theorem i2399 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ ¬ v 144 ∨ v 18 := h.g5.c2399
theorem i2405 (v : Nat → Prop) (h : Inputs v) : v 241 ∨ v 242 ∨ v 243 ∨ v 244 ∨ v 245 ∨ v 246 := h.g5.c2405
theorem i2407 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 121 := h.g5.c2407
theorem i2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 99 := h.g5.c2409
theorem i2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 107 := h.g5.c2412
theorem i2415 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 115 := h.g5.c2415
theorem i2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 137 := h.g5.c2418
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 81 := h.g5.c2420
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 145 := h.g5.c2421
theorem i2422 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ ¬ v 123 := h.g5.c2422
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 89 := h.g5.c2423
theorem i2424 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 247 ∨ v 248 ∨ v 249 ∨ v 250 ∨ v 251 ∨ v 252 := h.g5.c2424
theorem i2425 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 126 := h.g5.c2425
theorem i2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 125 := h.g5.c2426
theorem i2428 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 99 := h.g5.c2428
theorem i2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 107 := h.g5.c2431
theorem i2432 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 106 := h.g5.c2432
theorem i2434 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 115 := h.g5.c2434
theorem i2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 114 := h.g5.c2435
theorem i2437 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 137 := h.g5.c2437
theorem i2438 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 136 := h.g5.c2438
theorem i2439 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 82 := h.g5.c2439
theorem i2440 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 145 := h.g5.c2440
theorem i2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 144 := h.g5.c2441
theorem i2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 90 := h.g5.c2442
theorem i2443 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 253 ∨ v 254 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 := h.g5.c2443
theorem i2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 126 := h.g5.c2444
theorem i2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 127 := h.g5.c2445
theorem i2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 52 := h.g5.c2446
theorem i2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 99 := h.g5.c2447
theorem i2448 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 100 := h.g5.c2448
theorem i2450 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 107 := h.g5.c2450
theorem i2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 115 := h.g5.c2453
theorem i2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 137 := h.g5.c2456
theorem i2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 138 := h.g5.c2457
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 84 := h.g5.c2458
theorem i2459 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 145 := h.g5.c2459
theorem i2460 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 146 := h.g5.c2460
theorem i2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 92 := h.g5.c2461
theorem i2462 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 259 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264 := h.g5.c2462
theorem i2464 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 128 := h.g5.c2464
theorem i2465 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 53 := h.g5.c2465
theorem i2466 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 99 := h.g5.c2466
theorem i2469 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 107 := h.g5.c2469
theorem i2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 109 := h.g5.c2470
theorem i2472 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 115 := h.g5.c2472
theorem i2473 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 117 := h.g5.c2473
theorem i2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 137 := h.g5.c2475
theorem i2477 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 85 := h.g5.c2477
theorem i2478 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 145 := h.g5.c2478
theorem i2480 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 93 := h.g5.c2480
theorem i2481 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269 ∨ v 270 := h.g5.c2481
theorem i2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 129 := h.g5.c2483
theorem i2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 99 := h.g5.c2485
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 107 := h.g5.c2488
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 115 := h.g5.c2491
theorem i2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 86 := h.g5.c2496
theorem i2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 145 := h.g5.c2497
theorem i2499 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 94 := h.g5.c2499
theorem i2500 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274 ∨ v 275 ∨ v 276 := h.g5.c2500
theorem i2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 55 := h.g5.c2503
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 99 := h.g5.c2504
theorem i2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 107 := h.g5.c2507
theorem i2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 115 := h.g5.c2510
theorem i2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 137 := h.g5.c2513
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 87 := h.g5.c2515
theorem i2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 145 := h.g5.c2516
theorem i2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 95 := h.g5.c2518
theorem i2519 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 277 ∨ v 278 ∨ v 279 ∨ v 280 ∨ v 281 ∨ v 282 := h.g5.c2519
theorem i2522 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 56 := h.g5.c2522
theorem i2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 99 := h.g5.c2523
theorem i2526 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 107 := h.g5.c2526
theorem i2529 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 115 := h.g5.c2529
theorem i2532 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 137 := h.g5.c2532
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 88 := h.g5.c2534
theorem i2535 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 145 := h.g5.c2535
theorem i2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 96 := h.g6.c2537
theorem i2538 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 283 ∨ v 284 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288 := h.g6.c2538
theorem i2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 138 ∨ ¬ v 146 := h.g6.c2548
theorem i2560 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 121 ∨ v 25 := h.g6.c2560
theorem i2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 125 ∨ v 26 := h.g6.c2561
theorem i2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 126 ∨ v 27 := h.g6.c2562
theorem i2567 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 100 := h.g6.c2567
theorem i2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 108 := h.g6.c2575
theorem i2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 116 := h.g6.c2583
theorem i2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 138 := h.g6.c2591
theorem i2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 145 ∨ v 27 := h.g6.c2602
theorem i2603 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 147 ∨ v 29 := h.g6.c2603
theorem i2604 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ ¬ v 148 ∨ v 30 := h.g6.c2604
theorem i2607 (v : Nat → Prop) (h : Inputs v) : v 289 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293 ∨ v 294 := h.g6.c2607
theorem i2608 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 127 := h.g6.c2608
theorem i2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 121 := h.g6.c2609
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 100 := h.g6.c2611
theorem i2612 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 97 := h.g6.c2612
theorem i2613 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 57 := h.g6.c2613
theorem i2614 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 108 := h.g6.c2614
theorem i2617 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 116 := h.g6.c2617
theorem i2620 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 138 := h.g6.c2620
theorem i2622 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 81 := h.g6.c2622
theorem i2623 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 146 := h.g6.c2623
theorem i2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 89 := h.g6.c2625
theorem i2626 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299 ∨ v 300 := h.g6.c2626
theorem i2627 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 127 := h.g6.c2627
theorem i2628 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 125 := h.g6.c2628
theorem i2630 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 100 := h.g6.c2630
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 108 := h.g6.c2633
theorem i2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 106 := h.g6.c2634
theorem i2636 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 116 := h.g6.c2636
theorem i2639 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 138 := h.g6.c2639
theorem i2640 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 136 := h.g6.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 82 := h.g6.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 146 := h.g6.c2642
theorem i2644 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 90 := h.g6.c2644
theorem i2645 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 ∨ v 305 ∨ v 306 := h.g6.c2645
theorem i2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 127 := h.g6.c2646
theorem i2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 126 := h.g6.c2647
theorem i2649 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 100 := h.g6.c2649
theorem i2651 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 59 := h.g6.c2651
theorem i2652 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 108 := h.g6.c2652
theorem i2655 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 116 := h.g6.c2655
theorem i2658 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 138 := h.g6.c2658
theorem i2659 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 137 := h.g6.c2659
theorem i2660 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 83 := h.g6.c2660
theorem i2661 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 146 := h.g6.c2661
theorem i2662 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 145 := h.g6.c2662
theorem i2663 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 91 := h.g6.c2663
theorem i2664 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 307 ∨ v 308 ∨ v 309 ∨ v 310 ∨ v 311 ∨ v 312 := h.g6.c2664
theorem i2665 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 127 := h.g6.c2665
theorem i2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 128 := h.g6.c2666
theorem i2667 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 53 := h.g6.c2667
theorem i2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 100 := h.g6.c2668
theorem i2670 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 61 := h.g6.c2670
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 108 := h.g6.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 109 := h.g6.c2672
theorem i2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 116 := h.g6.c2674
theorem i2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 138 := h.g6.c2677
theorem i2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 85 := h.g6.c2679
theorem i2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 93 := h.g6.c2682
theorem i2683 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 313 ∨ v 314 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318 := h.g6.c2683
theorem i2684 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 127 := h.g6.c2684
theorem i2685 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 129 := h.g6.c2685
theorem i2687 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 100 := h.g6.c2687
theorem i2689 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 62 := h.g6.c2689
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 108 := h.g6.c2690
theorem i2693 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 116 := h.g6.c2693
theorem i2694 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 118 := h.g6.c2694
theorem i2698 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 86 := h.g6.c2698
theorem i2701 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 94 := h.g6.c2701
theorem i2702 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 319 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324 := h.g6.c2702
theorem i2703 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 127 := h.g6.c2703
theorem i2705 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 55 := h.g6.c2705
theorem i2706 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 100 := h.g6.c2706
theorem i2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 63 := h.g6.c2708
theorem i2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 108 := h.g6.c2709
theorem i2712 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 116 := h.g6.c2712
theorem i2715 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 138 := h.g6.c2715
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 87 := h.g7.c2717
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 146 := h.g7.c2718
theorem i2720 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 95 := h.g7.c2720
theorem i2721 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328 ∨ v 329 ∨ v 330 := h.g7.c2721
theorem i2722 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 127 := h.g7.c2722
theorem i2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 56 := h.g7.c2724
theorem i2725 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 100 := h.g7.c2725
theorem i2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 64 := h.g7.c2727
theorem i2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 108 := h.g7.c2728
theorem i2731 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 116 := h.g7.c2731
theorem i2734 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 138 := h.g7.c2734
theorem i2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 88 := h.g7.c2736
theorem i2739 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 96 := h.g7.c2739
theorem i2740 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334 ∨ v 335 ∨ v 336 := h.g7.c2740
theorem i2750 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 139 ∨ ¬ v 147 := h.g7.c2750
theorem i2756 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 139 ∨ ¬ v 147 := h.g7.c2756
theorem i2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 128 := h.g7.c2810
theorem i2811 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 121 := h.g7.c2811
theorem i2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 101 := h.g7.c2813
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 97 := h.g7.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 57 := h.g7.c2815
theorem i2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 109 := h.g7.c2816
theorem i2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 65 := h.g7.c2818
theorem i2819 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ v 117 := h.g7.c2819
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 113 := h.g7.c2820
theorem i2822 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 139 := h.g7.c2822
theorem i2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 81 := h.g7.c2824
theorem i2825 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 147 := h.g7.c2825
theorem i2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 89 := h.g7.c2827
theorem i2828 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 343 ∨ v 344 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 := h.g7.c2828
theorem i2829 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 128 := h.g7.c2829
theorem i2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ ¬ v 125 := h.g7.c2830
theorem i2832 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 101 := h.g7.c2832
theorem i2834 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 58 := h.g7.c2834
theorem i2835 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 109 := h.g7.c2835
theorem i2836 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 106 := h.g7.c2836
theorem i2838 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 117 := h.g7.c2838
theorem i2841 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 139 := h.g7.c2841
theorem i2843 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 82 := h.g7.c2843
theorem i2844 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 147 := h.g7.c2844
theorem i2846 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 90 := h.g7.c2846
theorem i2847 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 349 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354 := h.g7.c2847
theorem i2848 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 128 := h.g7.c2848
theorem i2849 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 126 := h.g7.c2849
theorem i2851 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 101 := h.g7.c2851
theorem i2853 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 59 := h.g7.c2853
theorem i2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 109 := h.g7.c2854
theorem i2855 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 107 := h.g7.c2855
theorem i2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 67 := h.g7.c2856
theorem i2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 117 := h.g7.c2857
theorem i2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 115 := h.g7.c2858
theorem i2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 139 := h.g7.c2860
theorem i2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 137 := h.g7.c2861
theorem i2862 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 83 := h.g7.c2862
theorem i2863 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 147 := h.g7.c2863
theorem i2864 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 145 := h.g7.c2864
theorem i2865 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 91 := h.g7.c2865
theorem i2866 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 ∨ v 360 := h.g7.c2866
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 128 := h.g7.c2867
theorem i2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 127 := h.g7.c2868
theorem i2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 101 := h.g7.c2870
theorem i2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 60 := h.g7.c2872
theorem i2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 109 := h.g7.c2873
theorem i2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 68 := h.g7.c2875
theorem i2876 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 117 := h.g7.c2876
theorem i2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 139 := h.g7.c2879
theorem i2880 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 138 := h.g7.c2880
theorem i2881 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 84 := h.g7.c2881
theorem i2882 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 147 := h.g7.c2882
theorem i2883 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 146 := h.g7.c2883
theorem i2884 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 92 := h.g7.c2884
theorem i2885 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 ∨ v 365 ∨ v 366 := h.g7.c2885
theorem i2886 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 128 := h.g7.c2886
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 101 := h.g7.c2889
theorem i2892 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 109 := h.g7.c2892
theorem i2895 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 117 := h.g7.c2895
theorem i2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 140 := h.g7.c2899
theorem i2900 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 86 := h.g7.c2900
theorem i2902 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ ¬ v 148 := h.g7.c2902
theorem i2903 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 94 := h.g7.c2903
theorem i2904 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 367 ∨ v 368 ∨ v 369 ∨ v 370 ∨ v 371 ∨ v 372 := h.g8.c2904
theorem i2905 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 128 := h.g8.c2905
theorem i2908 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 101 := h.g8.c2908
theorem i2911 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 109 := h.g8.c2911
theorem i2914 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 117 := h.g8.c2914
theorem i2919 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 87 := h.g8.c2919
theorem i2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 95 := h.g8.c2922
theorem i2923 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 373 ∨ v 374 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 := h.g8.c2923
theorem i2924 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 128 := h.g8.c2924
theorem i2927 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 101 := h.g8.c2927
theorem i2930 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 109 := h.g8.c2930
theorem i2932 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 72 := h.g8.c2932
theorem i2933 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 117 := h.g8.c2933
theorem i2938 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ v 88 := h.g8.c2938
theorem i2941 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ v 96 := h.g8.c2941
theorem i2942 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 379 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384 := h.g8.c2942
theorem i2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 102 ∨ ¬ v 118 := h.g8.c2944
theorem i2951 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 118 ∨ ¬ v 148 := h.g8.c2951
theorem i2956 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 118 ∨ ¬ v 140 := h.g8.c2956
theorem i2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 118 ∨ ¬ v 148 := h.g8.c2957
theorem i2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 118 ∨ ¬ v 140 := h.g8.c2959
theorem i2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 140 ∨ ¬ v 148 := h.g8.c2962
theorem i3012 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ v 129 := h.g8.c3012
theorem i3013 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 121 := h.g8.c3013
theorem i3015 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 102 := h.g8.c3015
theorem i3016 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 97 := h.g8.c3016
theorem i3018 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 110 := h.g8.c3018
theorem i3019 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 105 := h.g8.c3019
theorem i3020 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 65 := h.g8.c3020
theorem i3021 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 118 := h.g8.c3021
theorem i3022 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 113 := h.g8.c3022
theorem i3023 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 73 := h.g8.c3023
theorem i3024 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 140 := h.g8.c3024
theorem i3025 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 122 := h.g8.c3025
theorem i3026 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 81 := h.g8.c3026
theorem i3027 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 148 := h.g8.c3027
theorem i3029 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 89 := h.g8.c3029
theorem i3030 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394 ∨ v 395 ∨ v 396 := h.g8.c3030
theorem i3031 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 129 := h.g8.c3031
theorem i3032 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 125 := h.g8.c3032
theorem i3034 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 102 := h.g8.c3034
theorem i3037 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 110 := h.g8.c3037
theorem i3039 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 66 := h.g8.c3039
theorem i3040 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 118 := h.g8.c3040
theorem i3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 74 := h.g8.c3042
theorem i3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 82 := h.g8.c3045
theorem i3046 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 148 := h.g8.c3046
theorem i3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 90 := h.g8.c3048
theorem i3049 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 397 ∨ v 398 ∨ v 399 ∨ v 400 ∨ v 401 ∨ v 402 := h.g8.c3049
theorem i3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ v 129 := h.g8.c3050
theorem i3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 126 := h.g8.c3051
theorem i3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ v 102 := h.g8.c3053
theorem i3056 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 110 := h.g8.c3056
theorem i3058 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 67 := h.g8.c3058
theorem i3059 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 118 := h.g8.c3059
theorem i3060 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 115 := h.g8.c3060
theorem i3061 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 75 := h.g8.c3061
theorem i3062 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 140 := h.g8.c3062
theorem i3063 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 137 := h.g8.c3063
theorem i3064 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 83 := h.g8.c3064
theorem i3065 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 148 := h.g8.c3065
theorem i3066 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 145 := h.g8.c3066
theorem i3067 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 91 := h.g8.c3067
theorem i3068 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 403 ∨ v 404 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408 := h.g8.c3068
theorem i3069 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 129 := h.g8.c3069
theorem i3070 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 127 := h.g8.c3070
theorem i3072 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ v 102 := h.g8.c3072
theorem i3075 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 110 := h.g8.c3075
theorem i3077 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 68 := h.g8.c3077
theorem i3078 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 118 := h.g8.c3078
theorem i3079 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 116 := h.g8.c3079
theorem i3080 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 76 := h.g8.c3080
theorem i3081 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 140 := h.g8.c3081
theorem i3082 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 138 := h.g8.c3082
theorem i3083 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 84 := h.g8.c3083
theorem i3084 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 148 := h.g8.c3084
theorem i3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 146 := h.g8.c3085
theorem i3086 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 92 := h.g8.c3086
theorem i3087 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 409 ∨ v 410 ∨ v 411 ∨ v 412 ∨ v 413 ∨ v 414 := h.g8.c3087
theorem i3088 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ v 129 := h.g8.c3088
theorem i3089 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 128 := h.g9.c3089
theorem i3091 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ v 102 := h.g9.c3091
theorem i3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ v 110 := h.g9.c3094
theorem i3096 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ v 69 := h.g9.c3096
theorem i3097 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 118 := h.g9.c3097
theorem i3098 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 117 := h.g9.c3098
theorem i3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 77 := h.g9.c3099
theorem i3100 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 140 := h.g9.c3100
theorem i3101 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 139 := h.g9.c3101
theorem i3102 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 85 := h.g9.c3102
theorem i3103 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 148 := h.g9.c3103
theorem i3104 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 147 := h.g9.c3104
theorem i3105 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 93 := h.g9.c3105
theorem i3106 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418 ∨ v 419 ∨ v 420 := h.g9.c3106
theorem i3107 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 129 := h.g9.c3107
theorem i3110 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 102 := h.g9.c3110
theorem i3113 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ v 110 := h.g9.c3113
theorem i3115 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ v 71 := h.g9.c3115
theorem i3116 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 118 := h.g9.c3116
theorem i3118 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 79 := h.g9.c3118
theorem i3119 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 140 := h.g9.c3119
theorem i3121 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 87 := h.g9.c3121
theorem i3122 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 148 := h.g9.c3122
theorem i3124 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 95 := h.g9.c3124
theorem i3125 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 421 ∨ v 422 ∨ v 423 ∨ v 424 ∨ v 425 ∨ v 426 := h.g9.c3125
theorem i3126 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ v 129 := h.g9.c3126
theorem i3129 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ v 102 := h.g9.c3129
theorem i3132 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ v 110 := h.g9.c3132
theorem i3134 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ v 72 := h.g9.c3134
theorem i3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ v 118 := h.g9.c3135
theorem i3137 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ v 80 := h.g9.c3137
theorem i3138 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ v 140 := h.g9.c3138
theorem i3140 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ v 88 := h.g9.c3140
theorem i3141 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ v 148 := h.g9.c3141
theorem i3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ v 96 := h.g9.c3143
theorem i3144 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 427 ∨ v 428 ∨ v 429 ∨ v 430 ∨ v 431 ∨ v 432 := h.g9.c3144
theorem i3145 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ v 121 := h.g9.c3145
theorem i3147 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 98 ∨ v 97 := h.g9.c3147
theorem i3150 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ v 97 ∨ v 98 ∨ ¬ v 106 ∨ v 105 := h.g9.c3150
theorem i3156 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ v 97 ∨ v 98 ∨ v 105 ∨ v 106 ∨ ¬ v 114 ∨ v 113 := h.g9.c3156
theorem i3168 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ v 97 ∨ v 98 ∨ v 105 ∨ v 106 ∨ v 113 ∨ v 114 ∨ ¬ v 136 ∨ v 122 := h.g9.c3168
theorem i3176 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 125 := h.g9.c3176
theorem i3177 (v : Nat → Prop) (h : Inputs v) : v 125 ∨ v 126 ∨ ¬ v 99 ∨ v 98 := h.g9.c3177
theorem i3178 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 99 ∨ v 98 := h.g9.c3178
theorem i3181 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 126 ∨ v 98 ∨ v 99 ∨ ¬ v 107 ∨ v 106 := h.g9.c3181
theorem i3187 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 126 ∨ v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ ¬ v 115 ∨ v 114 := h.g9.c3187
theorem i3199 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 126 ∨ v 98 ∨ v 99 ∨ v 106 ∨ v 107 ∨ v 114 ∨ v 115 ∨ ¬ v 137 ∨ v 136 := h.g9.c3199
theorem i3207 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ v 126 := h.g9.c3207
theorem i3208 (v : Nat → Prop) (h : Inputs v) : v 126 ∨ v 127 ∨ ¬ v 100 ∨ v 99 := h.g9.c3208
theorem i3209 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 100 ∨ v 99 := h.g9.c3209
theorem i3210 (v : Nat → Prop) (h : Inputs v) : v 126 ∨ v 127 ∨ v 99 ∨ v 100 ∨ ¬ v 108 ∨ v 107 := h.g9.c3210
theorem i3212 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 127 ∨ v 99 ∨ v 100 ∨ ¬ v 108 ∨ v 107 := h.g9.c3212
theorem i3218 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 127 ∨ v 99 ∨ v 100 ∨ v 107 ∨ v 108 ∨ ¬ v 116 ∨ v 115 := h.g9.c3218
theorem i3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 127 ∨ v 99 ∨ v 100 ∨ v 107 ∨ v 108 ∨ v 115 ∨ v 116 ∨ ¬ v 138 ∨ v 137 := h.g9.c3230
theorem i3238 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ v 127 := h.g9.c3238
theorem i3239 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 128 ∨ ¬ v 101 ∨ v 100 := h.g9.c3239
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 128 ∨ ¬ v 101 ∨ v 100 := h.g9.c3240
theorem i3241 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 128 ∨ v 100 ∨ v 101 ∨ ¬ v 109 ∨ v 108 := h.g9.c3241
theorem i3243 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 128 ∨ v 100 ∨ v 101 ∨ ¬ v 109 ∨ v 108 := h.g9.c3243
theorem i3245 (v : Nat → Prop) (h : Inputs v) : v 127 ∨ v 128 ∨ v 100 ∨ v 101 ∨ v 108 ∨ v 109 ∨ ¬ v 117 ∨ v 116 := h.g9.c3245
theorem i3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 128 ∨ v 100 ∨ v 101 ∨ v 108 ∨ v 109 ∨ ¬ v 117 ∨ v 116 := h.g9.c3249
theorem i3261 (v : Nat → Prop) (h : Inputs v) : ¬ v 127 ∨ ¬ v 128 ∨ v 100 ∨ v 101 ∨ v 108 ∨ v 109 ∨ v 116 ∨ v 117 ∨ ¬ v 139 ∨ v 138 := h.g9.c3261
theorem i3269 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ v 128 := h.g9.c3269
theorem i3270 (v : Nat → Prop) (h : Inputs v) : v 128 ∨ v 129 ∨ ¬ v 102 ∨ v 101 := h.g9.c3270
theorem i3272 (v : Nat → Prop) (h : Inputs v) : v 128 ∨ v 129 ∨ v 101 ∨ v 102 ∨ ¬ v 110 ∨ v 109 := h.g9.c3272
theorem i3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 129 ∨ v 101 ∨ v 102 ∨ ¬ v 110 ∨ v 109 := h.g9.c3274
theorem i3276 (v : Nat → Prop) (h : Inputs v) : v 128 ∨ v 129 ∨ v 101 ∨ v 102 ∨ v 109 ∨ v 110 ∨ ¬ v 118 ∨ v 117 := h.g9.c3276
theorem i3280 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 129 ∨ v 101 ∨ v 102 ∨ v 109 ∨ v 110 ∨ ¬ v 118 ∨ v 117 := h.g9.c3280
theorem q44xn6 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 3) (x2 : v 8) : ¬ v 6 := u4x2 (i44 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q45xn7 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 3) (x2 : v 8) : ¬ v 7 := u4x2 (i45 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q146xn17 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 21) : ¬ v 17 := u4x0 (i146 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q146x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 20) (x3 : v 21) : False := u4x4 (i146 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q149xn24 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 20) : ¬ v 24 := u4x3 (i149 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q166xn21 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 20) (x2 : v 22) : ¬ v 21 := u4x2 (i166 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q186xn21 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 22) : ¬ v 21 := u4x2 (i186 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q187xn21 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 23) : ¬ v 21 := u4x2 (i187 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q212xn26 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 27) (x2 : v 29) : ¬ v 26 := u4x1 (i212 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q213xn30 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 27) : ¬ v 30 := u4x3 (i213 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q214xn31 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 27) : ¬ v 31 := u4x3 (i214 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q250xn30 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 29) : ¬ v 30 := u4x3 (i250 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q297xn35 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 36) (x2 : v 38) : ¬ v 35 := u4x1 (i297 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q335x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 34) (x1 : v 38) (x2 : v 39) (x3 : v 40) : False := u4x4 (i335 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q345x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 38) (x2 : v 39) (x3 : v 40) : False := u4x4 (i345 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q352x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 43) (x3 : v 45) : False := u4x4 (i352 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q354x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 43) (x3 : v 47) : False := u4x4 (i354 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q356xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 44) : ¬ v 45 := u4x3 (i356 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q356xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 45) : ¬ v 44 := u4x2 (i356 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q358xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 44) : ¬ v 47 := u4x3 (i358 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q359xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 44) : ¬ v 48 := u4x3 (i359 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q361xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 45) : ¬ v 47 := u4x3 (i361 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q361x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 45) (x3 : v 47) : False := u4x4 (i361 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q362xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 42) (x2 : v 45) : ¬ v 48 := u4x3 (i362 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q368xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 43) (x2 : v 44) : ¬ v 47 := u4x3 (i368 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q368x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 43) (x2 : v 44) (x3 : v 47) : False := u4x4 (i368 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q369xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 43) (x2 : v 44) : ¬ v 48 := u4x3 (i369 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q372xn41 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 45) (x2 : v 48) : ¬ v 41 := u4x0 (i372 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q372x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 43) (x2 : v 45) (x3 : v 48) : False := u4x4 (i372 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q377xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 44) (x2 : v 45) : ¬ v 47 := u4x3 (i377 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q377x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 44) (x2 : v 45) (x3 : v 47) : False := u4x4 (i377 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q378xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 44) (x2 : v 45) : ¬ v 48 := u4x3 (i378 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q378x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 44) (x2 : v 45) (x3 : v 48) : False := u4x4 (i378 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q381xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 44) (x2 : v 48) : ¬ v 47 := u4x2 (i381 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q384xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 45) (x2 : v 48) : ¬ v 47 := u4x2 (i384 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q384x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 45) (x2 : v 47) (x3 : v 48) : False := u4x4 (i384 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q386xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 42) (x1 : v 43) (x2 : v 44) : ¬ v 45 := u4x3 (i386 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q389xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 42) (x1 : v 43) (x2 : v 44) : ¬ v 48 := u4x3 (i389 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q391x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 42) (x1 : v 43) (x2 : v 45) (x3 : v 47) : False := u4x4 (i391 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q397x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 42) (x1 : v 44) (x2 : v 45) (x3 : v 47) : False := u4x4 (i397 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q407xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 44) (x2 : v 45) : ¬ v 47 := u4x3 (i407 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q407x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 44) (x2 : v 45) (x3 : v 47) : False := u4x4 (i407 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q408x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 44) (x2 : v 45) (x3 : v 48) : False := u4x4 (i408 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q411xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 44) (x2 : v 48) : ¬ v 47 := u4x2 (i411 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q411x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 44) (x2 : v 47) (x3 : v 48) : False := u4x4 (i411 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q414xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 45) (x2 : v 48) : ¬ v 47 := u4x2 (i414 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q418x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 45) (x2 : v 47) (x3 : v 48) : False := u4x4 (i418 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q546x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 4) (x2 : v 11) (x3 : v 12) : False := u4x4 (i546 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q547xn5 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 11) (x2 : v 13) : ¬ v 5 := u4x1 (i547 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q547x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 5) (x2 : v 11) (x3 : v 13) : False := u4x4 (i547 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q549x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 7) (x2 : v 11) (x3 : v 15) : False := u4x4 (i549 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q550x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 8) (x2 : v 11) (x3 : v 16) : False := u4x4 (i550 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q569x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 4) (x2 : v 18) (x3 : v 20) : False := u4x4 (i569 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q570xn5 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 18) (x2 : v 21) : ¬ v 5 := u4x1 (i570 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q570x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 5) (x2 : v 18) (x3 : v 21) : False := u4x4 (i570 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q572x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 7) (x2 : v 18) (x3 : v 23) : False := u4x4 (i572 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q573xn8 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 18) (x2 : v 24) : ¬ v 8 := u4x1 (i573 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q596x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 3) (x2 : v 26) (x3 : v 27) : False := u4x4 (i596 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q652xn42 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 3) (x2 : v 43) : ¬ v 42 := u4x2 (i652 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q661xn7 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 43) (x2 : v 47) : ¬ v 7 := u4x1 (i661 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q764xn74 (v : Nat → Prop) (h : Inputs v) (x0 : v 2) (x1 : v 3) (x2 : v 75) : ¬ v 74 := u4x2 (i764 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q770xn4 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 75) (x2 : v 76) : ¬ v 4 := u4x1 (i770 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q773xn7 (v : Nat → Prop) (h : Inputs v) (x0 : v 3) (x1 : v 75) (x2 : v 79) : ¬ v 7 := u4x1 (i773 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q787x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 12) (x2 : v 17) (x3 : v 20) : False := u4x4 (i787 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q788x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 13) (x2 : v 17) (x3 : v 21) : False := u4x4 (i788 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q790xn23 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 15) (x2 : v 17) : ¬ v 23 := u4x3 (i790 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q790x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 15) (x2 : v 17) (x3 : v 23) : False := u4x4 (i790 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q791x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 16) (x2 : v 17) (x3 : v 24) : False := u4x4 (i791 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q803x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 12) (x1 : v 13) (x2 : v 20) (x3 : v 21) : False := u4x4 (i803 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q804x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 12) (x1 : v 14) (x2 : v 20) (x3 : v 22) : False := u4x4 (i804 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q805x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 12) (x1 : v 15) (x2 : v 20) (x3 : v 23) : False := u4x4 (i805 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q806x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 12) (x1 : v 16) (x2 : v 20) (x3 : v 24) : False := u4x4 (i806 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q814x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 25) (x3 : v 27) : False := u4x4 (i814 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q829x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 15) (x2 : v 27) (x3 : v 31) : False := u4x4 (i829 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q842xn35 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 33) : ¬ v 35 := u4x3 (i842 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q842xn33 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 35) : ¬ v 33 := u4x2 (i842 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q842xn9 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 33) (x2 : v 35) : ¬ v 9 := u4x0 (i842 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q843xn9 (v : Nat → Prop) (h : Inputs v) (x0 : v 12) (x1 : v 33) (x2 : v 36) : ¬ v 9 := u4x0 (i843 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q854xn36 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 12) (x2 : v 35) : ¬ v 36 := u4x3 (i854 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q854xn12 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 35) (x2 : v 36) : ¬ v 12 := u4x1 (i854 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q854x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 12) (x2 : v 35) (x3 : v 36) : False := u4x4 (i854 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q870xn43 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 41) : ¬ v 43 := u4x3 (i870 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q870xn41 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 43) : ¬ v 41 := u4x2 (i870 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q870xn11 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 41) (x2 : v 43) : ¬ v 11 := u4x1 (i870 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q870x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 41) (x3 : v 43) : False := u4x4 (i870 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q871xn12 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 41) (x2 : v 44) : ¬ v 12 := u4x1 (i871 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q882xn43 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 12) (x2 : v 44) : ¬ v 43 := u4x2 (i882 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q926xn59 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 57) : ¬ v 59 := u4x3 (i926 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q926xn57 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 59) : ¬ v 57 := u4x2 (i926 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q926xn9 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 57) (x2 : v 59) : ¬ v 9 := u4x0 (i926 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q927xn9 (v : Nat → Prop) (h : Inputs v) (x0 : v 12) (x1 : v 57) (x2 : v 60) : ¬ v 9 := u4x0 (i927 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q938xn60 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 12) (x2 : v 59) : ¬ v 60 := u4x3 (i938 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q938x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 12) (x2 : v 59) (x3 : v 60) : False := u4x4 (i938 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q954xn65 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 67) : ¬ v 65 := u4x2 (i954 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q982xn75 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 73) : ¬ v 75 := u4x3 (i982 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q982xn73 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 11) (x2 : v 75) : ¬ v 73 := u4x2 (i982 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q983xn12 (v : Nat → Prop) (h : Inputs v) (x0 : v 9) (x1 : v 73) (x2 : v 76) : ¬ v 12 := u4x1 (i983 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q994x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 11) (x1 : v 12) (x2 : v 75) (x3 : v 76) : False := u4x4 (i994 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1009xn25 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 26) : ¬ v 25 := u4x2 (i1009 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1009xn17 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 25) (x2 : v 26) : ¬ v 17 := u4x0 (i1009 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1009x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 25) (x3 : v 26) : False := u4x4 (i1009 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1012xn25 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 21) (x2 : v 29) : ¬ v 25 := u4x2 (i1012 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1012xn17 (v : Nat → Prop) (h : Inputs v) (x0 : v 21) (x1 : v 25) (x2 : v 29) : ¬ v 17 := u4x0 (i1012 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1012x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 21) (x2 : v 25) (x3 : v 29) : False := u4x4 (i1012 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1014x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 23) (x2 : v 25) (x3 : v 31) : False := u4x4 (i1014 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1015x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 24) (x2 : v 25) (x3 : v 32) : False := u4x4 (i1015 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1018x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 21) (x2 : v 26) (x3 : v 29) : False := u4x4 (i1018 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1020x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 23) (x2 : v 26) (x3 : v 31) : False := u4x4 (i1020 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1021x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 24) (x2 : v 26) (x3 : v 32) : False := u4x4 (i1021 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1037xn34 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 33) : ¬ v 34 := u4x3 (i1037 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1037xn17 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 33) (x2 : v 34) : ¬ v 17 := u4x0 (i1037 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1039xn33 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 20) (x2 : v 36) : ¬ v 33 := u4x2 (i1039 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1039x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 20) (x2 : v 33) (x3 : v 36) : False := u4x4 (i1039 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1045xn36 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 34) : ¬ v 36 := u4x3 (i1045 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1045xn34 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 36) : ¬ v 34 := u4x2 (i1045 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1045xn20 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 34) (x2 : v 36) : ¬ v 20 := u4x1 (i1045 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1045x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 34) (x3 : v 36) : False := u4x4 (i1045 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1065x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 41) (x3 : v 42) : False := u4x4 (i1065 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1067xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 20) (x2 : v 41) : ¬ v 44 := u4x3 (i1067 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1067x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 20) (x2 : v 41) (x3 : v 44) : False := u4x4 (i1067 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1070xn23 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 41) (x2 : v 47) : ¬ v 23 := u4x1 (i1070 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1071xn24 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 41) (x2 : v 48) : ¬ v 24 := u4x1 (i1071 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1073xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 42) : ¬ v 44 := u4x3 (i1073 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1073xn42 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 44) : ¬ v 42 := u4x2 (i1073 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1073xn20 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 42) (x2 : v 44) : ¬ v 20 := u4x1 (i1073 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1073x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 42) (x3 : v 44) : False := u4x4 (i1073 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1074xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 21) (x2 : v 42) : ¬ v 45 := u4x3 (i1074 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1074xn42 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 21) (x2 : v 45) : ¬ v 42 := u4x2 (i1074 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1074xn21 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 42) (x2 : v 45) : ¬ v 21 := u4x1 (i1074 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1077xn42 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 24) (x2 : v 48) : ¬ v 42 := u4x2 (i1077 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1077xn24 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 42) (x2 : v 48) : ¬ v 24 := u4x1 (i1077 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1083xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 21) (x2 : v 44) : ¬ v 45 := u4x3 (i1083 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1083xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 21) (x2 : v 45) : ¬ v 44 := u4x2 (i1083 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1083xn21 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 44) (x2 : v 45) : ¬ v 21 := u4x1 (i1083 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1086xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 24) (x2 : v 48) : ¬ v 44 := u4x2 (i1086 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1086xn24 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 44) (x2 : v 48) : ¬ v 24 := u4x1 (i1086 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1121xn58 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 57) : ¬ v 58 := u4x3 (i1121 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1121xn17 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 57) (x2 : v 58) : ¬ v 17 := u4x0 (i1121 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1129xn60 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 58) : ¬ v 60 := u4x3 (i1129 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1149xn65 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 66) : ¬ v 65 := u4x2 (i1149 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1157xn66 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 68) : ¬ v 66 := u4x2 (i1157 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1158xn69 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 21) (x2 : v 66) : ¬ v 69 := u4x3 (i1158 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1167xn69 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 21) (x2 : v 68) : ¬ v 69 := u4x3 (i1167 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1177x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 18) (x2 : v 73) (x3 : v 74) : False := u4x4 (i1177 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1182xn23 (v : Nat → Prop) (h : Inputs v) (x0 : v 17) (x1 : v 73) (x2 : v 79) : ¬ v 23 := u4x1 (i1182 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1185xn76 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 74) : ¬ v 76 := u4x3 (i1185 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1185xn74 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 76) : ¬ v 74 := u4x2 (i1185 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1185x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 20) (x2 : v 74) (x3 : v 76) : False := u4x4 (i1185 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1186xn74 (v : Nat → Prop) (h : Inputs v) (x0 : v 18) (x1 : v 21) (x2 : v 77) : ¬ v 74 := u4x2 (i1186 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1195xn76 (v : Nat → Prop) (h : Inputs v) (x0 : v 20) (x1 : v 21) (x2 : v 77) : ¬ v 76 := u4x2 (i1195 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1205xn33 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 34) : ¬ v 33 := u4x2 (i1205 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1205xn25 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 33) (x2 : v 34) : ¬ v 25 := u4x0 (i1205 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1205x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 33) (x3 : v 34) : False := u4x4 (i1205 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1206xn35 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 27) (x2 : v 33) : ¬ v 35 := u4x3 (i1206 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1206xn33 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 27) (x2 : v 35) : ¬ v 33 := u4x2 (i1206 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1206xn27 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 33) (x2 : v 35) : ¬ v 27 := u4x1 (i1206 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1206xn25 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 33) (x2 : v 35) : ¬ v 25 := u4x0 (i1206 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1206x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 27) (x2 : v 33) (x3 : v 35) : False := u4x4 (i1206 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1211x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 32) (x2 : v 33) (x3 : v 40) : False := u4x4 (i1211 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1212xn35 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 34) : ¬ v 35 := u4x3 (i1212 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1212xn26 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 34) (x2 : v 35) : ¬ v 26 := u4x0 (i1212 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1212x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 34) (x3 : v 35) : False := u4x4 (i1212 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1222xn40 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 32) (x2 : v 35) : ¬ v 40 := u4x3 (i1222 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1233xn41 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 42) : ¬ v 41 := u4x2 (i1233 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1233x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 41) (x3 : v 42) : False := u4x4 (i1233 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1234xn43 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 27) (x2 : v 41) : ¬ v 43 := u4x3 (i1234 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1234x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 27) (x2 : v 41) (x3 : v 43) : False := u4x4 (i1234 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1236x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 29) (x2 : v 41) (x3 : v 45) : False := u4x4 (i1236 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1239xn32 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 41) (x2 : v 48) : ¬ v 32 := u4x1 (i1239 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1240xn43 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 42) : ¬ v 43 := u4x3 (i1240 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1240x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 42) (x3 : v 43) : False := u4x4 (i1240 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1242x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 29) (x2 : v 42) (x3 : v 45) : False := u4x4 (i1242 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1247xn43 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 29) (x2 : v 45) : ¬ v 43 := u4x2 (i1247 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1247x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 29) (x2 : v 43) (x3 : v 45) : False := u4x4 (i1247 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1250xn32 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 43) (x2 : v 48) : ¬ v 32 := u4x1 (i1250 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1283xn29 (v : Nat → Prop) (h : Inputs v) (x0 : v 30) (x1 : v 53) (x2 : v 54) : ¬ v 29 := u4x0 (i1283 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1284x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 29) (x1 : v 31) (x2 : v 53) (x3 : v 55) : False := u4x4 (i1284 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1286xn31 (v : Nat → Prop) (h : Inputs v) (x0 : v 30) (x1 : v 54) (x2 : v 55) : ¬ v 31 := u4x1 (i1286 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1289xn57 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 58) : ¬ v 57 := u4x2 (i1289 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1289xn25 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 57) (x2 : v 58) : ¬ v 25 := u4x0 (i1289 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1290xn25 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 57) (x2 : v 59) : ¬ v 25 := u4x0 (i1290 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1296xn59 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 58) : ¬ v 59 := u4x3 (i1296 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1296x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 58) (x3 : v 59) : False := u4x4 (i1296 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1317xn65 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 26) (x2 : v 66) : ¬ v 65 := u4x2 (i1317 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1323x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 25) (x1 : v 32) (x2 : v 65) (x3 : v 72) : False := u4x4 (i1323 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1324xn67 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 66) : ¬ v 67 := u4x3 (i1324 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1331x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 29) (x2 : v 67) (x3 : v 69) : False := u4x4 (i1331 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1334xn72 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 32) (x2 : v 67) : ¬ v 72 := u4x3 (i1334 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1352x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 26) (x1 : v 27) (x2 : v 74) (x3 : v 75) : False := u4x4 (i1352 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1359xn75 (v : Nat → Prop) (h : Inputs v) (x0 : v 27) (x1 : v 29) (x2 : v 77) : ¬ v 75 := u4x2 (i1359 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1373x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 34) (x2 : v 41) (x3 : v 42) : False := u4x4 (i1373 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1374x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 35) (x2 : v 41) (x3 : v 43) : False := u4x4 (i1374 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1375xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 36) (x2 : v 41) : ¬ v 44 := u4x3 (i1375 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1375xn41 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 36) (x2 : v 44) : ¬ v 41 := u4x2 (i1375 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1375x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 36) (x2 : v 41) (x3 : v 44) : False := u4x4 (i1375 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1379xn40 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 41) (x2 : v 48) : ¬ v 40 := u4x1 (i1379 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1379x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 40) (x2 : v 41) (x3 : v 48) : False := u4x4 (i1379 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1381x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 34) (x1 : v 36) (x2 : v 42) (x3 : v 44) : False := u4x4 (i1381 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1386x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 36) (x2 : v 43) (x3 : v 44) : False := u4x4 (i1386 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1389x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 39) (x2 : v 43) (x3 : v 47) : False := u4x4 (i1389 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1390xn40 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 43) (x2 : v 48) : ¬ v 40 := u4x1 (i1390 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1435x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 40) (x2 : v 57) (x3 : v 64) : False := u4x4 (i1435 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1446x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 40) (x2 : v 59) (x3 : v 64) : False := u4x4 (i1446 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1459xn65 (v : Nat → Prop) (h : Inputs v) (x0 : v 33) (x1 : v 36) (x2 : v 68) : ¬ v 65 := u4x2 (i1459 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1498xn36 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 75) (x2 : v 76) : ¬ v 36 := u4x1 (i1498 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1498x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 35) (x1 : v 36) (x2 : v 75) (x3 : v 76) : False := u4x4 (i1498 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1526xn52 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 44) (x2 : v 51) : ¬ v 52 := u4x3 (i1526 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1531xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 52) (x2 : v 53) : ¬ v 45 := u4x1 (i1531 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1531xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 52) (x2 : v 53) : ¬ v 44 := u4x0 (i1531 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1531x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 45) (x2 : v 52) (x3 : v 53) : False := u4x4 (i1531 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1533xn55 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 47) (x2 : v 52) : ¬ v 55 := u4x3 (i1533 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1533xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 52) (x2 : v 55) : ¬ v 47 := u4x1 (i1533 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1533xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 47) (x1 : v 52) (x2 : v 55) : ¬ v 44 := u4x0 (i1533 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1533x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 47) (x2 : v 52) (x3 : v 55) : False := u4x4 (i1533 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1534xn56 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 48) (x2 : v 52) : ¬ v 56 := u4x3 (i1534 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1534xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 52) (x2 : v 56) : ¬ v 48 := u4x1 (i1534 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1534xn44 (v : Nat → Prop) (h : Inputs v) (x0 : v 48) (x1 : v 52) (x2 : v 56) : ¬ v 44 := u4x0 (i1534 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1534x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 48) (x2 : v 52) (x3 : v 56) : False := u4x4 (i1534 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1536xn55 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 47) (x2 : v 53) : ¬ v 55 := u4x3 (i1536 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1536xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 53) (x2 : v 55) : ¬ v 47 := u4x1 (i1536 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1536xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 47) (x1 : v 53) (x2 : v 55) : ¬ v 45 := u4x0 (i1536 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1536x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 47) (x2 : v 53) (x3 : v 55) : False := u4x4 (i1536 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1537xn56 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 48) (x2 : v 53) : ¬ v 56 := u4x3 (i1537 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1537xn48 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 53) (x2 : v 56) : ¬ v 48 := u4x1 (i1537 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1537xn45 (v : Nat → Prop) (h : Inputs v) (x0 : v 48) (x1 : v 53) (x2 : v 56) : ¬ v 45 := u4x0 (i1537 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1537x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 45) (x1 : v 48) (x2 : v 53) (x3 : v 56) : False := u4x4 (i1537 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1540xn55 (v : Nat → Prop) (h : Inputs v) (x0 : v 47) (x1 : v 48) (x2 : v 56) : ¬ v 55 := u4x2 (i1540 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1540xn47 (v : Nat → Prop) (h : Inputs v) (x0 : v 48) (x1 : v 55) (x2 : v 56) : ¬ v 47 := u4x0 (i1540 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1540x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 47) (x1 : v 48) (x2 : v 55) (x3 : v 56) : False := u4x4 (i1540 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1543xn41 (v : Nat → Prop) (h : Inputs v) (x0 : v 44) (x1 : v 57) (x2 : v 60) : ¬ v 41 := u4x0 (i1543 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1547xn64 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 48) (x2 : v 57) : ¬ v 64 := u4x3 (i1547 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1558xn64 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 48) (x2 : v 59) : ¬ v 64 := u4x3 (i1558 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1575x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 41) (x1 : v 48) (x2 : v 65) (x3 : v 72) : False := u4x4 (i1575 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1586xn72 (v : Nat → Prop) (h : Inputs v) (x0 : v 43) (x1 : v 48) (x2 : v 67) : ¬ v 72 := u4x3 (i1586 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1647xn61 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 54) (x2 : v 62) : ¬ v 61 := u4x2 (i1647 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1648x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 55) (x2 : v 61) (x3 : v 63) : False := u4x4 (i1648 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1650xn63 (v : Nat → Prop) (h : Inputs v) (x0 : v 54) (x1 : v 55) (x2 : v 62) : ¬ v 63 := u4x3 (i1650 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1674xn72 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 56) (x2 : v 68) : ¬ v 72 := u4x3 (i1674 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1676xn71 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 55) (x2 : v 69) : ¬ v 71 := u4x3 (i1676 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1676x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 55) (x2 : v 69) (x3 : v 71) : False := u4x4 (i1676 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1677xn72 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 56) (x2 : v 69) : ¬ v 72 := u4x3 (i1677 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1677xn69 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 56) (x2 : v 72) : ¬ v 69 := u4x2 (i1677 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1680xn71 (v : Nat → Prop) (h : Inputs v) (x0 : v 55) (x1 : v 56) (x2 : v 72) : ¬ v 71 := u4x2 (i1680 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1680x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 55) (x1 : v 56) (x2 : v 71) (x3 : v 72) : False := u4x4 (i1680 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1699xn77 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 53) (x2 : v 76) : ¬ v 77 := u4x3 (i1699 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1699xn76 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 53) (x2 : v 77) : ¬ v 76 := u4x2 (i1699 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1699x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 53) (x2 : v 76) (x3 : v 77) : False := u4x4 (i1699 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1701xn76 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 55) (x2 : v 79) : ¬ v 76 := u4x2 (i1701 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1701xn55 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 76) (x2 : v 79) : ¬ v 55 := u4x1 (i1701 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1701x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 55) (x2 : v 76) (x3 : v 79) : False := u4x4 (i1701 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1702xn80 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 56) (x2 : v 76) : ¬ v 80 := u4x3 (i1702 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1702xn76 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 56) (x2 : v 80) : ¬ v 76 := u4x2 (i1702 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1702xn56 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 76) (x2 : v 80) : ¬ v 56 := u4x1 (i1702 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1702x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 52) (x1 : v 56) (x2 : v 76) (x3 : v 80) : False := u4x4 (i1702 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1704xn79 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 55) (x2 : v 77) : ¬ v 79 := u4x3 (i1704 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1704xn77 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 55) (x2 : v 79) : ¬ v 77 := u4x2 (i1704 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1704xn55 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 77) (x2 : v 79) : ¬ v 55 := u4x1 (i1704 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1705xn77 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 56) (x2 : v 80) : ¬ v 77 := u4x2 (i1705 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1705xn56 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 77) (x2 : v 80) : ¬ v 56 := u4x1 (i1705 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1705x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 53) (x1 : v 56) (x2 : v 77) (x3 : v 80) : False := u4x4 (i1705 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1708xn79 (v : Nat → Prop) (h : Inputs v) (x0 : v 55) (x1 : v 56) (x2 : v 80) : ¬ v 79 := u4x2 (i1708 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1708xn55 (v : Nat → Prop) (h : Inputs v) (x0 : v 56) (x1 : v 79) (x2 : v 80) : ¬ v 55 := u4x0 (i1708 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1711xn65 (v : Nat → Prop) (h : Inputs v) (x0 : v 57) (x1 : v 60) (x2 : v 68) : ¬ v 65 := u4x2 (i1711 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1715x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 57) (x1 : v 64) (x2 : v 65) (x3 : v 72) : False := u4x4 (i1715 v h) (neg2 x0) (neg2 x1) (neg2 x2) (neg2 x3)
theorem q1726xn72 (v : Nat → Prop) (h : Inputs v) (x0 : v 59) (x1 : v 64) (x2 : v 67) : ¬ v 72 := u4x3 (i1726 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q1793xn81 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) : ¬ v 81 := u2x0 (i1793 v h) (neg2 x0)
theorem q1793x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) (x1 : v 82) : False := u2x2 (i1793 v h) (neg2 x0) (neg2 x1)
theorem q1794xn83 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) : ¬ v 83 := u2x1 (i1794 v h) (neg2 x0)
theorem q1794xn81 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 81 := u2x0 (i1794 v h) (neg2 x0)
theorem q1795xn84 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) : ¬ v 84 := u2x1 (i1795 v h) (neg2 x0)
theorem q1795xn81 (v : Nat → Prop) (h : Inputs v) (x0 : v 84) : ¬ v 81 := u2x0 (i1795 v h) (neg2 x0)
theorem q1795x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) (x1 : v 84) : False := u2x2 (i1795 v h) (neg2 x0) (neg2 x1)
theorem q1796xn85 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) : ¬ v 85 := u2x1 (i1796 v h) (neg2 x0)
theorem q1796xn81 (v : Nat → Prop) (h : Inputs v) (x0 : v 85) : ¬ v 81 := u2x0 (i1796 v h) (neg2 x0)
theorem q1796x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) (x1 : v 85) : False := u2x2 (i1796 v h) (neg2 x0) (neg2 x1)
theorem q1798xn87 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) : ¬ v 87 := u2x1 (i1798 v h) (neg2 x0)
theorem q1798xn81 (v : Nat → Prop) (h : Inputs v) (x0 : v 87) : ¬ v 81 := u2x0 (i1798 v h) (neg2 x0)
theorem q1799xn88 (v : Nat → Prop) (h : Inputs v) (x0 : v 81) : ¬ v 88 := u2x1 (i1799 v h) (neg2 x0)
theorem q1799xn81 (v : Nat → Prop) (h : Inputs v) (x0 : v 88) : ¬ v 81 := u2x0 (i1799 v h) (neg2 x0)
theorem q1800xn83 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) : ¬ v 83 := u2x1 (i1800 v h) (neg2 x0)
theorem q1800xn82 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 82 := u2x0 (i1800 v h) (neg2 x0)
theorem q1800x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) (x1 : v 83) : False := u2x2 (i1800 v h) (neg2 x0) (neg2 x1)
theorem q1801x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) (x1 : v 84) : False := u2x2 (i1801 v h) (neg2 x0) (neg2 x1)
theorem q1802x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) (x1 : v 85) : False := u2x2 (i1802 v h) (neg2 x0) (neg2 x1)
theorem q1803x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) (x1 : v 86) : False := u2x2 (i1803 v h) (neg2 x0) (neg2 x1)
theorem q1804x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) (x1 : v 87) : False := u2x2 (i1804 v h) (neg2 x0) (neg2 x1)
theorem q1805x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 82) (x1 : v 88) : False := u2x2 (i1805 v h) (neg2 x0) (neg2 x1)
theorem q1806xn84 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 84 := u2x1 (i1806 v h) (neg2 x0)
theorem q1806xn83 (v : Nat → Prop) (h : Inputs v) (x0 : v 84) : ¬ v 83 := u2x0 (i1806 v h) (neg2 x0)
theorem q1806x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) (x1 : v 84) : False := u2x2 (i1806 v h) (neg2 x0) (neg2 x1)
theorem q1807xn85 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 85 := u2x1 (i1807 v h) (neg2 x0)
theorem q1807xn83 (v : Nat → Prop) (h : Inputs v) (x0 : v 85) : ¬ v 83 := u2x0 (i1807 v h) (neg2 x0)
theorem q1808xn86 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 86 := u2x1 (i1808 v h) (neg2 x0)
theorem q1809xn87 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 87 := u2x1 (i1809 v h) (neg2 x0)
theorem q1809xn83 (v : Nat → Prop) (h : Inputs v) (x0 : v 87) : ¬ v 83 := u2x0 (i1809 v h) (neg2 x0)
theorem q1810xn88 (v : Nat → Prop) (h : Inputs v) (x0 : v 83) : ¬ v 88 := u2x1 (i1810 v h) (neg2 x0)
theorem q1810xn83 (v : Nat → Prop) (h : Inputs v) (x0 : v 88) : ¬ v 83 := u2x0 (i1810 v h) (neg2 x0)
theorem q1811xn85 (v : Nat → Prop) (h : Inputs v) (x0 : v 84) : ¬ v 85 := u2x1 (i1811 v h) (neg2 x0)
theorem q1811xn84 (v : Nat → Prop) (h : Inputs v) (x0 : v 85) : ¬ v 84 := u2x0 (i1811 v h) (neg2 x0)
theorem q1813xn87 (v : Nat → Prop) (h : Inputs v) (x0 : v 84) : ¬ v 87 := u2x1 (i1813 v h) (neg2 x0)
theorem q1813xn84 (v : Nat → Prop) (h : Inputs v) (x0 : v 87) : ¬ v 84 := u2x0 (i1813 v h) (neg2 x0)
theorem q1814xn88 (v : Nat → Prop) (h : Inputs v) (x0 : v 84) : ¬ v 88 := u2x1 (i1814 v h) (neg2 x0)
theorem q1814xn84 (v : Nat → Prop) (h : Inputs v) (x0 : v 88) : ¬ v 84 := u2x0 (i1814 v h) (neg2 x0)
theorem q1814x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 84) (x1 : v 88) : False := u2x2 (i1814 v h) (neg2 x0) (neg2 x1)
theorem q1816xn87 (v : Nat → Prop) (h : Inputs v) (x0 : v 85) : ¬ v 87 := u2x1 (i1816 v h) (neg2 x0)
theorem q1816xn85 (v : Nat → Prop) (h : Inputs v) (x0 : v 87) : ¬ v 85 := u2x0 (i1816 v h) (neg2 x0)
theorem q1817xn88 (v : Nat → Prop) (h : Inputs v) (x0 : v 85) : ¬ v 88 := u2x1 (i1817 v h) (neg2 x0)
theorem q1817xn85 (v : Nat → Prop) (h : Inputs v) (x0 : v 88) : ¬ v 85 := u2x0 (i1817 v h) (neg2 x0)
theorem q1817x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 85) (x1 : v 88) : False := u2x2 (i1817 v h) (neg2 x0) (neg2 x1)
theorem q1820xn88 (v : Nat → Prop) (h : Inputs v) (x0 : v 87) : ¬ v 88 := u2x1 (i1820 v h) (neg2 x0)
theorem q1820xn87 (v : Nat → Prop) (h : Inputs v) (x0 : v 88) : ¬ v 87 := u2x0 (i1820 v h) (neg2 x0)
theorem q1820x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 87) (x1 : v 88) : False := u2x2 (i1820 v h) (neg2 x0) (neg2 x1)
theorem q1821xn90 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 90 := u2x1 (i1821 v h) (neg2 x0)
theorem q1821xn89 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 89 := u2x0 (i1821 v h) (neg2 x0)
theorem q1822xn91 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 91 := u2x1 (i1822 v h) (neg2 x0)
theorem q1822xn89 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) : ¬ v 89 := u2x0 (i1822 v h) (neg2 x0)
theorem q1822x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) (x1 : v 91) : False := u2x2 (i1822 v h) (neg2 x0) (neg2 x1)
theorem q1823xn92 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 92 := u2x1 (i1823 v h) (neg2 x0)
theorem q1823xn89 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) : ¬ v 89 := u2x0 (i1823 v h) (neg2 x0)
theorem q1823x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) (x1 : v 92) : False := u2x2 (i1823 v h) (neg2 x0) (neg2 x1)
theorem q1824xn93 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 93 := u2x1 (i1824 v h) (neg2 x0)
theorem q1824xn89 (v : Nat → Prop) (h : Inputs v) (x0 : v 93) : ¬ v 89 := u2x0 (i1824 v h) (neg2 x0)
theorem q1825xn94 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 94 := u2x1 (i1825 v h) (neg2 x0)
theorem q1826xn95 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 95 := u2x1 (i1826 v h) (neg2 x0)
theorem q1826xn89 (v : Nat → Prop) (h : Inputs v) (x0 : v 95) : ¬ v 89 := u2x0 (i1826 v h) (neg2 x0)
theorem q1827xn96 (v : Nat → Prop) (h : Inputs v) (x0 : v 89) : ¬ v 96 := u2x1 (i1827 v h) (neg2 x0)
theorem q1827xn89 (v : Nat → Prop) (h : Inputs v) (x0 : v 96) : ¬ v 89 := u2x0 (i1827 v h) (neg2 x0)
theorem q1828xn91 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 91 := u2x1 (i1828 v h) (neg2 x0)
theorem q1828xn90 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) : ¬ v 90 := u2x0 (i1828 v h) (neg2 x0)
theorem q1829xn92 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 92 := u2x1 (i1829 v h) (neg2 x0)
theorem q1829xn90 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) : ¬ v 90 := u2x0 (i1829 v h) (neg2 x0)
theorem q1830xn93 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 93 := u2x1 (i1830 v h) (neg2 x0)
theorem q1831xn94 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 94 := u2x1 (i1831 v h) (neg2 x0)
theorem q1832xn95 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 95 := u2x1 (i1832 v h) (neg2 x0)
theorem q1832xn90 (v : Nat → Prop) (h : Inputs v) (x0 : v 95) : ¬ v 90 := u2x0 (i1832 v h) (neg2 x0)
theorem q1833xn96 (v : Nat → Prop) (h : Inputs v) (x0 : v 90) : ¬ v 96 := u2x1 (i1833 v h) (neg2 x0)
theorem q1834xn92 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) : ¬ v 92 := u2x1 (i1834 v h) (neg2 x0)
theorem q1834xn91 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) : ¬ v 91 := u2x0 (i1834 v h) (neg2 x0)
theorem q1835xn93 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) : ¬ v 93 := u2x1 (i1835 v h) (neg2 x0)
theorem q1835xn91 (v : Nat → Prop) (h : Inputs v) (x0 : v 93) : ¬ v 91 := u2x0 (i1835 v h) (neg2 x0)
theorem q1837xn95 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) : ¬ v 95 := u2x1 (i1837 v h) (neg2 x0)
theorem q1837xn91 (v : Nat → Prop) (h : Inputs v) (x0 : v 95) : ¬ v 91 := u2x0 (i1837 v h) (neg2 x0)
theorem q1838xn96 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) : ¬ v 96 := u2x1 (i1838 v h) (neg2 x0)
theorem q1838xn91 (v : Nat → Prop) (h : Inputs v) (x0 : v 96) : ¬ v 91 := u2x0 (i1838 v h) (neg2 x0)
theorem q1838x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 91) (x1 : v 96) : False := u2x2 (i1838 v h) (neg2 x0) (neg2 x1)
theorem q1839xn93 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) : ¬ v 93 := u2x1 (i1839 v h) (neg2 x0)
theorem q1839xn92 (v : Nat → Prop) (h : Inputs v) (x0 : v 93) : ¬ v 92 := u2x0 (i1839 v h) (neg2 x0)
theorem q1841xn95 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) : ¬ v 95 := u2x1 (i1841 v h) (neg2 x0)
theorem q1841xn92 (v : Nat → Prop) (h : Inputs v) (x0 : v 95) : ¬ v 92 := u2x0 (i1841 v h) (neg2 x0)
theorem q1842xn96 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) : ¬ v 96 := u2x1 (i1842 v h) (neg2 x0)
theorem q1842xn92 (v : Nat → Prop) (h : Inputs v) (x0 : v 96) : ¬ v 92 := u2x0 (i1842 v h) (neg2 x0)
theorem q1842x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 92) (x1 : v 96) : False := u2x2 (i1842 v h) (neg2 x0) (neg2 x1)
theorem q1844xn95 (v : Nat → Prop) (h : Inputs v) (x0 : v 93) : ¬ v 95 := u2x1 (i1844 v h) (neg2 x0)
theorem q1844xn93 (v : Nat → Prop) (h : Inputs v) (x0 : v 95) : ¬ v 93 := u2x0 (i1844 v h) (neg2 x0)
theorem q1844x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 93) (x1 : v 95) : False := u2x2 (i1844 v h) (neg2 x0) (neg2 x1)
theorem q1845xn93 (v : Nat → Prop) (h : Inputs v) (x0 : v 96) : ¬ v 93 := u2x0 (i1845 v h) (neg2 x0)
theorem q1845x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 93) (x1 : v 96) : False := u2x2 (i1845 v h) (neg2 x0) (neg2 x1)
theorem q1847xn94 (v : Nat → Prop) (h : Inputs v) (x0 : v 96) : ¬ v 94 := u2x0 (i1847 v h) (neg2 x0)
theorem q1848xn95 (v : Nat → Prop) (h : Inputs v) (x0 : v 96) : ¬ v 95 := u2x0 (i1848 v h) (neg2 x0)
theorem q1848x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 95) (x1 : v 96) : False := u2x2 (i1848 v h) (neg2 x0) (neg2 x1)
theorem q1849xn97 (v : Nat → Prop) (h : Inputs v) (x0 : v 98) : ¬ v 97 := u2x0 (i1849 v h) (neg2 x0)
theorem q1850xn97 (v : Nat → Prop) (h : Inputs v) (x0 : v 99) : ¬ v 97 := u2x0 (i1850 v h) (neg2 x0)
theorem q1851xn100 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) : ¬ v 100 := u2x1 (i1851 v h) (neg2 x0)
theorem q1851xn97 (v : Nat → Prop) (h : Inputs v) (x0 : v 100) : ¬ v 97 := u2x0 (i1851 v h) (neg2 x0)
theorem q1852xn101 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) : ¬ v 101 := u2x1 (i1852 v h) (neg2 x0)
theorem q1852xn97 (v : Nat → Prop) (h : Inputs v) (x0 : v 101) : ¬ v 97 := u2x0 (i1852 v h) (neg2 x0)
theorem q1852x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) (x1 : v 101) : False := u2x2 (i1852 v h) (neg2 x0) (neg2 x1)
theorem q1853xn102 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) : ¬ v 102 := u2x1 (i1853 v h) (neg2 x0)
theorem q1853xn97 (v : Nat → Prop) (h : Inputs v) (x0 : v 102) : ¬ v 97 := u2x0 (i1853 v h) (neg2 x0)
theorem q1856xn98 (v : Nat → Prop) (h : Inputs v) (x0 : v 99) : ¬ v 98 := u2x0 (i1856 v h) (neg2 x0)
theorem q1857xn98 (v : Nat → Prop) (h : Inputs v) (x0 : v 100) : ¬ v 98 := u2x0 (i1857 v h) (neg2 x0)
theorem q1862xn100 (v : Nat → Prop) (h : Inputs v) (x0 : v 99) : ¬ v 100 := u2x1 (i1862 v h) (neg2 x0)
theorem q1863xn101 (v : Nat → Prop) (h : Inputs v) (x0 : v 99) : ¬ v 101 := u2x1 (i1863 v h) (neg2 x0)
theorem q1864xn102 (v : Nat → Prop) (h : Inputs v) (x0 : v 99) : ¬ v 102 := u2x1 (i1864 v h) (neg2 x0)
theorem q1864xn99 (v : Nat → Prop) (h : Inputs v) (x0 : v 102) : ¬ v 99 := u2x0 (i1864 v h) (neg2 x0)
theorem q1867xn100 (v : Nat → Prop) (h : Inputs v) (x0 : v 101) : ¬ v 100 := u2x0 (i1867 v h) (neg2 x0)
theorem q1868xn100 (v : Nat → Prop) (h : Inputs v) (x0 : v 102) : ¬ v 100 := u2x0 (i1868 v h) (neg2 x0)
theorem q1871xn102 (v : Nat → Prop) (h : Inputs v) (x0 : v 101) : ¬ v 102 := u2x1 (i1871 v h) (neg2 x0)
theorem q1871xn101 (v : Nat → Prop) (h : Inputs v) (x0 : v 102) : ¬ v 101 := u2x0 (i1871 v h) (neg2 x0)
theorem q1877xn105 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) : ¬ v 105 := u2x0 (i1877 v h) (neg2 x0)
theorem q1879xn105 (v : Nat → Prop) (h : Inputs v) (x0 : v 108) : ¬ v 105 := u2x0 (i1879 v h) (neg2 x0)
theorem q1880xn109 (v : Nat → Prop) (h : Inputs v) (x0 : v 105) : ¬ v 109 := u2x1 (i1880 v h) (neg2 x0)
theorem q1880xn105 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 105 := u2x0 (i1880 v h) (neg2 x0)
theorem q1881xn110 (v : Nat → Prop) (h : Inputs v) (x0 : v 105) : ¬ v 110 := u2x1 (i1881 v h) (neg2 x0)
theorem q1881xn105 (v : Nat → Prop) (h : Inputs v) (x0 : v 110) : ¬ v 105 := u2x0 (i1881 v h) (neg2 x0)
theorem q1881x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 105) (x1 : v 110) : False := u2x2 (i1881 v h) (neg2 x0) (neg2 x1)
theorem q1884xn106 (v : Nat → Prop) (h : Inputs v) (x0 : v 107) : ¬ v 106 := u2x0 (i1884 v h) (neg2 x0)
theorem q1885xn108 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) : ¬ v 108 := u2x1 (i1885 v h) (neg2 x0)
theorem q1886xn109 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) : ¬ v 109 := u2x1 (i1886 v h) (neg2 x0)
theorem q1886xn106 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 106 := u2x0 (i1886 v h) (neg2 x0)
theorem q1887xn110 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) : ¬ v 110 := u2x1 (i1887 v h) (neg2 x0)
theorem q1887xn106 (v : Nat → Prop) (h : Inputs v) (x0 : v 110) : ¬ v 106 := u2x0 (i1887 v h) (neg2 x0)
theorem q1887x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) (x1 : v 110) : False := u2x2 (i1887 v h) (neg2 x0) (neg2 x1)
theorem q1890xn108 (v : Nat → Prop) (h : Inputs v) (x0 : v 107) : ¬ v 108 := u2x1 (i1890 v h) (neg2 x0)
theorem q1890xn107 (v : Nat → Prop) (h : Inputs v) (x0 : v 108) : ¬ v 107 := u2x0 (i1890 v h) (neg2 x0)
theorem q1891xn109 (v : Nat → Prop) (h : Inputs v) (x0 : v 107) : ¬ v 109 := u2x1 (i1891 v h) (neg2 x0)
theorem q1891xn107 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 107 := u2x0 (i1891 v h) (neg2 x0)
theorem q1892xn107 (v : Nat → Prop) (h : Inputs v) (x0 : v 110) : ¬ v 107 := u2x0 (i1892 v h) (neg2 x0)
theorem q1895xn108 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 108 := u2x0 (i1895 v h) (neg2 x0)
theorem q1896xn108 (v : Nat → Prop) (h : Inputs v) (x0 : v 110) : ¬ v 108 := u2x0 (i1896 v h) (neg2 x0)
theorem q1899xn110 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 110 := u2x1 (i1899 v h) (neg2 x0)
theorem q1899xn109 (v : Nat → Prop) (h : Inputs v) (x0 : v 110) : ¬ v 109 := u2x0 (i1899 v h) (neg2 x0)
theorem q1905xn113 (v : Nat → Prop) (h : Inputs v) (x0 : v 114) : ¬ v 113 := u2x0 (i1905 v h) (neg2 x0)
theorem q1908xn117 (v : Nat → Prop) (h : Inputs v) (x0 : v 113) : ¬ v 117 := u2x1 (i1908 v h) (neg2 x0)
theorem q1908xn113 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) : ¬ v 113 := u2x0 (i1908 v h) (neg2 x0)
theorem q1908x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 113) (x1 : v 117) : False := u2x2 (i1908 v h) (neg2 x0) (neg2 x1)
theorem q1909xn118 (v : Nat → Prop) (h : Inputs v) (x0 : v 113) : ¬ v 118 := u2x1 (i1909 v h) (neg2 x0)
theorem q1909xn113 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 113 := u2x0 (i1909 v h) (neg2 x0)
theorem q1912xn114 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 114 := u2x0 (i1912 v h) (neg2 x0)
theorem q1914xn117 (v : Nat → Prop) (h : Inputs v) (x0 : v 114) : ¬ v 117 := u2x1 (i1914 v h) (neg2 x0)
theorem q1914xn114 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) : ¬ v 114 := u2x0 (i1914 v h) (neg2 x0)
theorem q1914x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 114) (x1 : v 117) : False := u2x2 (i1914 v h) (neg2 x0) (neg2 x1)
theorem q1915xn114 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 114 := u2x0 (i1915 v h) (neg2 x0)
theorem q1918xn116 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 116 := u2x1 (i1918 v h) (neg2 x0)
theorem q1918xn115 (v : Nat → Prop) (h : Inputs v) (x0 : v 116) : ¬ v 115 := u2x0 (i1918 v h) (neg2 x0)
theorem q1919xn117 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 117 := u2x1 (i1919 v h) (neg2 x0)
theorem q1919xn115 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) : ¬ v 115 := u2x0 (i1919 v h) (neg2 x0)
theorem q1919x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) (x1 : v 117) : False := u2x2 (i1919 v h) (neg2 x0) (neg2 x1)
theorem q1920xn118 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 118 := u2x1 (i1920 v h) (neg2 x0)
theorem q1920xn115 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 115 := u2x0 (i1920 v h) (neg2 x0)
theorem q1923xn116 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) : ¬ v 116 := u2x0 (i1923 v h) (neg2 x0)
theorem q1923x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 116) (x1 : v 117) : False := u2x2 (i1923 v h) (neg2 x0) (neg2 x1)
theorem q1924xn116 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 116 := u2x0 (i1924 v h) (neg2 x0)
theorem q1927xn118 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) : ¬ v 118 := u2x1 (i1927 v h) (neg2 x0)
theorem q1927xn117 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 117 := u2x0 (i1927 v h) (neg2 x0)
theorem q1927x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) (x1 : v 118) : False := u2x2 (i1927 v h) (neg2 x0) (neg2 x1)
theorem q1942xn123 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 122) : ¬ v 123 := u3x2 (i1942 v h) (neg2 x0) (neg2 x1)
theorem q1942xn122 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 123) : ¬ v 122 := u3x1 (i1942 v h) (neg2 x0) (neg2 x1)
theorem q2003xn151 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) : ¬ v 151 := u2x0 (i2003 v h) (neg2 x0)
theorem q2005xn152 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 152 := u2x0 (i2005 v h) x0
theorem q2005x97 (v : Nat → Prop) (h : Inputs v) (x0 : v 152) : v 97 := u2x1 (i2005 v h) (neg2 x0)
theorem q2008xn153 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 105) : ¬ v 153 := u2x0 (i2008 v h) x0
theorem q2008x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 153) (x1 : ¬ v 105) : False := u2x2 (i2008 v h) (neg2 x0) x1
theorem q2008x105 (v : Nat → Prop) (h : Inputs v) (x0 : v 153) : v 105 := u2x1 (i2008 v h) (neg2 x0)
theorem q2011xn154 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 113) : ¬ v 154 := u2x0 (i2011 v h) x0
theorem q2016xn155 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 82) : ¬ v 155 := u2x0 (i2016 v h) x0
theorem q2017x123 (v : Nat → Prop) (h : Inputs v) (x0 : v 156) : v 123 := u2x1 (i2017 v h) (neg2 x0)
theorem q2019xn156 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 90) : ¬ v 156 := u2x0 (i2019 v h) x0
theorem q2020x2 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 151) (x1 : ¬ v 152) (x2 : ¬ v 153) (x3 : ¬ v 154) (x4 : ¬ v 155) (x5 : ¬ v 156) : v 2 := u7x0 (i2020 v h) x0 x1 x2 x3 x4 x5
theorem q2020x153 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 2) (x1 : ¬ v 151) (x2 : ¬ v 152) (x3 : ¬ v 154) (x4 : ¬ v 155) (x5 : ¬ v 156) : v 153 := u7x3 (i2020 v h) x0 x1 x2 x3 x4 x5
theorem q2022xn157 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) : ¬ v 157 := u2x0 (i2022 v h) (neg2 x0)
theorem q2022x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 157) (x1 : v 126) : False := u2x2 (i2022 v h) (neg2 x0) (neg2 x1)
theorem q2024xn158 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 158 := u2x0 (i2024 v h) x0
theorem q2027xn159 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 105) : ¬ v 159 := u2x0 (i2027 v h) x0
theorem q2027x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 159) (x1 : ¬ v 105) : False := u2x2 (i2027 v h) (neg2 x0) x1
theorem q2030xn160 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 113) : ¬ v 160 := u2x0 (i2030 v h) x0
theorem q2030x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 160) (x1 : ¬ v 113) : False := u2x2 (i2030 v h) (neg2 x0) x1
theorem q2034xn161 (v : Nat → Prop) (h : Inputs v) (x0 : v 137) : ¬ v 161 := u2x0 (i2034 v h) (neg2 x0)
theorem q2035xn161 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 83) : ¬ v 161 := u2x0 (i2035 v h) x0
theorem q2035x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 161) (x1 : ¬ v 83) : False := u2x2 (i2035 v h) (neg2 x0) x1
theorem q2035x83 (v : Nat → Prop) (h : Inputs v) (x0 : v 161) : v 83 := u2x1 (i2035 v h) (neg2 x0)
theorem q2036x123 (v : Nat → Prop) (h : Inputs v) (x0 : v 162) : v 123 := u2x1 (i2036 v h) (neg2 x0)
theorem q2037xn162 (v : Nat → Prop) (h : Inputs v) (x0 : v 145) : ¬ v 162 := u2x0 (i2037 v h) (neg2 x0)
theorem q2038xn162 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 91) : ¬ v 162 := u2x0 (i2038 v h) x0
theorem q2038x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 162) (x1 : ¬ v 91) : False := u2x2 (i2038 v h) (neg2 x0) x1
theorem q2038x91 (v : Nat → Prop) (h : Inputs v) (x0 : v 162) : v 91 := u2x1 (i2038 v h) (neg2 x0)
theorem q2039x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 3) (x1 : ¬ v 157) (x2 : ¬ v 158) (x3 : ¬ v 159) (x4 : ¬ v 160) (x5 : ¬ v 161) (x6 : ¬ v 162) : False := u7x7 (i2039 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2039x3 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 157) (x1 : ¬ v 158) (x2 : ¬ v 159) (x3 : ¬ v 160) (x4 : ¬ v 161) (x5 : ¬ v 162) : v 3 := u7x0 (i2039 v h) x0 x1 x2 x3 x4 x5
theorem q2039x162 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 3) (x1 : ¬ v 157) (x2 : ¬ v 158) (x3 : ¬ v 159) (x4 : ¬ v 160) (x5 : ¬ v 161) : v 162 := u7x6 (i2039 v h) x0 x1 x2 x3 x4 x5
theorem q2041xn163 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) : ¬ v 163 := u2x0 (i2041 v h) (neg2 x0)
theorem q2041x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 163) (x1 : v 127) : False := u2x2 (i2041 v h) (neg2 x0) (neg2 x1)
theorem q2042xn163 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 52) : ¬ v 163 := u2x0 (i2042 v h) x0
theorem q2043xn164 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 164 := u2x0 (i2043 v h) x0
theorem q2044xn164 (v : Nat → Prop) (h : Inputs v) (x0 : v 100) : ¬ v 164 := u2x0 (i2044 v h) (neg2 x0)
theorem q2046xn165 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 105) : ¬ v 165 := u2x0 (i2046 v h) x0
theorem q2046x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 165) (x1 : ¬ v 105) : False := u2x2 (i2046 v h) (neg2 x0) x1
theorem q2049xn166 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 113) : ¬ v 166 := u2x0 (i2049 v h) x0
theorem q2049x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 166) (x1 : ¬ v 113) : False := u2x2 (i2049 v h) (neg2 x0) x1
theorem q2054xn167 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 84) : ¬ v 167 := u2x0 (i2054 v h) x0
theorem q2054x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 167) (x1 : ¬ v 84) : False := u2x2 (i2054 v h) (neg2 x0) x1
theorem q2054x84 (v : Nat → Prop) (h : Inputs v) (x0 : v 167) : v 84 := u2x1 (i2054 v h) (neg2 x0)
theorem q2055xn168 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 123) : ¬ v 168 := u2x0 (i2055 v h) x0
theorem q2056xn168 (v : Nat → Prop) (h : Inputs v) (x0 : v 146) : ¬ v 168 := u2x0 (i2056 v h) (neg2 x0)
theorem q2057xn168 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 92) : ¬ v 168 := u2x0 (i2057 v h) x0
theorem q2057x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 168) (x1 : ¬ v 92) : False := u2x2 (i2057 v h) (neg2 x0) x1
theorem q2058x4 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 163) (x1 : ¬ v 164) (x2 : ¬ v 165) (x3 : ¬ v 166) (x4 : ¬ v 167) (x5 : ¬ v 168) : v 4 := u7x0 (i2058 v h) x0 x1 x2 x3 x4 x5
theorem q2058x167 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 4) (x1 : ¬ v 163) (x2 : ¬ v 164) (x3 : ¬ v 165) (x4 : ¬ v 166) (x5 : ¬ v 168) : v 167 := u7x5 (i2058 v h) x0 x1 x2 x3 x4 x5
theorem q2061xn169 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 53) : ¬ v 169 := u2x0 (i2061 v h) x0
theorem q2062xn170 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 170 := u2x0 (i2062 v h) x0
theorem q2066xn171 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 171 := u2x0 (i2066 v h) (neg2 x0)
theorem q2068xn172 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 113) : ¬ v 172 := u2x0 (i2068 v h) x0
theorem q2073xn173 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 85) : ¬ v 173 := u2x0 (i2073 v h) x0
theorem q2073x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 173) (x1 : ¬ v 85) : False := u2x2 (i2073 v h) (neg2 x0) x1
theorem q2073x85 (v : Nat → Prop) (h : Inputs v) (x0 : v 173) : v 85 := u2x1 (i2073 v h) (neg2 x0)
theorem q2074xn174 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 123) : ¬ v 174 := u2x0 (i2074 v h) x0
theorem q2076xn174 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 93) : ¬ v 174 := u2x0 (i2076 v h) x0
theorem q2077x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 5) (x1 : ¬ v 169) (x2 : ¬ v 170) (x3 : ¬ v 171) (x4 : ¬ v 172) (x5 : ¬ v 173) (x6 : ¬ v 174) : False := u7x7 (i2077 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2077x5 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 169) (x1 : ¬ v 170) (x2 : ¬ v 171) (x3 : ¬ v 172) (x4 : ¬ v 173) (x5 : ¬ v 174) : v 5 := u7x0 (i2077 v h) x0 x1 x2 x3 x4 x5
theorem q2077x173 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 5) (x1 : ¬ v 169) (x2 : ¬ v 170) (x3 : ¬ v 171) (x4 : ¬ v 172) (x5 : ¬ v 174) : v 173 := u7x5 (i2077 v h) x0 x1 x2 x3 x4 x5
theorem q2080x54 (v : Nat → Prop) (h : Inputs v) (x0 : v 175) : v 54 := u2x1 (i2080 v h) (neg2 x0)
theorem q2081xn176 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 176 := u2x0 (i2081 v h) x0
theorem q2084xn177 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 105) : ¬ v 177 := u2x0 (i2084 v h) x0
theorem q2088xn178 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 178 := u2x0 (i2088 v h) (neg2 x0)
theorem q2092xn179 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 86) : ¬ v 179 := u2x0 (i2092 v h) x0
theorem q2095xn180 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 94) : ¬ v 180 := u2x0 (i2095 v h) x0
theorem q2096x175 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 6) (x1 : ¬ v 176) (x2 : ¬ v 177) (x3 : ¬ v 178) (x4 : ¬ v 179) (x5 : ¬ v 180) : v 175 := u7x1 (i2096 v h) x0 x1 x2 x3 x4 x5
theorem q2099xn181 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 55) : ¬ v 181 := u2x0 (i2099 v h) x0
theorem q2099x55 (v : Nat → Prop) (h : Inputs v) (x0 : v 181) : v 55 := u2x1 (i2099 v h) (neg2 x0)
theorem q2100xn182 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 182 := u2x0 (i2100 v h) x0
theorem q2103xn183 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 105) : ¬ v 183 := u2x0 (i2103 v h) x0
theorem q2106xn184 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 113) : ¬ v 184 := u2x0 (i2106 v h) x0
theorem q2111xn185 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 87) : ¬ v 185 := u2x0 (i2111 v h) x0
theorem q2114xn186 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 95) : ¬ v 186 := u2x0 (i2114 v h) x0
theorem q2115x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 7) (x1 : ¬ v 181) (x2 : ¬ v 182) (x3 : ¬ v 183) (x4 : ¬ v 184) (x5 : ¬ v 185) (x6 : ¬ v 186) : False := u7x7 (i2115 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2115x7 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 181) (x1 : ¬ v 182) (x2 : ¬ v 183) (x3 : ¬ v 184) (x4 : ¬ v 185) (x5 : ¬ v 186) : v 7 := u7x0 (i2115 v h) x0 x1 x2 x3 x4 x5
theorem q2115x181 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 7) (x1 : ¬ v 182) (x2 : ¬ v 183) (x3 : ¬ v 184) (x4 : ¬ v 185) (x5 : ¬ v 186) : v 181 := u7x1 (i2115 v h) x0 x1 x2 x3 x4 x5
theorem q2118xn187 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 56) : ¬ v 187 := u2x0 (i2118 v h) x0
theorem q2119xn188 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 97) : ¬ v 188 := u2x0 (i2119 v h) x0
theorem q2122xn189 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 105) : ¬ v 189 := u2x0 (i2122 v h) x0
theorem q2125xn190 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 113) : ¬ v 190 := u2x0 (i2125 v h) x0
theorem q2130xn191 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 88) : ¬ v 191 := u2x0 (i2130 v h) x0
theorem q2130x88 (v : Nat → Prop) (h : Inputs v) (x0 : v 191) : v 88 := u2x1 (i2130 v h) (neg2 x0)
theorem q2131xn192 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 123) : ¬ v 192 := u2x0 (i2131 v h) x0
theorem q2133xn192 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 96) : ¬ v 192 := u2x0 (i2133 v h) x0
theorem q2134x8 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 187) (x1 : ¬ v 188) (x2 : ¬ v 189) (x3 : ¬ v 190) (x4 : ¬ v 191) (x5 : ¬ v 192) : v 8 := u7x0 (i2134 v h) x0 x1 x2 x3 x4 x5
theorem q2134x191 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 8) (x1 : ¬ v 187) (x2 : ¬ v 188) (x3 : ¬ v 189) (x4 : ¬ v 190) (x5 : ¬ v 192) : v 191 := u7x5 (i2134 v h) x0 x1 x2 x3 x4 x5
theorem q2144xn144 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 136) : ¬ v 144 := u3x2 (i2144 v h) (neg2 x0) (neg2 x1)
theorem q2144xn136 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 144) : ¬ v 136 := u3x1 (i2144 v h) (neg2 x0) (neg2 x1)
theorem q2144x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 136) (x2 : v 144) : False := u3x3 (i2144 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q2156xn193 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : ¬ v 9) : ¬ v 193 := u3x0 (i2156 v h) (neg2 x0) x1
theorem q2163xn194 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 194 := u2x0 (i2163 v h) x0
theorem q2171xn195 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 195 := u2x0 (i2171 v h) x0
theorem q2179xn196 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 196 := u2x0 (i2179 v h) x0
theorem q2187x136 (v : Nat → Prop) (h : Inputs v) (x0 : v 197) : v 136 := u2x1 (i2187 v h) (neg2 x0)
theorem q2188xn122 (v : Nat → Prop) (h : Inputs v) (x0 : v 197) (x1 : ¬ v 9) : ¬ v 122 := u3x1 (i2188 v h) (neg2 x0) x1
theorem q2192x14 (v : Nat → Prop) (h : Inputs v) (x0 : v 197) (x1 : v 140) : v 14 := u3x2 (i2192 v h) (neg2 x0) (neg2 x1)
theorem q2195xn198 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 144) : ¬ v 198 := u2x0 (i2195 v h) x0
theorem q2195x144 (v : Nat → Prop) (h : Inputs v) (x0 : v 198) : v 144 := u2x1 (i2195 v h) (neg2 x0)
theorem q2196xn123 (v : Nat → Prop) (h : Inputs v) (x0 : v 198) (x1 : ¬ v 9) : ¬ v 123 := u3x1 (i2196 v h) (neg2 x0) x1
theorem q2203x197 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 193) (x1 : ¬ v 194) (x2 : ¬ v 195) (x3 : ¬ v 196) (x4 : ¬ v 198) : v 197 := u6x4 (i2203 v h) x0 x1 x2 x3 x4
theorem q2205xn199 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) : ¬ v 199 := u2x0 (i2205 v h) (neg2 x0)
theorem q2207xn200 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 200 := u2x0 (i2207 v h) x0
theorem q2210xn201 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 201 := u2x0 (i2210 v h) x0
theorem q2213xn202 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 202 := u2x0 (i2213 v h) x0
theorem q2213x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 202) (x1 : ¬ v 114) : False := u2x2 (i2213 v h) (neg2 x0) x1
theorem q2216xn203 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 136) : ¬ v 203 := u2x0 (i2216 v h) x0
theorem q2216x136 (v : Nat → Prop) (h : Inputs v) (x0 : v 203) : v 136 := u2x1 (i2216 v h) (neg2 x0)
theorem q2218xn203 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 81) : ¬ v 203 := u2x0 (i2218 v h) x0
theorem q2218x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 203) (x1 : ¬ v 81) : False := u2x2 (i2218 v h) (neg2 x0) x1
theorem q2219xn204 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 144) : ¬ v 204 := u2x0 (i2219 v h) x0
theorem q2221xn204 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 89) : ¬ v 204 := u2x0 (i2221 v h) x0
theorem q2221x89 (v : Nat → Prop) (h : Inputs v) (x0 : v 204) : v 89 := u2x1 (i2221 v h) (neg2 x0)
theorem q2222x9 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 199) (x1 : ¬ v 200) (x2 : ¬ v 201) (x3 : ¬ v 202) (x4 : ¬ v 203) (x5 : ¬ v 204) : v 9 := u7x0 (i2222 v h) x0 x1 x2 x3 x4 x5
theorem q2222x203 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 9) (x1 : ¬ v 199) (x2 : ¬ v 200) (x3 : ¬ v 201) (x4 : ¬ v 202) (x5 : ¬ v 204) : v 203 := u7x5 (i2222 v h) x0 x1 x2 x3 x4 x5
theorem q2224xn205 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) : ¬ v 205 := u2x0 (i2224 v h) (neg2 x0)
theorem q2224x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 205) (x1 : v 126) : False := u2x2 (i2224 v h) (neg2 x0) (neg2 x1)
theorem q2225x51 (v : Nat → Prop) (h : Inputs v) (x0 : v 205) : v 51 := u2x1 (i2225 v h) (neg2 x0)
theorem q2226xn206 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 206 := u2x0 (i2226 v h) x0
theorem q2226x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 206) (x1 : ¬ v 98) : False := u2x2 (i2226 v h) (neg2 x0) x1
theorem q2227xn206 (v : Nat → Prop) (h : Inputs v) (x0 : v 99) : ¬ v 206 := u2x0 (i2227 v h) (neg2 x0)
theorem q2229xn207 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 207 := u2x0 (i2229 v h) x0
theorem q2229x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 207) (x1 : ¬ v 106) : False := u2x2 (i2229 v h) (neg2 x0) x1
theorem q2232xn208 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 208 := u2x0 (i2232 v h) x0
theorem q2232x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 208) (x1 : ¬ v 114) : False := u2x2 (i2232 v h) (neg2 x0) x1
theorem q2233xn208 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 208 := u2x0 (i2233 v h) (neg2 x0)
theorem q2235x136 (v : Nat → Prop) (h : Inputs v) (x0 : v 209) : v 136 := u2x1 (i2235 v h) (neg2 x0)
theorem q2236xn209 (v : Nat → Prop) (h : Inputs v) (x0 : v 137) : ¬ v 209 := u2x0 (i2236 v h) (neg2 x0)
theorem q2236xn137 (v : Nat → Prop) (h : Inputs v) (x0 : v 209) : ¬ v 137 := u2x1 (i2236 v h) (neg2 x0)
theorem q2237xn209 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 83) : ¬ v 209 := u2x0 (i2237 v h) x0
theorem q2237x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 209) (x1 : ¬ v 83) : False := u2x2 (i2237 v h) (neg2 x0) x1
theorem q2237x83 (v : Nat → Prop) (h : Inputs v) (x0 : v 209) : v 83 := u2x1 (i2237 v h) (neg2 x0)
theorem q2238x144 (v : Nat → Prop) (h : Inputs v) (x0 : v 210) : v 144 := u2x1 (i2238 v h) (neg2 x0)
theorem q2239xn210 (v : Nat → Prop) (h : Inputs v) (x0 : v 145) : ¬ v 210 := u2x0 (i2239 v h) (neg2 x0)
theorem q2239xn145 (v : Nat → Prop) (h : Inputs v) (x0 : v 210) : ¬ v 145 := u2x1 (i2239 v h) (neg2 x0)
theorem q2240xn210 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 91) : ¬ v 210 := u2x0 (i2240 v h) x0
theorem q2240x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 210) (x1 : ¬ v 91) : False := u2x2 (i2240 v h) (neg2 x0) x1
theorem q2240x91 (v : Nat → Prop) (h : Inputs v) (x0 : v 210) : v 91 := u2x1 (i2240 v h) (neg2 x0)
theorem q2241x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 11) (x1 : ¬ v 205) (x2 : ¬ v 206) (x3 : ¬ v 207) (x4 : ¬ v 208) (x5 : ¬ v 209) (x6 : ¬ v 210) : False := u7x7 (i2241 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2241x11 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 205) (x1 : ¬ v 206) (x2 : ¬ v 207) (x3 : ¬ v 208) (x4 : ¬ v 209) (x5 : ¬ v 210) : v 11 := u7x0 (i2241 v h) x0 x1 x2 x3 x4 x5
theorem q2241x205 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 11) (x1 : ¬ v 206) (x2 : ¬ v 207) (x3 : ¬ v 208) (x4 : ¬ v 209) (x5 : ¬ v 210) : v 205 := u7x1 (i2241 v h) x0 x1 x2 x3 x4 x5
theorem q2241x209 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 11) (x1 : ¬ v 205) (x2 : ¬ v 206) (x3 : ¬ v 207) (x4 : ¬ v 208) (x5 : ¬ v 210) : v 209 := u7x5 (i2241 v h) x0 x1 x2 x3 x4 x5
theorem q2241x210 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 11) (x1 : ¬ v 205) (x2 : ¬ v 206) (x3 : ¬ v 207) (x4 : ¬ v 208) (x5 : ¬ v 209) : v 210 := u7x6 (i2241 v h) x0 x1 x2 x3 x4 x5
theorem q2243xn211 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) : ¬ v 211 := u2x0 (i2243 v h) (neg2 x0)
theorem q2243x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 211) (x1 : v 127) : False := u2x2 (i2243 v h) (neg2 x0) (neg2 x1)
theorem q2244xn211 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 52) : ¬ v 211 := u2x0 (i2244 v h) x0
theorem q2244x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 211) (x1 : ¬ v 52) : False := u2x2 (i2244 v h) (neg2 x0) x1
theorem q2245xn212 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 212 := u2x0 (i2245 v h) x0
theorem q2245x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 212) (x1 : ¬ v 98) : False := u2x2 (i2245 v h) (neg2 x0) x1
theorem q2246xn212 (v : Nat → Prop) (h : Inputs v) (x0 : v 100) : ¬ v 212 := u2x0 (i2246 v h) (neg2 x0)
theorem q2248xn213 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 213 := u2x0 (i2248 v h) x0
theorem q2248x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 213) (x1 : ¬ v 106) : False := u2x2 (i2248 v h) (neg2 x0) x1
theorem q2251xn214 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 214 := u2x0 (i2251 v h) x0
theorem q2251x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 214) (x1 : ¬ v 114) : False := u2x2 (i2251 v h) (neg2 x0) x1
theorem q2254xn215 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 136) : ¬ v 215 := u2x0 (i2254 v h) x0
theorem q2255xn215 (v : Nat → Prop) (h : Inputs v) (x0 : v 138) : ¬ v 215 := u2x0 (i2255 v h) (neg2 x0)
theorem q2255xn138 (v : Nat → Prop) (h : Inputs v) (x0 : v 215) : ¬ v 138 := u2x1 (i2255 v h) (neg2 x0)
theorem q2256xn215 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 84) : ¬ v 215 := u2x0 (i2256 v h) x0
theorem q2256x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 215) (x1 : ¬ v 84) : False := u2x2 (i2256 v h) (neg2 x0) x1
theorem q2256x84 (v : Nat → Prop) (h : Inputs v) (x0 : v 215) : v 84 := u2x1 (i2256 v h) (neg2 x0)
theorem q2257xn216 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 144) : ¬ v 216 := u2x0 (i2257 v h) x0
theorem q2258xn216 (v : Nat → Prop) (h : Inputs v) (x0 : v 146) : ¬ v 216 := u2x0 (i2258 v h) (neg2 x0)
theorem q2259xn216 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 92) : ¬ v 216 := u2x0 (i2259 v h) x0
theorem q2259x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 216) (x1 : ¬ v 92) : False := u2x2 (i2259 v h) (neg2 x0) x1
theorem q2260x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 12) (x1 : ¬ v 211) (x2 : ¬ v 212) (x3 : ¬ v 213) (x4 : ¬ v 214) (x5 : ¬ v 215) (x6 : ¬ v 216) : False := u7x7 (i2260 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2260x12 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 211) (x1 : ¬ v 212) (x2 : ¬ v 213) (x3 : ¬ v 214) (x4 : ¬ v 215) (x5 : ¬ v 216) : v 12 := u7x0 (i2260 v h) x0 x1 x2 x3 x4 x5
theorem q2260x211 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 12) (x1 : ¬ v 212) (x2 : ¬ v 213) (x3 : ¬ v 214) (x4 : ¬ v 215) (x5 : ¬ v 216) : v 211 := u7x1 (i2260 v h) x0 x1 x2 x3 x4 x5
theorem q2260x215 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 12) (x1 : ¬ v 211) (x2 : ¬ v 212) (x3 : ¬ v 213) (x4 : ¬ v 214) (x5 : ¬ v 216) : v 215 := u7x5 (i2260 v h) x0 x1 x2 x3 x4 x5
theorem q2263xn217 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 53) : ¬ v 217 := u2x0 (i2263 v h) x0
theorem q2264xn218 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 218 := u2x0 (i2264 v h) x0
theorem q2267xn219 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 219 := u2x0 (i2267 v h) x0
theorem q2268xn219 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 219 := u2x0 (i2268 v h) (neg2 x0)
theorem q2270xn220 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 220 := u2x0 (i2270 v h) x0
theorem q2273xn221 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 136) : ¬ v 221 := u2x0 (i2273 v h) x0
theorem q2275xn221 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 85) : ¬ v 221 := u2x0 (i2275 v h) x0
theorem q2275x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 221) (x1 : ¬ v 85) : False := u2x2 (i2275 v h) (neg2 x0) x1
theorem q2276xn222 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 144) : ¬ v 222 := u2x0 (i2276 v h) x0
theorem q2278xn222 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 93) : ¬ v 222 := u2x0 (i2278 v h) x0
theorem q2279x13 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 217) (x1 : ¬ v 218) (x2 : ¬ v 219) (x3 : ¬ v 220) (x4 : ¬ v 221) (x5 : ¬ v 222) : v 13 := u7x0 (i2279 v h) x0 x1 x2 x3 x4 x5
theorem q2301xn229 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 55) : ¬ v 229 := u2x0 (i2301 v h) x0
theorem q2302xn230 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 230 := u2x0 (i2302 v h) x0
theorem q2305xn231 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 231 := u2x0 (i2305 v h) x0
theorem q2308xn232 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 232 := u2x0 (i2308 v h) x0
theorem q2311xn233 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 136) : ¬ v 233 := u2x0 (i2311 v h) x0
theorem q2313xn233 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 87) : ¬ v 233 := u2x0 (i2313 v h) x0
theorem q2313x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 233) (x1 : ¬ v 87) : False := u2x2 (i2313 v h) (neg2 x0) x1
theorem q2314xn234 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 144) : ¬ v 234 := u2x0 (i2314 v h) x0
theorem q2316xn234 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 95) : ¬ v 234 := u2x0 (i2316 v h) x0
theorem q2317x15 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 229) (x1 : ¬ v 230) (x2 : ¬ v 231) (x3 : ¬ v 232) (x4 : ¬ v 233) (x5 : ¬ v 234) : v 15 := u7x0 (i2317 v h) x0 x1 x2 x3 x4 x5
theorem q2320xn235 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 56) : ¬ v 235 := u2x0 (i2320 v h) x0
theorem q2321xn236 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 98) : ¬ v 236 := u2x0 (i2321 v h) x0
theorem q2324xn237 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 106) : ¬ v 237 := u2x0 (i2324 v h) x0
theorem q2327xn238 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 114) : ¬ v 238 := u2x0 (i2327 v h) x0
theorem q2330xn239 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 136) : ¬ v 239 := u2x0 (i2330 v h) x0
theorem q2332xn239 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 88) : ¬ v 239 := u2x0 (i2332 v h) x0
theorem q2332x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 239) (x1 : ¬ v 88) : False := u2x2 (i2332 v h) (neg2 x0) x1
theorem q2333xn240 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 144) : ¬ v 240 := u2x0 (i2333 v h) x0
theorem q2335xn240 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 96) : ¬ v 240 := u2x0 (i2335 v h) x0
theorem q2336x16 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 235) (x1 : ¬ v 236) (x2 : ¬ v 237) (x3 : ¬ v 238) (x4 : ¬ v 239) (x5 : ¬ v 240) : v 16 := u7x0 (i2336 v h) x0 x1 x2 x3 x4 x5
theorem q2343xn107 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 145) : ¬ v 107 := u3x1 (i2343 v h) (neg2 x0) (neg2 x1)
theorem q2344xn115 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 137) : ¬ v 115 := u3x1 (i2344 v h) (neg2 x0) (neg2 x1)
theorem q2346xn145 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 137) : ¬ v 145 := u3x2 (i2346 v h) (neg2 x0) (neg2 x1)
theorem q2346xn137 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 145) : ¬ v 137 := u3x1 (i2346 v h) (neg2 x0) (neg2 x1)
theorem q2346x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 137) (x2 : v 145) : False := u3x3 (i2346 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q2358xn241 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : ¬ v 17) : ¬ v 241 := u3x0 (i2358 v h) (neg2 x0) x1
theorem q2359xn241 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : ¬ v 18) : ¬ v 241 := u3x0 (i2359 v h) (neg2 x0) x1
theorem q2365xn242 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 242 := u2x0 (i2365 v h) x0
theorem q2373xn243 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 243 := u2x0 (i2373 v h) x0
theorem q2381xn244 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 244 := u2x0 (i2381 v h) x0
theorem q2389xn245 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 245 := u2x0 (i2389 v h) x0
theorem q2389x137 (v : Nat → Prop) (h : Inputs v) (x0 : v 245) : v 137 := u2x1 (i2389 v h) (neg2 x0)
theorem q2390xn122 (v : Nat → Prop) (h : Inputs v) (x0 : v 245) (x1 : ¬ v 17) : ¬ v 122 := u3x1 (i2390 v h) (neg2 x0) x1
theorem q2393x21 (v : Nat → Prop) (h : Inputs v) (x0 : v 245) (x1 : v 139) : v 21 := u3x2 (i2393 v h) (neg2 x0) (neg2 x1)
theorem q2394x22 (v : Nat → Prop) (h : Inputs v) (x0 : v 245) (x1 : v 140) : v 22 := u3x2 (i2394 v h) (neg2 x0) (neg2 x1)
theorem q2397xn246 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 246 := u2x0 (i2397 v h) x0
theorem q2397x145 (v : Nat → Prop) (h : Inputs v) (x0 : v 246) : v 145 := u2x1 (i2397 v h) (neg2 x0)
theorem q2399xn144 (v : Nat → Prop) (h : Inputs v) (x0 : v 246) (x1 : ¬ v 18) : ¬ v 144 := u3x1 (i2399 v h) (neg2 x0) x1
theorem q2405x245 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 241) (x1 : ¬ v 242) (x2 : ¬ v 243) (x3 : ¬ v 244) (x4 : ¬ v 246) : v 245 := u6x4 (i2405 v h) x0 x1 x2 x3 x4
theorem q2405x246 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 241) (x1 : ¬ v 242) (x2 : ¬ v 243) (x3 : ¬ v 244) (x4 : ¬ v 245) : v 246 := u6x5 (i2405 v h) x0 x1 x2 x3 x4
theorem q2407xn247 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) : ¬ v 247 := u2x0 (i2407 v h) (neg2 x0)
theorem q2407x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 247) (x1 : v 121) : False := u2x2 (i2407 v h) (neg2 x0) (neg2 x1)
theorem q2409xn248 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 248 := u2x0 (i2409 v h) x0
theorem q2409x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 248) (x1 : ¬ v 99) : False := u2x2 (i2409 v h) (neg2 x0) x1
theorem q2412xn249 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 249 := u2x0 (i2412 v h) x0
theorem q2412x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 249) (x1 : ¬ v 107) : False := u2x2 (i2412 v h) (neg2 x0) x1
theorem q2415xn250 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 250 := u2x0 (i2415 v h) x0
theorem q2415x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 250) (x1 : ¬ v 115) : False := u2x2 (i2415 v h) (neg2 x0) x1
theorem q2415x115 (v : Nat → Prop) (h : Inputs v) (x0 : v 250) : v 115 := u2x1 (i2415 v h) (neg2 x0)
theorem q2418xn251 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 251 := u2x0 (i2418 v h) x0
theorem q2418x137 (v : Nat → Prop) (h : Inputs v) (x0 : v 251) : v 137 := u2x1 (i2418 v h) (neg2 x0)
theorem q2420xn251 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 81) : ¬ v 251 := u2x0 (i2420 v h) x0
theorem q2420x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 251) (x1 : ¬ v 81) : False := u2x2 (i2420 v h) (neg2 x0) x1
theorem q2420x81 (v : Nat → Prop) (h : Inputs v) (x0 : v 251) : v 81 := u2x1 (i2420 v h) (neg2 x0)
theorem q2421xn252 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 252 := u2x0 (i2421 v h) x0
theorem q2421x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 252) (x1 : ¬ v 145) : False := u2x2 (i2421 v h) (neg2 x0) x1
theorem q2421x145 (v : Nat → Prop) (h : Inputs v) (x0 : v 252) : v 145 := u2x1 (i2421 v h) (neg2 x0)
theorem q2422xn123 (v : Nat → Prop) (h : Inputs v) (x0 : v 252) : ¬ v 123 := u2x1 (i2422 v h) (neg2 x0)
theorem q2423xn252 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 89) : ¬ v 252 := u2x0 (i2423 v h) x0
theorem q2423x89 (v : Nat → Prop) (h : Inputs v) (x0 : v 252) : v 89 := u2x1 (i2423 v h) (neg2 x0)
theorem q2424x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 17) (x1 : ¬ v 247) (x2 : ¬ v 248) (x3 : ¬ v 249) (x4 : ¬ v 250) (x5 : ¬ v 251) (x6 : ¬ v 252) : False := u7x7 (i2424 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2424x17 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 247) (x1 : ¬ v 248) (x2 : ¬ v 249) (x3 : ¬ v 250) (x4 : ¬ v 251) (x5 : ¬ v 252) : v 17 := u7x0 (i2424 v h) x0 x1 x2 x3 x4 x5
theorem q2424x251 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 17) (x1 : ¬ v 247) (x2 : ¬ v 248) (x3 : ¬ v 249) (x4 : ¬ v 250) (x5 : ¬ v 252) : v 251 := u7x5 (i2424 v h) x0 x1 x2 x3 x4 x5
theorem q2424x252 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 17) (x1 : ¬ v 247) (x2 : ¬ v 248) (x3 : ¬ v 249) (x4 : ¬ v 250) (x5 : ¬ v 251) : v 252 := u7x6 (i2424 v h) x0 x1 x2 x3 x4 x5
theorem q2425x126 (v : Nat → Prop) (h : Inputs v) (x0 : v 253) : v 126 := u2x1 (i2425 v h) (neg2 x0)
theorem q2426xn125 (v : Nat → Prop) (h : Inputs v) (x0 : v 253) : ¬ v 125 := u2x1 (i2426 v h) (neg2 x0)
theorem q2428xn254 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 254 := u2x0 (i2428 v h) x0
theorem q2428x99 (v : Nat → Prop) (h : Inputs v) (x0 : v 254) : v 99 := u2x1 (i2428 v h) (neg2 x0)
theorem q2431xn255 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 255 := u2x0 (i2431 v h) x0
theorem q2431x107 (v : Nat → Prop) (h : Inputs v) (x0 : v 255) : v 107 := u2x1 (i2431 v h) (neg2 x0)
theorem q2432xn106 (v : Nat → Prop) (h : Inputs v) (x0 : v 255) : ¬ v 106 := u2x1 (i2432 v h) (neg2 x0)
theorem q2434xn256 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 256 := u2x0 (i2434 v h) x0
theorem q2434x115 (v : Nat → Prop) (h : Inputs v) (x0 : v 256) : v 115 := u2x1 (i2434 v h) (neg2 x0)
theorem q2435xn114 (v : Nat → Prop) (h : Inputs v) (x0 : v 256) : ¬ v 114 := u2x1 (i2435 v h) (neg2 x0)
theorem q2437xn257 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 257 := u2x0 (i2437 v h) x0
theorem q2437x137 (v : Nat → Prop) (h : Inputs v) (x0 : v 257) : v 137 := u2x1 (i2437 v h) (neg2 x0)
theorem q2438xn136 (v : Nat → Prop) (h : Inputs v) (x0 : v 257) : ¬ v 136 := u2x1 (i2438 v h) (neg2 x0)
theorem q2439xn257 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 82) : ¬ v 257 := u2x0 (i2439 v h) x0
theorem q2440xn258 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 258 := u2x0 (i2440 v h) x0
theorem q2440x145 (v : Nat → Prop) (h : Inputs v) (x0 : v 258) : v 145 := u2x1 (i2440 v h) (neg2 x0)
theorem q2441xn144 (v : Nat → Prop) (h : Inputs v) (x0 : v 258) : ¬ v 144 := u2x1 (i2441 v h) (neg2 x0)
theorem q2442xn258 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 90) : ¬ v 258 := u2x0 (i2442 v h) x0
theorem q2442x90 (v : Nat → Prop) (h : Inputs v) (x0 : v 258) : v 90 := u2x1 (i2442 v h) (neg2 x0)
theorem q2443x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 18) (x1 : ¬ v 253) (x2 : ¬ v 254) (x3 : ¬ v 255) (x4 : ¬ v 256) (x5 : ¬ v 257) (x6 : ¬ v 258) : False := u7x7 (i2443 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2443x18 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 253) (x1 : ¬ v 254) (x2 : ¬ v 255) (x3 : ¬ v 256) (x4 : ¬ v 257) (x5 : ¬ v 258) : v 18 := u7x0 (i2443 v h) x0 x1 x2 x3 x4 x5
theorem q2443x256 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 18) (x1 : ¬ v 253) (x2 : ¬ v 254) (x3 : ¬ v 255) (x4 : ¬ v 257) (x5 : ¬ v 258) : v 256 := u7x4 (i2443 v h) x0 x1 x2 x3 x4 x5
theorem q2443x258 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 18) (x1 : ¬ v 253) (x2 : ¬ v 254) (x3 : ¬ v 255) (x4 : ¬ v 256) (x5 : ¬ v 257) : v 258 := u7x6 (i2443 v h) x0 x1 x2 x3 x4 x5
theorem q2444xn259 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 126) : ¬ v 259 := u2x0 (i2444 v h) x0
theorem q2444x126 (v : Nat → Prop) (h : Inputs v) (x0 : v 259) : v 126 := u2x1 (i2444 v h) (neg2 x0)
theorem q2445xn259 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) : ¬ v 259 := u2x0 (i2445 v h) (neg2 x0)
theorem q2445x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 259) (x1 : v 127) : False := u2x2 (i2445 v h) (neg2 x0) (neg2 x1)
theorem q2446xn259 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 52) : ¬ v 259 := u2x0 (i2446 v h) x0
theorem q2446x52 (v : Nat → Prop) (h : Inputs v) (x0 : v 259) : v 52 := u2x1 (i2446 v h) (neg2 x0)
theorem q2447xn260 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 260 := u2x0 (i2447 v h) x0
theorem q2447x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 260) (x1 : ¬ v 99) : False := u2x2 (i2447 v h) (neg2 x0) x1
theorem q2447x99 (v : Nat → Prop) (h : Inputs v) (x0 : v 260) : v 99 := u2x1 (i2447 v h) (neg2 x0)
theorem q2448xn100 (v : Nat → Prop) (h : Inputs v) (x0 : v 260) : ¬ v 100 := u2x1 (i2448 v h) (neg2 x0)
theorem q2450xn261 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 261 := u2x0 (i2450 v h) x0
theorem q2450x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 261) (x1 : ¬ v 107) : False := u2x2 (i2450 v h) (neg2 x0) x1
theorem q2453xn262 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 262 := u2x0 (i2453 v h) x0
theorem q2453x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 262) (x1 : ¬ v 115) : False := u2x2 (i2453 v h) (neg2 x0) x1
theorem q2453x115 (v : Nat → Prop) (h : Inputs v) (x0 : v 262) : v 115 := u2x1 (i2453 v h) (neg2 x0)
theorem q2456xn263 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 263 := u2x0 (i2456 v h) x0
theorem q2456x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 263) (x1 : ¬ v 137) : False := u2x2 (i2456 v h) (neg2 x0) x1
theorem q2456x137 (v : Nat → Prop) (h : Inputs v) (x0 : v 263) : v 137 := u2x1 (i2456 v h) (neg2 x0)
theorem q2457xn138 (v : Nat → Prop) (h : Inputs v) (x0 : v 263) : ¬ v 138 := u2x1 (i2457 v h) (neg2 x0)
theorem q2458xn263 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 84) : ¬ v 263 := u2x0 (i2458 v h) x0
theorem q2458x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 263) (x1 : ¬ v 84) : False := u2x2 (i2458 v h) (neg2 x0) x1
theorem q2458x84 (v : Nat → Prop) (h : Inputs v) (x0 : v 263) : v 84 := u2x1 (i2458 v h) (neg2 x0)
theorem q2459xn264 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 264 := u2x0 (i2459 v h) x0
theorem q2459x145 (v : Nat → Prop) (h : Inputs v) (x0 : v 264) : v 145 := u2x1 (i2459 v h) (neg2 x0)
theorem q2460xn264 (v : Nat → Prop) (h : Inputs v) (x0 : v 146) : ¬ v 264 := u2x0 (i2460 v h) (neg2 x0)
theorem q2460xn146 (v : Nat → Prop) (h : Inputs v) (x0 : v 264) : ¬ v 146 := u2x1 (i2460 v h) (neg2 x0)
theorem q2461xn264 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 92) : ¬ v 264 := u2x0 (i2461 v h) x0
theorem q2461x92 (v : Nat → Prop) (h : Inputs v) (x0 : v 264) : v 92 := u2x1 (i2461 v h) (neg2 x0)
theorem q2462x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 20) (x1 : ¬ v 259) (x2 : ¬ v 260) (x3 : ¬ v 261) (x4 : ¬ v 262) (x5 : ¬ v 263) (x6 : ¬ v 264) : False := u7x7 (i2462 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2462x20 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 259) (x1 : ¬ v 260) (x2 : ¬ v 261) (x3 : ¬ v 262) (x4 : ¬ v 263) (x5 : ¬ v 264) : v 20 := u7x0 (i2462 v h) x0 x1 x2 x3 x4 x5
theorem q2462x262 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 20) (x1 : ¬ v 259) (x2 : ¬ v 260) (x3 : ¬ v 261) (x4 : ¬ v 263) (x5 : ¬ v 264) : v 262 := u7x4 (i2462 v h) x0 x1 x2 x3 x4 x5
theorem q2462x263 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 20) (x1 : ¬ v 259) (x2 : ¬ v 260) (x3 : ¬ v 261) (x4 : ¬ v 262) (x5 : ¬ v 264) : v 263 := u7x5 (i2462 v h) x0 x1 x2 x3 x4 x5
theorem q2462x264 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 20) (x1 : ¬ v 259) (x2 : ¬ v 260) (x3 : ¬ v 261) (x4 : ¬ v 262) (x5 : ¬ v 263) : v 264 := u7x6 (i2462 v h) x0 x1 x2 x3 x4 x5
theorem q2464xn265 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) : ¬ v 265 := u2x0 (i2464 v h) (neg2 x0)
theorem q2464xn128 (v : Nat → Prop) (h : Inputs v) (x0 : v 265) : ¬ v 128 := u2x1 (i2464 v h) (neg2 x0)
theorem q2465xn265 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 53) : ¬ v 265 := u2x0 (i2465 v h) x0
theorem q2465x53 (v : Nat → Prop) (h : Inputs v) (x0 : v 265) : v 53 := u2x1 (i2465 v h) (neg2 x0)
theorem q2466xn266 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 266 := u2x0 (i2466 v h) x0
theorem q2466x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 266) (x1 : ¬ v 99) : False := u2x2 (i2466 v h) (neg2 x0) x1
theorem q2469xn267 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 267 := u2x0 (i2469 v h) x0
theorem q2469x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 267) (x1 : ¬ v 107) : False := u2x2 (i2469 v h) (neg2 x0) x1
theorem q2470xn267 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 267 := u2x0 (i2470 v h) (neg2 x0)
theorem q2472xn268 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 268 := u2x0 (i2472 v h) x0
theorem q2473x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 268) (x1 : v 117) : False := u2x2 (i2473 v h) (neg2 x0) (neg2 x1)
theorem q2475xn269 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 269 := u2x0 (i2475 v h) x0
theorem q2475x137 (v : Nat → Prop) (h : Inputs v) (x0 : v 269) : v 137 := u2x1 (i2475 v h) (neg2 x0)
theorem q2477xn269 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 85) : ¬ v 269 := u2x0 (i2477 v h) x0
theorem q2477x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 269) (x1 : ¬ v 85) : False := u2x2 (i2477 v h) (neg2 x0) x1
theorem q2478xn270 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 270 := u2x0 (i2478 v h) x0
theorem q2480xn270 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 93) : ¬ v 270 := u2x0 (i2480 v h) x0
theorem q2481x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 21) (x1 : ¬ v 265) (x2 : ¬ v 266) (x3 : ¬ v 267) (x4 : ¬ v 268) (x5 : ¬ v 269) (x6 : ¬ v 270) : False := u7x7 (i2481 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2481x21 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 265) (x1 : ¬ v 266) (x2 : ¬ v 267) (x3 : ¬ v 268) (x4 : ¬ v 269) (x5 : ¬ v 270) : v 21 := u7x0 (i2481 v h) x0 x1 x2 x3 x4 x5
theorem q2481x265 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 21) (x1 : ¬ v 266) (x2 : ¬ v 267) (x3 : ¬ v 268) (x4 : ¬ v 269) (x5 : ¬ v 270) : v 265 := u7x1 (i2481 v h) x0 x1 x2 x3 x4 x5
theorem q2481x269 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 21) (x1 : ¬ v 265) (x2 : ¬ v 266) (x3 : ¬ v 267) (x4 : ¬ v 268) (x5 : ¬ v 270) : v 269 := u7x5 (i2481 v h) x0 x1 x2 x3 x4 x5
theorem q2483xn271 (v : Nat → Prop) (h : Inputs v) (x0 : v 129) : ¬ v 271 := u2x0 (i2483 v h) (neg2 x0)
theorem q2485xn272 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 272 := u2x0 (i2485 v h) x0
theorem q2485x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 272) (x1 : ¬ v 99) : False := u2x2 (i2485 v h) (neg2 x0) x1
theorem q2488xn273 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 273 := u2x0 (i2488 v h) x0
theorem q2488x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 273) (x1 : ¬ v 107) : False := u2x2 (i2488 v h) (neg2 x0) x1
theorem q2491xn274 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 274 := u2x0 (i2491 v h) x0
theorem q2491x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 274) (x1 : ¬ v 115) : False := u2x2 (i2491 v h) (neg2 x0) x1
theorem q2496x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 275) (x1 : ¬ v 86) : False := u2x2 (i2496 v h) (neg2 x0) x1
theorem q2497xn276 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 276 := u2x0 (i2497 v h) x0
theorem q2499xn276 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 94) : ¬ v 276 := u2x0 (i2499 v h) x0
theorem q2500x22 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 271) (x1 : ¬ v 272) (x2 : ¬ v 273) (x3 : ¬ v 274) (x4 : ¬ v 275) (x5 : ¬ v 276) : v 22 := u7x0 (i2500 v h) x0 x1 x2 x3 x4 x5
theorem q2503xn277 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 55) : ¬ v 277 := u2x0 (i2503 v h) x0
theorem q2503x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 277) (x1 : ¬ v 55) : False := u2x2 (i2503 v h) (neg2 x0) x1
theorem q2504xn278 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 278 := u2x0 (i2504 v h) x0
theorem q2507xn279 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 279 := u2x0 (i2507 v h) x0
theorem q2510xn280 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 280 := u2x0 (i2510 v h) x0
theorem q2513xn281 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 281 := u2x0 (i2513 v h) x0
theorem q2515xn281 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 87) : ¬ v 281 := u2x0 (i2515 v h) x0
theorem q2516xn282 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 282 := u2x0 (i2516 v h) x0
theorem q2518xn282 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 95) : ¬ v 282 := u2x0 (i2518 v h) x0
theorem q2519x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 23) (x1 : ¬ v 277) (x2 : ¬ v 278) (x3 : ¬ v 279) (x4 : ¬ v 280) (x5 : ¬ v 281) (x6 : ¬ v 282) : False := u7x7 (i2519 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2519x23 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 277) (x1 : ¬ v 278) (x2 : ¬ v 279) (x3 : ¬ v 280) (x4 : ¬ v 281) (x5 : ¬ v 282) : v 23 := u7x0 (i2519 v h) x0 x1 x2 x3 x4 x5
theorem q2519x277 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 23) (x1 : ¬ v 278) (x2 : ¬ v 279) (x3 : ¬ v 280) (x4 : ¬ v 281) (x5 : ¬ v 282) : v 277 := u7x1 (i2519 v h) x0 x1 x2 x3 x4 x5
theorem q2522xn283 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 56) : ¬ v 283 := u2x0 (i2522 v h) x0
theorem q2522x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 283) (x1 : ¬ v 56) : False := u2x2 (i2522 v h) (neg2 x0) x1
theorem q2522x56 (v : Nat → Prop) (h : Inputs v) (x0 : v 283) : v 56 := u2x1 (i2522 v h) (neg2 x0)
theorem q2523xn284 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 99) : ¬ v 284 := u2x0 (i2523 v h) x0
theorem q2526xn285 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 107) : ¬ v 285 := u2x0 (i2526 v h) x0
theorem q2529xn286 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 115) : ¬ v 286 := u2x0 (i2529 v h) x0
theorem q2532xn287 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 137) : ¬ v 287 := u2x0 (i2532 v h) x0
theorem q2532x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 287) (x1 : ¬ v 137) : False := u2x2 (i2532 v h) (neg2 x0) x1
theorem q2534xn287 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 88) : ¬ v 287 := u2x0 (i2534 v h) x0
theorem q2534x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 287) (x1 : ¬ v 88) : False := u2x2 (i2534 v h) (neg2 x0) x1
theorem q2535xn288 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 145) : ¬ v 288 := u2x0 (i2535 v h) x0
theorem q2535x145 (v : Nat → Prop) (h : Inputs v) (x0 : v 288) : v 145 := u2x1 (i2535 v h) (neg2 x0)
theorem q2537xn288 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 96) : ¬ v 288 := u2x0 (i2537 v h) x0
theorem q2538x24 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 283) (x1 : ¬ v 284) (x2 : ¬ v 285) (x3 : ¬ v 286) (x4 : ¬ v 287) (x5 : ¬ v 288) : v 24 := u7x0 (i2538 v h) x0 x1 x2 x3 x4 x5
theorem q2538x283 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 24) (x1 : ¬ v 284) (x2 : ¬ v 285) (x3 : ¬ v 286) (x4 : ¬ v 287) (x5 : ¬ v 288) : v 283 := u7x1 (i2538 v h) x0 x1 x2 x3 x4 x5
theorem q2538x288 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 24) (x1 : ¬ v 283) (x2 : ¬ v 284) (x3 : ¬ v 285) (x4 : ¬ v 286) (x5 : ¬ v 287) : v 288 := u7x6 (i2538 v h) x0 x1 x2 x3 x4 x5
theorem q2548xn146 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 138) : ¬ v 146 := u3x2 (i2548 v h) (neg2 x0) (neg2 x1)
theorem q2548xn138 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 146) : ¬ v 138 := u3x1 (i2548 v h) (neg2 x0) (neg2 x1)
theorem q2548x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 138) (x2 : v 146) : False := u3x3 (i2548 v h) (neg2 x0) (neg2 x1) (neg2 x2)
theorem q2560xn289 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : ¬ v 25) : ¬ v 289 := u3x0 (i2560 v h) (neg2 x0) x1
theorem q2561xn289 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : ¬ v 26) : ¬ v 289 := u3x0 (i2561 v h) (neg2 x0) x1
theorem q2562xn289 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : ¬ v 27) : ¬ v 289 := u3x0 (i2562 v h) (neg2 x0) x1
theorem q2567xn290 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 290 := u2x0 (i2567 v h) x0
theorem q2575xn291 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 291 := u2x0 (i2575 v h) x0
theorem q2583xn292 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 292 := u2x0 (i2583 v h) x0
theorem q2591xn293 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 293 := u2x0 (i2591 v h) x0
theorem q2591x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 293) (x1 : ¬ v 138) : False := u2x2 (i2591 v h) (neg2 x0) x1
theorem q2602xn294 (v : Nat → Prop) (h : Inputs v) (x0 : v 145) (x1 : ¬ v 27) : ¬ v 294 := u3x0 (i2602 v h) (neg2 x0) x1
theorem q2603x29 (v : Nat → Prop) (h : Inputs v) (x0 : v 294) (x1 : v 147) : v 29 := u3x2 (i2603 v h) (neg2 x0) (neg2 x1)
theorem q2604xn148 (v : Nat → Prop) (h : Inputs v) (x0 : v 294) (x1 : ¬ v 30) : ¬ v 148 := u3x1 (i2604 v h) (neg2 x0) x1
theorem q2607x293 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 289) (x1 : ¬ v 290) (x2 : ¬ v 291) (x3 : ¬ v 292) (x4 : ¬ v 294) : v 293 := u6x4 (i2607 v h) x0 x1 x2 x3 x4
theorem q2607x294 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 289) (x1 : ¬ v 290) (x2 : ¬ v 291) (x3 : ¬ v 292) (x4 : ¬ v 293) : v 294 := u6x5 (i2607 v h) x0 x1 x2 x3 x4
theorem q2608xn295 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 295 := u2x0 (i2608 v h) x0
theorem q2609xn295 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) : ¬ v 295 := u2x0 (i2609 v h) (neg2 x0)
theorem q2609x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 295) (x1 : v 121) : False := u2x2 (i2609 v h) (neg2 x0) (neg2 x1)
theorem q2611xn296 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 296 := u2x0 (i2611 v h) x0
theorem q2611x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 296) (x1 : ¬ v 100) : False := u2x2 (i2611 v h) (neg2 x0) x1
theorem q2612xn296 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) : ¬ v 296 := u2x0 (i2612 v h) (neg2 x0)
theorem q2613xn296 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 57) : ¬ v 296 := u2x0 (i2613 v h) x0
theorem q2613x57 (v : Nat → Prop) (h : Inputs v) (x0 : v 296) : v 57 := u2x1 (i2613 v h) (neg2 x0)
theorem q2614xn297 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 297 := u2x0 (i2614 v h) x0
theorem q2614x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 297) (x1 : ¬ v 108) : False := u2x2 (i2614 v h) (neg2 x0) x1
theorem q2617xn298 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 298 := u2x0 (i2617 v h) x0
theorem q2617x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 298) (x1 : ¬ v 116) : False := u2x2 (i2617 v h) (neg2 x0) x1
theorem q2620xn299 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 299 := u2x0 (i2620 v h) x0
theorem q2620x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 299) (x1 : ¬ v 138) : False := u2x2 (i2620 v h) (neg2 x0) x1
theorem q2620x138 (v : Nat → Prop) (h : Inputs v) (x0 : v 299) : v 138 := u2x1 (i2620 v h) (neg2 x0)
theorem q2622xn299 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 81) : ¬ v 299 := u2x0 (i2622 v h) x0
theorem q2622x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 299) (x1 : ¬ v 81) : False := u2x2 (i2622 v h) (neg2 x0) x1
theorem q2623xn300 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 146) : ¬ v 300 := u2x0 (i2623 v h) x0
theorem q2623x146 (v : Nat → Prop) (h : Inputs v) (x0 : v 300) : v 146 := u2x1 (i2623 v h) (neg2 x0)
theorem q2625xn300 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 89) : ¬ v 300 := u2x0 (i2625 v h) x0
theorem q2625x89 (v : Nat → Prop) (h : Inputs v) (x0 : v 300) : v 89 := u2x1 (i2625 v h) (neg2 x0)
theorem q2626x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 25) (x1 : ¬ v 295) (x2 : ¬ v 296) (x3 : ¬ v 297) (x4 : ¬ v 298) (x5 : ¬ v 299) (x6 : ¬ v 300) : False := u7x7 (i2626 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2626x25 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 295) (x1 : ¬ v 296) (x2 : ¬ v 297) (x3 : ¬ v 298) (x4 : ¬ v 299) (x5 : ¬ v 300) : v 25 := u7x0 (i2626 v h) x0 x1 x2 x3 x4 x5
theorem q2626x296 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 25) (x1 : ¬ v 295) (x2 : ¬ v 297) (x3 : ¬ v 298) (x4 : ¬ v 299) (x5 : ¬ v 300) : v 296 := u7x2 (i2626 v h) x0 x1 x2 x3 x4 x5
theorem q2626x299 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 25) (x1 : ¬ v 295) (x2 : ¬ v 296) (x3 : ¬ v 297) (x4 : ¬ v 298) (x5 : ¬ v 300) : v 299 := u7x5 (i2626 v h) x0 x1 x2 x3 x4 x5
theorem q2626x300 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 25) (x1 : ¬ v 295) (x2 : ¬ v 296) (x3 : ¬ v 297) (x4 : ¬ v 298) (x5 : ¬ v 299) : v 300 := u7x6 (i2626 v h) x0 x1 x2 x3 x4 x5
theorem q2627x127 (v : Nat → Prop) (h : Inputs v) (x0 : v 301) : v 127 := u2x1 (i2627 v h) (neg2 x0)
theorem q2628xn125 (v : Nat → Prop) (h : Inputs v) (x0 : v 301) : ¬ v 125 := u2x1 (i2628 v h) (neg2 x0)
theorem q2630xn302 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 302 := u2x0 (i2630 v h) x0
theorem q2633xn303 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 303 := u2x0 (i2633 v h) x0
theorem q2634xn303 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) : ¬ v 303 := u2x0 (i2634 v h) (neg2 x0)
theorem q2636xn304 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 304 := u2x0 (i2636 v h) x0
theorem q2639xn305 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 305 := u2x0 (i2639 v h) x0
theorem q2639x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 305) (x1 : ¬ v 138) : False := u2x2 (i2639 v h) (neg2 x0) x1
theorem q2639x138 (v : Nat → Prop) (h : Inputs v) (x0 : v 305) : v 138 := u2x1 (i2639 v h) (neg2 x0)
theorem q2640xn136 (v : Nat → Prop) (h : Inputs v) (x0 : v 305) : ¬ v 136 := u2x1 (i2640 v h) (neg2 x0)
theorem q2641xn305 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 82) : ¬ v 305 := u2x0 (i2641 v h) x0
theorem q2642x146 (v : Nat → Prop) (h : Inputs v) (x0 : v 306) : v 146 := u2x1 (i2642 v h) (neg2 x0)
theorem q2644xn306 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 90) : ¬ v 306 := u2x0 (i2644 v h) x0
theorem q2644x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 306) (x1 : ¬ v 90) : False := u2x2 (i2644 v h) (neg2 x0) x1
theorem q2645x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 26) (x1 : ¬ v 301) (x2 : ¬ v 302) (x3 : ¬ v 303) (x4 : ¬ v 304) (x5 : ¬ v 305) (x6 : ¬ v 306) : False := u7x7 (i2645 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2645x26 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 301) (x1 : ¬ v 302) (x2 : ¬ v 303) (x3 : ¬ v 304) (x4 : ¬ v 305) (x5 : ¬ v 306) : v 26 := u7x0 (i2645 v h) x0 x1 x2 x3 x4 x5
theorem q2645x306 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 26) (x1 : ¬ v 301) (x2 : ¬ v 302) (x3 : ¬ v 303) (x4 : ¬ v 304) (x5 : ¬ v 305) : v 306 := u7x6 (i2645 v h) x0 x1 x2 x3 x4 x5
theorem q2646xn307 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 307 := u2x0 (i2646 v h) x0
theorem q2647xn307 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) : ¬ v 307 := u2x0 (i2647 v h) (neg2 x0)
theorem q2647x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 307) (x1 : v 126) : False := u2x2 (i2647 v h) (neg2 x0) (neg2 x1)
theorem q2649xn308 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 308 := u2x0 (i2649 v h) x0
theorem q2649x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 308) (x1 : ¬ v 100) : False := u2x2 (i2649 v h) (neg2 x0) x1
theorem q2651xn308 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 59) : ¬ v 308 := u2x0 (i2651 v h) x0
theorem q2652xn309 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 309 := u2x0 (i2652 v h) x0
theorem q2652x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 309) (x1 : ¬ v 108) : False := u2x2 (i2652 v h) (neg2 x0) x1
theorem q2655xn310 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 310 := u2x0 (i2655 v h) x0
theorem q2655x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 310) (x1 : ¬ v 116) : False := u2x2 (i2655 v h) (neg2 x0) x1
theorem q2658xn311 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 311 := u2x0 (i2658 v h) x0
theorem q2658x138 (v : Nat → Prop) (h : Inputs v) (x0 : v 311) : v 138 := u2x1 (i2658 v h) (neg2 x0)
theorem q2659xn137 (v : Nat → Prop) (h : Inputs v) (x0 : v 311) : ¬ v 137 := u2x1 (i2659 v h) (neg2 x0)
theorem q2660xn311 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 83) : ¬ v 311 := u2x0 (i2660 v h) x0
theorem q2660x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 311) (x1 : ¬ v 83) : False := u2x2 (i2660 v h) (neg2 x0) x1
theorem q2661xn312 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 146) : ¬ v 312 := u2x0 (i2661 v h) x0
theorem q2661x146 (v : Nat → Prop) (h : Inputs v) (x0 : v 312) : v 146 := u2x1 (i2661 v h) (neg2 x0)
theorem q2662xn312 (v : Nat → Prop) (h : Inputs v) (x0 : v 145) : ¬ v 312 := u2x0 (i2662 v h) (neg2 x0)
theorem q2662xn145 (v : Nat → Prop) (h : Inputs v) (x0 : v 312) : ¬ v 145 := u2x1 (i2662 v h) (neg2 x0)
theorem q2663xn312 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 91) : ¬ v 312 := u2x0 (i2663 v h) x0
theorem q2663x91 (v : Nat → Prop) (h : Inputs v) (x0 : v 312) : v 91 := u2x1 (i2663 v h) (neg2 x0)
theorem q2664x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 27) (x1 : ¬ v 307) (x2 : ¬ v 308) (x3 : ¬ v 309) (x4 : ¬ v 310) (x5 : ¬ v 311) (x6 : ¬ v 312) : False := u7x7 (i2664 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2664x27 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 307) (x1 : ¬ v 308) (x2 : ¬ v 309) (x3 : ¬ v 310) (x4 : ¬ v 311) (x5 : ¬ v 312) : v 27 := u7x0 (i2664 v h) x0 x1 x2 x3 x4 x5
theorem q2664x311 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 27) (x1 : ¬ v 307) (x2 : ¬ v 308) (x3 : ¬ v 309) (x4 : ¬ v 310) (x5 : ¬ v 312) : v 311 := u7x5 (i2664 v h) x0 x1 x2 x3 x4 x5
theorem q2664x312 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 27) (x1 : ¬ v 307) (x2 : ¬ v 308) (x3 : ¬ v 309) (x4 : ¬ v 310) (x5 : ¬ v 311) : v 312 := u7x6 (i2664 v h) x0 x1 x2 x3 x4 x5
theorem q2665xn313 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 313 := u2x0 (i2665 v h) x0
theorem q2666xn313 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) : ¬ v 313 := u2x0 (i2666 v h) (neg2 x0)
theorem q2667xn313 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 53) : ¬ v 313 := u2x0 (i2667 v h) x0
theorem q2668xn314 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 314 := u2x0 (i2668 v h) x0
theorem q2670xn314 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 61) : ¬ v 314 := u2x0 (i2670 v h) x0
theorem q2670x61 (v : Nat → Prop) (h : Inputs v) (x0 : v 314) : v 61 := u2x1 (i2670 v h) (neg2 x0)
theorem q2671xn315 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 315 := u2x0 (i2671 v h) x0
theorem q2672xn315 (v : Nat → Prop) (h : Inputs v) (x0 : v 109) : ¬ v 315 := u2x0 (i2672 v h) (neg2 x0)
theorem q2674xn316 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 316 := u2x0 (i2674 v h) x0
theorem q2677xn317 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 317 := u2x0 (i2677 v h) x0
theorem q2679xn317 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 85) : ¬ v 317 := u2x0 (i2679 v h) x0
theorem q2679x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 317) (x1 : ¬ v 85) : False := u2x2 (i2679 v h) (neg2 x0) x1
theorem q2682xn318 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 93) : ¬ v 318 := u2x0 (i2682 v h) x0
theorem q2683x29 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 313) (x1 : ¬ v 314) (x2 : ¬ v 315) (x3 : ¬ v 316) (x4 : ¬ v 317) (x5 : ¬ v 318) : v 29 := u7x0 (i2683 v h) x0 x1 x2 x3 x4 x5
theorem q2683x314 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 29) (x1 : ¬ v 313) (x2 : ¬ v 315) (x3 : ¬ v 316) (x4 : ¬ v 317) (x5 : ¬ v 318) : v 314 := u7x2 (i2683 v h) x0 x1 x2 x3 x4 x5
theorem q2684xn319 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 319 := u2x0 (i2684 v h) x0
theorem q2685xn129 (v : Nat → Prop) (h : Inputs v) (x0 : v 319) : ¬ v 129 := u2x1 (i2685 v h) (neg2 x0)
theorem q2687xn320 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 320 := u2x0 (i2687 v h) x0
theorem q2689x62 (v : Nat → Prop) (h : Inputs v) (x0 : v 320) : v 62 := u2x1 (i2689 v h) (neg2 x0)
theorem q2690xn321 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 321 := u2x0 (i2690 v h) x0
theorem q2693xn322 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 322 := u2x0 (i2693 v h) x0
theorem q2694xn322 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) : ¬ v 322 := u2x0 (i2694 v h) (neg2 x0)
theorem q2698xn323 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 86) : ¬ v 323 := u2x0 (i2698 v h) x0
theorem q2698x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 323) (x1 : ¬ v 86) : False := u2x2 (i2698 v h) (neg2 x0) x1
theorem q2701xn324 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 94) : ¬ v 324 := u2x0 (i2701 v h) x0
theorem q2702x319 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 30) (x1 : ¬ v 320) (x2 : ¬ v 321) (x3 : ¬ v 322) (x4 : ¬ v 323) (x5 : ¬ v 324) : v 319 := u7x1 (i2702 v h) x0 x1 x2 x3 x4 x5
theorem q2702x320 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 30) (x1 : ¬ v 319) (x2 : ¬ v 321) (x3 : ¬ v 322) (x4 : ¬ v 323) (x5 : ¬ v 324) : v 320 := u7x2 (i2702 v h) x0 x1 x2 x3 x4 x5
theorem q2703xn325 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 325 := u2x0 (i2703 v h) x0
theorem q2705xn325 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 55) : ¬ v 325 := u2x0 (i2705 v h) x0
theorem q2705x55 (v : Nat → Prop) (h : Inputs v) (x0 : v 325) : v 55 := u2x1 (i2705 v h) (neg2 x0)
theorem q2706xn326 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 326 := u2x0 (i2706 v h) x0
theorem q2708xn326 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 63) : ¬ v 326 := u2x0 (i2708 v h) x0
theorem q2708x63 (v : Nat → Prop) (h : Inputs v) (x0 : v 326) : v 63 := u2x1 (i2708 v h) (neg2 x0)
theorem q2709xn327 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 327 := u2x0 (i2709 v h) x0
theorem q2712xn328 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 328 := u2x0 (i2712 v h) x0
theorem q2715xn329 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 329 := u2x0 (i2715 v h) x0
theorem q2717xn329 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 87) : ¬ v 329 := u2x0 (i2717 v h) x0
theorem q2717x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 329) (x1 : ¬ v 87) : False := u2x2 (i2717 v h) (neg2 x0) x1
theorem q2718xn330 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 146) : ¬ v 330 := u2x0 (i2718 v h) x0
theorem q2720xn330 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 95) : ¬ v 330 := u2x0 (i2720 v h) x0
theorem q2721x31 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 325) (x1 : ¬ v 326) (x2 : ¬ v 327) (x3 : ¬ v 328) (x4 : ¬ v 329) (x5 : ¬ v 330) : v 31 := u7x0 (i2721 v h) x0 x1 x2 x3 x4 x5
theorem q2721x325 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 31) (x1 : ¬ v 326) (x2 : ¬ v 327) (x3 : ¬ v 328) (x4 : ¬ v 329) (x5 : ¬ v 330) : v 325 := u7x1 (i2721 v h) x0 x1 x2 x3 x4 x5
theorem q2721x326 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 31) (x1 : ¬ v 325) (x2 : ¬ v 327) (x3 : ¬ v 328) (x4 : ¬ v 329) (x5 : ¬ v 330) : v 326 := u7x2 (i2721 v h) x0 x1 x2 x3 x4 x5
theorem q2722xn331 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 331 := u2x0 (i2722 v h) x0
theorem q2724xn331 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 56) : ¬ v 331 := u2x0 (i2724 v h) x0
theorem q2725xn332 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 100) : ¬ v 332 := u2x0 (i2725 v h) x0
theorem q2727xn332 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 64) : ¬ v 332 := u2x0 (i2727 v h) x0
theorem q2727x64 (v : Nat → Prop) (h : Inputs v) (x0 : v 332) : v 64 := u2x1 (i2727 v h) (neg2 x0)
theorem q2728xn333 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 108) : ¬ v 333 := u2x0 (i2728 v h) x0
theorem q2731xn334 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 116) : ¬ v 334 := u2x0 (i2731 v h) x0
theorem q2734xn335 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 138) : ¬ v 335 := u2x0 (i2734 v h) x0
theorem q2736xn335 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 88) : ¬ v 335 := u2x0 (i2736 v h) x0
theorem q2736x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 335) (x1 : ¬ v 88) : False := u2x2 (i2736 v h) (neg2 x0) x1
theorem q2739xn336 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 96) : ¬ v 336 := u2x0 (i2739 v h) x0
theorem q2740x32 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 331) (x1 : ¬ v 332) (x2 : ¬ v 333) (x3 : ¬ v 334) (x4 : ¬ v 335) (x5 : ¬ v 336) : v 32 := u7x0 (i2740 v h) x0 x1 x2 x3 x4 x5
theorem q2740x332 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 32) (x1 : ¬ v 331) (x2 : ¬ v 333) (x3 : ¬ v 334) (x4 : ¬ v 335) (x5 : ¬ v 336) : v 332 := u7x2 (i2740 v h) x0 x1 x2 x3 x4 x5
theorem q2750xn147 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) (x1 : v 139) : ¬ v 147 := u3x2 (i2750 v h) (neg2 x0) (neg2 x1)
theorem q2750xn139 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) (x1 : v 147) : ¬ v 139 := u3x1 (i2750 v h) (neg2 x0) (neg2 x1)
theorem q2750xn128 (v : Nat → Prop) (h : Inputs v) (x0 : v 139) (x1 : v 147) : ¬ v 128 := u3x0 (i2750 v h) (neg2 x0) (neg2 x1)
theorem q2756xn147 (v : Nat → Prop) (h : Inputs v) (x0 : v 101) (x1 : v 139) : ¬ v 147 := u3x2 (i2756 v h) (neg2 x0) (neg2 x1)
theorem q2810xn343 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 343 := u2x0 (i2810 v h) x0
theorem q2811xn343 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) : ¬ v 343 := u2x0 (i2811 v h) (neg2 x0)
theorem q2813xn344 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 344 := u2x0 (i2813 v h) x0
theorem q2814xn344 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) : ¬ v 344 := u2x0 (i2814 v h) (neg2 x0)
theorem q2814xn97 (v : Nat → Prop) (h : Inputs v) (x0 : v 344) : ¬ v 97 := u2x1 (i2814 v h) (neg2 x0)
theorem q2815xn344 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 57) : ¬ v 344 := u2x0 (i2815 v h) x0
theorem q2815x57 (v : Nat → Prop) (h : Inputs v) (x0 : v 344) : v 57 := u2x1 (i2815 v h) (neg2 x0)
theorem q2816xn345 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 345 := u2x0 (i2816 v h) x0
theorem q2818xn345 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 65) : ¬ v 345 := u2x0 (i2818 v h) x0
theorem q2818x65 (v : Nat → Prop) (h : Inputs v) (x0 : v 345) : v 65 := u2x1 (i2818 v h) (neg2 x0)
theorem q2819xn346 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 346 := u2x0 (i2819 v h) x0
theorem q2820xn346 (v : Nat → Prop) (h : Inputs v) (x0 : v 113) : ¬ v 346 := u2x0 (i2820 v h) (neg2 x0)
theorem q2822xn347 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 139) : ¬ v 347 := u2x0 (i2822 v h) x0
theorem q2822x139 (v : Nat → Prop) (h : Inputs v) (x0 : v 347) : v 139 := u2x1 (i2822 v h) (neg2 x0)
theorem q2824xn347 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 81) : ¬ v 347 := u2x0 (i2824 v h) x0
theorem q2824x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 347) (x1 : ¬ v 81) : False := u2x2 (i2824 v h) (neg2 x0) x1
theorem q2825x147 (v : Nat → Prop) (h : Inputs v) (x0 : v 348) : v 147 := u2x1 (i2825 v h) (neg2 x0)
theorem q2827xn348 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 89) : ¬ v 348 := u2x0 (i2827 v h) x0
theorem q2828x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 33) (x1 : ¬ v 343) (x2 : ¬ v 344) (x3 : ¬ v 345) (x4 : ¬ v 346) (x5 : ¬ v 347) (x6 : ¬ v 348) : False := u7x7 (i2828 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2828x33 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 343) (x1 : ¬ v 344) (x2 : ¬ v 345) (x3 : ¬ v 346) (x4 : ¬ v 347) (x5 : ¬ v 348) : v 33 := u7x0 (i2828 v h) x0 x1 x2 x3 x4 x5
theorem q2828x345 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 33) (x1 : ¬ v 343) (x2 : ¬ v 344) (x3 : ¬ v 346) (x4 : ¬ v 347) (x5 : ¬ v 348) : v 345 := u7x3 (i2828 v h) x0 x1 x2 x3 x4 x5
theorem q2828x347 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 33) (x1 : ¬ v 343) (x2 : ¬ v 344) (x3 : ¬ v 345) (x4 : ¬ v 346) (x5 : ¬ v 348) : v 347 := u7x5 (i2828 v h) x0 x1 x2 x3 x4 x5
theorem q2828x348 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 33) (x1 : ¬ v 343) (x2 : ¬ v 344) (x3 : ¬ v 345) (x4 : ¬ v 346) (x5 : ¬ v 347) : v 348 := u7x6 (i2828 v h) x0 x1 x2 x3 x4 x5
theorem q2829xn349 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 349 := u2x0 (i2829 v h) x0
theorem q2830xn349 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) : ¬ v 349 := u2x0 (i2830 v h) (neg2 x0)
theorem q2832xn350 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 350 := u2x0 (i2832 v h) x0
theorem q2832x101 (v : Nat → Prop) (h : Inputs v) (x0 : v 350) : v 101 := u2x1 (i2832 v h) (neg2 x0)
theorem q2834xn350 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 58) : ¬ v 350 := u2x0 (i2834 v h) x0
theorem q2834x58 (v : Nat → Prop) (h : Inputs v) (x0 : v 350) : v 58 := u2x1 (i2834 v h) (neg2 x0)
theorem q2835xn351 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 351 := u2x0 (i2835 v h) x0
theorem q2836xn351 (v : Nat → Prop) (h : Inputs v) (x0 : v 106) : ¬ v 351 := u2x0 (i2836 v h) (neg2 x0)
theorem q2838xn352 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 352 := u2x0 (i2838 v h) x0
theorem q2841xn353 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 139) : ¬ v 353 := u2x0 (i2841 v h) x0
theorem q2841x139 (v : Nat → Prop) (h : Inputs v) (x0 : v 353) : v 139 := u2x1 (i2841 v h) (neg2 x0)
theorem q2843xn353 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 82) : ¬ v 353 := u2x0 (i2843 v h) x0
theorem q2843x82 (v : Nat → Prop) (h : Inputs v) (x0 : v 353) : v 82 := u2x1 (i2843 v h) (neg2 x0)
theorem q2844x147 (v : Nat → Prop) (h : Inputs v) (x0 : v 354) : v 147 := u2x1 (i2844 v h) (neg2 x0)
theorem q2846xn354 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 90) : ¬ v 354 := u2x0 (i2846 v h) x0
theorem q2846x90 (v : Nat → Prop) (h : Inputs v) (x0 : v 354) : v 90 := u2x1 (i2846 v h) (neg2 x0)
theorem q2847x34 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 349) (x1 : ¬ v 350) (x2 : ¬ v 351) (x3 : ¬ v 352) (x4 : ¬ v 353) (x5 : ¬ v 354) : v 34 := u7x0 (i2847 v h) x0 x1 x2 x3 x4 x5
theorem q2847x350 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 34) (x1 : ¬ v 349) (x2 : ¬ v 351) (x3 : ¬ v 352) (x4 : ¬ v 353) (x5 : ¬ v 354) : v 350 := u7x2 (i2847 v h) x0 x1 x2 x3 x4 x5
theorem q2847x353 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 34) (x1 : ¬ v 349) (x2 : ¬ v 350) (x3 : ¬ v 351) (x4 : ¬ v 352) (x5 : ¬ v 354) : v 353 := u7x5 (i2847 v h) x0 x1 x2 x3 x4 x5
theorem q2847x354 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 34) (x1 : ¬ v 349) (x2 : ¬ v 350) (x3 : ¬ v 351) (x4 : ¬ v 352) (x5 : ¬ v 353) : v 354 := u7x6 (i2847 v h) x0 x1 x2 x3 x4 x5
theorem q2848xn355 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 355 := u2x0 (i2848 v h) x0
theorem q2849xn355 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) : ¬ v 355 := u2x0 (i2849 v h) (neg2 x0)
theorem q2851xn356 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 356 := u2x0 (i2851 v h) x0
theorem q2851x101 (v : Nat → Prop) (h : Inputs v) (x0 : v 356) : v 101 := u2x1 (i2851 v h) (neg2 x0)
theorem q2853xn356 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 59) : ¬ v 356 := u2x0 (i2853 v h) x0
theorem q2853x59 (v : Nat → Prop) (h : Inputs v) (x0 : v 356) : v 59 := u2x1 (i2853 v h) (neg2 x0)
theorem q2854xn357 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 357 := u2x0 (i2854 v h) x0
theorem q2855xn357 (v : Nat → Prop) (h : Inputs v) (x0 : v 107) : ¬ v 357 := u2x0 (i2855 v h) (neg2 x0)
theorem q2856x67 (v : Nat → Prop) (h : Inputs v) (x0 : v 357) : v 67 := u2x1 (i2856 v h) (neg2 x0)
theorem q2857xn358 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 358 := u2x0 (i2857 v h) x0
theorem q2858xn358 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 358 := u2x0 (i2858 v h) (neg2 x0)
theorem q2860xn359 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 139) : ¬ v 359 := u2x0 (i2860 v h) x0
theorem q2860x139 (v : Nat → Prop) (h : Inputs v) (x0 : v 359) : v 139 := u2x1 (i2860 v h) (neg2 x0)
theorem q2861xn359 (v : Nat → Prop) (h : Inputs v) (x0 : v 137) : ¬ v 359 := u2x0 (i2861 v h) (neg2 x0)
theorem q2861xn137 (v : Nat → Prop) (h : Inputs v) (x0 : v 359) : ¬ v 137 := u2x1 (i2861 v h) (neg2 x0)
theorem q2862xn359 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 83) : ¬ v 359 := u2x0 (i2862 v h) x0
theorem q2862x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 359) (x1 : ¬ v 83) : False := u2x2 (i2862 v h) (neg2 x0) x1
theorem q2862x83 (v : Nat → Prop) (h : Inputs v) (x0 : v 359) : v 83 := u2x1 (i2862 v h) (neg2 x0)
theorem q2863xn360 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 147) : ¬ v 360 := u2x0 (i2863 v h) x0
theorem q2863x147 (v : Nat → Prop) (h : Inputs v) (x0 : v 360) : v 147 := u2x1 (i2863 v h) (neg2 x0)
theorem q2864xn360 (v : Nat → Prop) (h : Inputs v) (x0 : v 145) : ¬ v 360 := u2x0 (i2864 v h) (neg2 x0)
theorem q2864xn145 (v : Nat → Prop) (h : Inputs v) (x0 : v 360) : ¬ v 145 := u2x1 (i2864 v h) (neg2 x0)
theorem q2865xn360 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 91) : ¬ v 360 := u2x0 (i2865 v h) x0
theorem q2865x91 (v : Nat → Prop) (h : Inputs v) (x0 : v 360) : v 91 := u2x1 (i2865 v h) (neg2 x0)
theorem q2866x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 35) (x1 : ¬ v 355) (x2 : ¬ v 356) (x3 : ¬ v 357) (x4 : ¬ v 358) (x5 : ¬ v 359) (x6 : ¬ v 360) : False := u7x7 (i2866 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2866x35 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 355) (x1 : ¬ v 356) (x2 : ¬ v 357) (x3 : ¬ v 358) (x4 : ¬ v 359) (x5 : ¬ v 360) : v 35 := u7x0 (i2866 v h) x0 x1 x2 x3 x4 x5
theorem q2866x356 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 35) (x1 : ¬ v 355) (x2 : ¬ v 357) (x3 : ¬ v 358) (x4 : ¬ v 359) (x5 : ¬ v 360) : v 356 := u7x2 (i2866 v h) x0 x1 x2 x3 x4 x5
theorem q2866x357 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 35) (x1 : ¬ v 355) (x2 : ¬ v 356) (x3 : ¬ v 358) (x4 : ¬ v 359) (x5 : ¬ v 360) : v 357 := u7x3 (i2866 v h) x0 x1 x2 x3 x4 x5
theorem q2866x359 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 35) (x1 : ¬ v 355) (x2 : ¬ v 356) (x3 : ¬ v 357) (x4 : ¬ v 358) (x5 : ¬ v 360) : v 359 := u7x5 (i2866 v h) x0 x1 x2 x3 x4 x5
theorem q2866x360 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 35) (x1 : ¬ v 355) (x2 : ¬ v 356) (x3 : ¬ v 357) (x4 : ¬ v 358) (x5 : ¬ v 359) : v 360 := u7x6 (i2866 v h) x0 x1 x2 x3 x4 x5
theorem q2867xn361 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 361 := u2x0 (i2867 v h) x0
theorem q2868xn361 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) : ¬ v 361 := u2x0 (i2868 v h) (neg2 x0)
theorem q2870xn362 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 362 := u2x0 (i2870 v h) x0
theorem q2872xn362 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 60) : ¬ v 362 := u2x0 (i2872 v h) x0
theorem q2872x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 362) (x1 : ¬ v 60) : False := u2x2 (i2872 v h) (neg2 x0) x1
theorem q2872x60 (v : Nat → Prop) (h : Inputs v) (x0 : v 362) : v 60 := u2x1 (i2872 v h) (neg2 x0)
theorem q2873xn363 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 363 := u2x0 (i2873 v h) x0
theorem q2875x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 363) (x1 : ¬ v 68) : False := u2x2 (i2875 v h) (neg2 x0) x1
theorem q2876xn364 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 364 := u2x0 (i2876 v h) x0
theorem q2879xn365 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 139) : ¬ v 365 := u2x0 (i2879 v h) x0
theorem q2879x139 (v : Nat → Prop) (h : Inputs v) (x0 : v 365) : v 139 := u2x1 (i2879 v h) (neg2 x0)
theorem q2880xn365 (v : Nat → Prop) (h : Inputs v) (x0 : v 138) : ¬ v 365 := u2x0 (i2880 v h) (neg2 x0)
theorem q2880xn138 (v : Nat → Prop) (h : Inputs v) (x0 : v 365) : ¬ v 138 := u2x1 (i2880 v h) (neg2 x0)
theorem q2881xn365 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 84) : ¬ v 365 := u2x0 (i2881 v h) x0
theorem q2881x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 365) (x1 : ¬ v 84) : False := u2x2 (i2881 v h) (neg2 x0) x1
theorem q2881x84 (v : Nat → Prop) (h : Inputs v) (x0 : v 365) : v 84 := u2x1 (i2881 v h) (neg2 x0)
theorem q2882xn366 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 147) : ¬ v 366 := u2x0 (i2882 v h) x0
theorem q2882x147 (v : Nat → Prop) (h : Inputs v) (x0 : v 366) : v 147 := u2x1 (i2882 v h) (neg2 x0)
theorem q2883xn366 (v : Nat → Prop) (h : Inputs v) (x0 : v 146) : ¬ v 366 := u2x0 (i2883 v h) (neg2 x0)
theorem q2884xn366 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 92) : ¬ v 366 := u2x0 (i2884 v h) x0
theorem q2884x92 (v : Nat → Prop) (h : Inputs v) (x0 : v 366) : v 92 := u2x1 (i2884 v h) (neg2 x0)
theorem q2885x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 36) (x1 : ¬ v 361) (x2 : ¬ v 362) (x3 : ¬ v 363) (x4 : ¬ v 364) (x5 : ¬ v 365) (x6 : ¬ v 366) : False := u7x7 (i2885 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2885x36 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 361) (x1 : ¬ v 362) (x2 : ¬ v 363) (x3 : ¬ v 364) (x4 : ¬ v 365) (x5 : ¬ v 366) : v 36 := u7x0 (i2885 v h) x0 x1 x2 x3 x4 x5
theorem q2885x362 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 36) (x1 : ¬ v 361) (x2 : ¬ v 363) (x3 : ¬ v 364) (x4 : ¬ v 365) (x5 : ¬ v 366) : v 362 := u7x2 (i2885 v h) x0 x1 x2 x3 x4 x5
theorem q2885x363 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 36) (x1 : ¬ v 361) (x2 : ¬ v 362) (x3 : ¬ v 364) (x4 : ¬ v 365) (x5 : ¬ v 366) : v 363 := u7x3 (i2885 v h) x0 x1 x2 x3 x4 x5
theorem q2885x365 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 36) (x1 : ¬ v 361) (x2 : ¬ v 362) (x3 : ¬ v 363) (x4 : ¬ v 364) (x5 : ¬ v 366) : v 365 := u7x5 (i2885 v h) x0 x1 x2 x3 x4 x5
theorem q2885x366 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 36) (x1 : ¬ v 361) (x2 : ¬ v 362) (x3 : ¬ v 363) (x4 : ¬ v 364) (x5 : ¬ v 365) : v 366 := u7x6 (i2885 v h) x0 x1 x2 x3 x4 x5
theorem q2886xn367 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 367 := u2x0 (i2886 v h) x0
theorem q2889xn368 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 368 := u2x0 (i2889 v h) x0
theorem q2892xn369 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 369 := u2x0 (i2892 v h) x0
theorem q2895xn370 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 370 := u2x0 (i2895 v h) x0
theorem q2899xn371 (v : Nat → Prop) (h : Inputs v) (x0 : v 140) : ¬ v 371 := u2x0 (i2899 v h) (neg2 x0)
theorem q2900x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 371) (x1 : ¬ v 86) : False := u2x2 (i2900 v h) (neg2 x0) x1
theorem q2902xn372 (v : Nat → Prop) (h : Inputs v) (x0 : v 148) : ¬ v 372 := u2x0 (i2902 v h) (neg2 x0)
theorem q2903xn372 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 94) : ¬ v 372 := u2x0 (i2903 v h) x0
theorem q2904x38 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 367) (x1 : ¬ v 368) (x2 : ¬ v 369) (x3 : ¬ v 370) (x4 : ¬ v 371) (x5 : ¬ v 372) : v 38 := u7x0 (i2904 v h) x0 x1 x2 x3 x4 x5
theorem q2905xn373 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 373 := u2x0 (i2905 v h) x0
theorem q2908xn374 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 374 := u2x0 (i2908 v h) x0
theorem q2911xn375 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 375 := u2x0 (i2911 v h) x0
theorem q2914xn376 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 376 := u2x0 (i2914 v h) x0
theorem q2919xn377 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 87) : ¬ v 377 := u2x0 (i2919 v h) x0
theorem q2919x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 377) (x1 : ¬ v 87) : False := u2x2 (i2919 v h) (neg2 x0) x1
theorem q2922xn378 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 95) : ¬ v 378 := u2x0 (i2922 v h) x0
theorem q2923x39 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 373) (x1 : ¬ v 374) (x2 : ¬ v 375) (x3 : ¬ v 376) (x4 : ¬ v 377) (x5 : ¬ v 378) : v 39 := u7x0 (i2923 v h) x0 x1 x2 x3 x4 x5
theorem q2924xn379 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 379 := u2x0 (i2924 v h) x0
theorem q2927xn380 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 101) : ¬ v 380 := u2x0 (i2927 v h) x0
theorem q2930xn381 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 109) : ¬ v 381 := u2x0 (i2930 v h) x0
theorem q2932xn381 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 72) : ¬ v 381 := u2x0 (i2932 v h) x0
theorem q2932x72 (v : Nat → Prop) (h : Inputs v) (x0 : v 381) : v 72 := u2x1 (i2932 v h) (neg2 x0)
theorem q2933xn382 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 117) : ¬ v 382 := u2x0 (i2933 v h) x0
theorem q2938xn383 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 88) : ¬ v 383 := u2x0 (i2938 v h) x0
theorem q2938x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 383) (x1 : ¬ v 88) : False := u2x2 (i2938 v h) (neg2 x0) x1
theorem q2941xn384 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 96) : ¬ v 384 := u2x0 (i2941 v h) x0
theorem q2942x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 40) (x1 : ¬ v 379) (x2 : ¬ v 380) (x3 : ¬ v 381) (x4 : ¬ v 382) (x5 : ¬ v 383) (x6 : ¬ v 384) : False := u7x7 (i2942 v h) x0 x1 x2 x3 x4 x5 x6
theorem q2942x40 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 379) (x1 : ¬ v 380) (x2 : ¬ v 381) (x3 : ¬ v 382) (x4 : ¬ v 383) (x5 : ¬ v 384) : v 40 := u7x0 (i2942 v h) x0 x1 x2 x3 x4 x5
theorem q2942x381 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 40) (x1 : ¬ v 379) (x2 : ¬ v 380) (x3 : ¬ v 382) (x4 : ¬ v 383) (x5 : ¬ v 384) : v 381 := u7x3 (i2942 v h) x0 x1 x2 x3 x4 x5
theorem q2944xn129 (v : Nat → Prop) (h : Inputs v) (x0 : v 102) (x1 : v 118) : ¬ v 129 := u3x0 (i2944 v h) (neg2 x0) (neg2 x1)
theorem q2951xn129 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) (x1 : v 148) : ¬ v 129 := u3x0 (i2951 v h) (neg2 x0) (neg2 x1)
theorem q2956xn102 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) (x1 : v 140) : ¬ v 102 := u3x0 (i2956 v h) (neg2 x0) (neg2 x1)
theorem q2957xn102 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) (x1 : v 148) : ¬ v 102 := u3x0 (i2957 v h) (neg2 x0) (neg2 x1)
theorem q2959xn110 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) (x1 : v 140) : ¬ v 110 := u3x0 (i2959 v h) (neg2 x0) (neg2 x1)
theorem q2962xn148 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) (x1 : v 140) : ¬ v 148 := u3x2 (i2962 v h) (neg2 x0) (neg2 x1)
theorem q2962xn140 (v : Nat → Prop) (h : Inputs v) (x0 : v 118) (x1 : v 148) : ¬ v 140 := u3x1 (i2962 v h) (neg2 x0) (neg2 x1)
theorem q3012xn391 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 391 := u2x0 (i3012 v h) x0
theorem q3013xn391 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) : ¬ v 391 := u2x0 (i3013 v h) (neg2 x0)
theorem q3013x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 391) (x1 : v 121) : False := u2x2 (i3013 v h) (neg2 x0) (neg2 x1)
theorem q3015xn392 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 392 := u2x0 (i3015 v h) x0
theorem q3016xn392 (v : Nat → Prop) (h : Inputs v) (x0 : v 97) : ¬ v 392 := u2x0 (i3016 v h) (neg2 x0)
theorem q3018xn393 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 393 := u2x0 (i3018 v h) x0
theorem q3019xn393 (v : Nat → Prop) (h : Inputs v) (x0 : v 105) : ¬ v 393 := u2x0 (i3019 v h) (neg2 x0)
theorem q3020xn393 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 65) : ¬ v 393 := u2x0 (i3020 v h) x0
theorem q3021xn394 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 394 := u2x0 (i3021 v h) x0
theorem q3021x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 394) (x1 : ¬ v 118) : False := u2x2 (i3021 v h) (neg2 x0) x1
theorem q3022xn394 (v : Nat → Prop) (h : Inputs v) (x0 : v 113) : ¬ v 394 := u2x0 (i3022 v h) (neg2 x0)
theorem q3023xn394 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 73) : ¬ v 394 := u2x0 (i3023 v h) x0
theorem q3023x73 (v : Nat → Prop) (h : Inputs v) (x0 : v 394) : v 73 := u2x1 (i3023 v h) (neg2 x0)
theorem q3024xn395 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 140) : ¬ v 395 := u2x0 (i3024 v h) x0
theorem q3024x140 (v : Nat → Prop) (h : Inputs v) (x0 : v 395) : v 140 := u2x1 (i3024 v h) (neg2 x0)
theorem q3025xn122 (v : Nat → Prop) (h : Inputs v) (x0 : v 395) : ¬ v 122 := u2x1 (i3025 v h) (neg2 x0)
theorem q3026xn395 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 81) : ¬ v 395 := u2x0 (i3026 v h) x0
theorem q3026x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 395) (x1 : ¬ v 81) : False := u2x2 (i3026 v h) (neg2 x0) x1
theorem q3026x81 (v : Nat → Prop) (h : Inputs v) (x0 : v 395) : v 81 := u2x1 (i3026 v h) (neg2 x0)
theorem q3027xn396 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 396 := u2x0 (i3027 v h) x0
theorem q3027x148 (v : Nat → Prop) (h : Inputs v) (x0 : v 396) : v 148 := u2x1 (i3027 v h) (neg2 x0)
theorem q3029xn396 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 89) : ¬ v 396 := u2x0 (i3029 v h) x0
theorem q3029x89 (v : Nat → Prop) (h : Inputs v) (x0 : v 396) : v 89 := u2x1 (i3029 v h) (neg2 x0)
theorem q3030x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 41) (x1 : ¬ v 391) (x2 : ¬ v 392) (x3 : ¬ v 393) (x4 : ¬ v 394) (x5 : ¬ v 395) (x6 : ¬ v 396) : False := u7x7 (i3030 v h) x0 x1 x2 x3 x4 x5 x6
theorem q3030x41 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 391) (x1 : ¬ v 392) (x2 : ¬ v 393) (x3 : ¬ v 394) (x4 : ¬ v 395) (x5 : ¬ v 396) : v 41 := u7x0 (i3030 v h) x0 x1 x2 x3 x4 x5
theorem q3030x394 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 41) (x1 : ¬ v 391) (x2 : ¬ v 392) (x3 : ¬ v 393) (x4 : ¬ v 395) (x5 : ¬ v 396) : v 394 := u7x4 (i3030 v h) x0 x1 x2 x3 x4 x5
theorem q3030x395 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 41) (x1 : ¬ v 391) (x2 : ¬ v 392) (x3 : ¬ v 393) (x4 : ¬ v 394) (x5 : ¬ v 396) : v 395 := u7x5 (i3030 v h) x0 x1 x2 x3 x4 x5
theorem q3030x396 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 41) (x1 : ¬ v 391) (x2 : ¬ v 392) (x3 : ¬ v 393) (x4 : ¬ v 394) (x5 : ¬ v 395) : v 396 := u7x6 (i3030 v h) x0 x1 x2 x3 x4 x5
theorem q3031xn397 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 397 := u2x0 (i3031 v h) x0
theorem q3032xn397 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) : ¬ v 397 := u2x0 (i3032 v h) (neg2 x0)
theorem q3034xn398 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 398 := u2x0 (i3034 v h) x0
theorem q3037xn399 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 399 := u2x0 (i3037 v h) x0
theorem q3039xn399 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 66) : ¬ v 399 := u2x0 (i3039 v h) x0
theorem q3039x66 (v : Nat → Prop) (h : Inputs v) (x0 : v 399) : v 66 := u2x1 (i3039 v h) (neg2 x0)
theorem q3040xn400 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 400 := u2x0 (i3040 v h) x0
theorem q3042xn400 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 74) : ¬ v 400 := u2x0 (i3042 v h) x0
theorem q3042x74 (v : Nat → Prop) (h : Inputs v) (x0 : v 400) : v 74 := u2x1 (i3042 v h) (neg2 x0)
theorem q3045xn401 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 82) : ¬ v 401 := u2x0 (i3045 v h) x0
theorem q3045x82 (v : Nat → Prop) (h : Inputs v) (x0 : v 401) : v 82 := u2x1 (i3045 v h) (neg2 x0)
theorem q3046xn402 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 402 := u2x0 (i3046 v h) x0
theorem q3046x148 (v : Nat → Prop) (h : Inputs v) (x0 : v 402) : v 148 := u2x1 (i3046 v h) (neg2 x0)
theorem q3048xn402 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 90) : ¬ v 402 := u2x0 (i3048 v h) x0
theorem q3048x90 (v : Nat → Prop) (h : Inputs v) (x0 : v 402) : v 90 := u2x1 (i3048 v h) (neg2 x0)
theorem q3049x42 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 397) (x1 : ¬ v 398) (x2 : ¬ v 399) (x3 : ¬ v 400) (x4 : ¬ v 401) (x5 : ¬ v 402) : v 42 := u7x0 (i3049 v h) x0 x1 x2 x3 x4 x5
theorem q3049x399 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 42) (x1 : ¬ v 397) (x2 : ¬ v 398) (x3 : ¬ v 400) (x4 : ¬ v 401) (x5 : ¬ v 402) : v 399 := u7x3 (i3049 v h) x0 x1 x2 x3 x4 x5
theorem q3049x400 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 42) (x1 : ¬ v 397) (x2 : ¬ v 398) (x3 : ¬ v 399) (x4 : ¬ v 401) (x5 : ¬ v 402) : v 400 := u7x4 (i3049 v h) x0 x1 x2 x3 x4 x5
theorem q3049x401 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 42) (x1 : ¬ v 397) (x2 : ¬ v 398) (x3 : ¬ v 399) (x4 : ¬ v 400) (x5 : ¬ v 402) : v 401 := u7x5 (i3049 v h) x0 x1 x2 x3 x4 x5
theorem q3049x402 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 42) (x1 : ¬ v 397) (x2 : ¬ v 398) (x3 : ¬ v 399) (x4 : ¬ v 400) (x5 : ¬ v 401) : v 402 := u7x6 (i3049 v h) x0 x1 x2 x3 x4 x5
theorem q3050xn403 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 403 := u2x0 (i3050 v h) x0
theorem q3051xn403 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) : ¬ v 403 := u2x0 (i3051 v h) (neg2 x0)
theorem q3051x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 403) (x1 : v 126) : False := u2x2 (i3051 v h) (neg2 x0) (neg2 x1)
theorem q3053xn404 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 404 := u2x0 (i3053 v h) x0
theorem q3056xn405 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 405 := u2x0 (i3056 v h) x0
theorem q3058xn405 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 67) : ¬ v 405 := u2x0 (i3058 v h) x0
theorem q3058x67 (v : Nat → Prop) (h : Inputs v) (x0 : v 405) : v 67 := u2x1 (i3058 v h) (neg2 x0)
theorem q3059xn406 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 406 := u2x0 (i3059 v h) x0
theorem q3059x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 406) (x1 : ¬ v 118) : False := u2x2 (i3059 v h) (neg2 x0) x1
theorem q3060xn406 (v : Nat → Prop) (h : Inputs v) (x0 : v 115) : ¬ v 406 := u2x0 (i3060 v h) (neg2 x0)
theorem q3061xn406 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 75) : ¬ v 406 := u2x0 (i3061 v h) x0
theorem q3061x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 406) (x1 : ¬ v 75) : False := u2x2 (i3061 v h) (neg2 x0) x1
theorem q3061x75 (v : Nat → Prop) (h : Inputs v) (x0 : v 406) : v 75 := u2x1 (i3061 v h) (neg2 x0)
theorem q3062xn407 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 140) : ¬ v 407 := u2x0 (i3062 v h) x0
theorem q3062x140 (v : Nat → Prop) (h : Inputs v) (x0 : v 407) : v 140 := u2x1 (i3062 v h) (neg2 x0)
theorem q3063xn407 (v : Nat → Prop) (h : Inputs v) (x0 : v 137) : ¬ v 407 := u2x0 (i3063 v h) (neg2 x0)
theorem q3063xn137 (v : Nat → Prop) (h : Inputs v) (x0 : v 407) : ¬ v 137 := u2x1 (i3063 v h) (neg2 x0)
theorem q3064xn407 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 83) : ¬ v 407 := u2x0 (i3064 v h) x0
theorem q3064x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 407) (x1 : ¬ v 83) : False := u2x2 (i3064 v h) (neg2 x0) x1
theorem q3064x83 (v : Nat → Prop) (h : Inputs v) (x0 : v 407) : v 83 := u2x1 (i3064 v h) (neg2 x0)
theorem q3065xn408 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 408 := u2x0 (i3065 v h) x0
theorem q3066xn408 (v : Nat → Prop) (h : Inputs v) (x0 : v 145) : ¬ v 408 := u2x0 (i3066 v h) (neg2 x0)
theorem q3066xn145 (v : Nat → Prop) (h : Inputs v) (x0 : v 408) : ¬ v 145 := u2x1 (i3066 v h) (neg2 x0)
theorem q3067xn408 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 91) : ¬ v 408 := u2x0 (i3067 v h) x0
theorem q3067x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 408) (x1 : ¬ v 91) : False := u2x2 (i3067 v h) (neg2 x0) x1
theorem q3067x91 (v : Nat → Prop) (h : Inputs v) (x0 : v 408) : v 91 := u2x1 (i3067 v h) (neg2 x0)
theorem q3068x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 43) (x1 : ¬ v 403) (x2 : ¬ v 404) (x3 : ¬ v 405) (x4 : ¬ v 406) (x5 : ¬ v 407) (x6 : ¬ v 408) : False := u7x7 (i3068 v h) x0 x1 x2 x3 x4 x5 x6
theorem q3068x43 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 403) (x1 : ¬ v 404) (x2 : ¬ v 405) (x3 : ¬ v 406) (x4 : ¬ v 407) (x5 : ¬ v 408) : v 43 := u7x0 (i3068 v h) x0 x1 x2 x3 x4 x5
theorem q3068x405 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 43) (x1 : ¬ v 403) (x2 : ¬ v 404) (x3 : ¬ v 406) (x4 : ¬ v 407) (x5 : ¬ v 408) : v 405 := u7x3 (i3068 v h) x0 x1 x2 x3 x4 x5
theorem q3068x406 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 43) (x1 : ¬ v 403) (x2 : ¬ v 404) (x3 : ¬ v 405) (x4 : ¬ v 407) (x5 : ¬ v 408) : v 406 := u7x4 (i3068 v h) x0 x1 x2 x3 x4 x5
theorem q3068x407 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 43) (x1 : ¬ v 403) (x2 : ¬ v 404) (x3 : ¬ v 405) (x4 : ¬ v 406) (x5 : ¬ v 408) : v 407 := u7x5 (i3068 v h) x0 x1 x2 x3 x4 x5
theorem q3068x408 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 43) (x1 : ¬ v 403) (x2 : ¬ v 404) (x3 : ¬ v 405) (x4 : ¬ v 406) (x5 : ¬ v 407) : v 408 := u7x6 (i3068 v h) x0 x1 x2 x3 x4 x5
theorem q3069xn409 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 409 := u2x0 (i3069 v h) x0
theorem q3070xn409 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) : ¬ v 409 := u2x0 (i3070 v h) (neg2 x0)
theorem q3070x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 409) (x1 : v 127) : False := u2x2 (i3070 v h) (neg2 x0) (neg2 x1)
theorem q3072xn410 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 410 := u2x0 (i3072 v h) x0
theorem q3075xn411 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 411 := u2x0 (i3075 v h) x0
theorem q3077xn411 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 68) : ¬ v 411 := u2x0 (i3077 v h) x0
theorem q3078xn412 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 412 := u2x0 (i3078 v h) x0
theorem q3078x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 412) (x1 : ¬ v 118) : False := u2x2 (i3078 v h) (neg2 x0) x1
theorem q3078x118 (v : Nat → Prop) (h : Inputs v) (x0 : v 412) : v 118 := u2x1 (i3078 v h) (neg2 x0)
theorem q3079xn116 (v : Nat → Prop) (h : Inputs v) (x0 : v 412) : ¬ v 116 := u2x1 (i3079 v h) (neg2 x0)
theorem q3080xn412 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 76) : ¬ v 412 := u2x0 (i3080 v h) x0
theorem q3080x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 412) (x1 : ¬ v 76) : False := u2x2 (i3080 v h) (neg2 x0) x1
theorem q3080x76 (v : Nat → Prop) (h : Inputs v) (x0 : v 412) : v 76 := u2x1 (i3080 v h) (neg2 x0)
theorem q3081xn413 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 140) : ¬ v 413 := u2x0 (i3081 v h) x0
theorem q3081x140 (v : Nat → Prop) (h : Inputs v) (x0 : v 413) : v 140 := u2x1 (i3081 v h) (neg2 x0)
theorem q3082xn413 (v : Nat → Prop) (h : Inputs v) (x0 : v 138) : ¬ v 413 := u2x0 (i3082 v h) (neg2 x0)
theorem q3083xn413 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 84) : ¬ v 413 := u2x0 (i3083 v h) x0
theorem q3083x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 413) (x1 : ¬ v 84) : False := u2x2 (i3083 v h) (neg2 x0) x1
theorem q3083x84 (v : Nat → Prop) (h : Inputs v) (x0 : v 413) : v 84 := u2x1 (i3083 v h) (neg2 x0)
theorem q3084xn414 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 414 := u2x0 (i3084 v h) x0
theorem q3084x148 (v : Nat → Prop) (h : Inputs v) (x0 : v 414) : v 148 := u2x1 (i3084 v h) (neg2 x0)
theorem q3085xn414 (v : Nat → Prop) (h : Inputs v) (x0 : v 146) : ¬ v 414 := u2x0 (i3085 v h) (neg2 x0)
theorem q3085xn146 (v : Nat → Prop) (h : Inputs v) (x0 : v 414) : ¬ v 146 := u2x1 (i3085 v h) (neg2 x0)
theorem q3086xn414 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 92) : ¬ v 414 := u2x0 (i3086 v h) x0
theorem q3086x92 (v : Nat → Prop) (h : Inputs v) (x0 : v 414) : v 92 := u2x1 (i3086 v h) (neg2 x0)
theorem q3087x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 44) (x1 : ¬ v 409) (x2 : ¬ v 410) (x3 : ¬ v 411) (x4 : ¬ v 412) (x5 : ¬ v 413) (x6 : ¬ v 414) : False := u7x7 (i3087 v h) x0 x1 x2 x3 x4 x5 x6
theorem q3087x44 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 409) (x1 : ¬ v 410) (x2 : ¬ v 411) (x3 : ¬ v 412) (x4 : ¬ v 413) (x5 : ¬ v 414) : v 44 := u7x0 (i3087 v h) x0 x1 x2 x3 x4 x5
theorem q3087x412 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 44) (x1 : ¬ v 409) (x2 : ¬ v 410) (x3 : ¬ v 411) (x4 : ¬ v 413) (x5 : ¬ v 414) : v 412 := u7x4 (i3087 v h) x0 x1 x2 x3 x4 x5
theorem q3087x413 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 44) (x1 : ¬ v 409) (x2 : ¬ v 410) (x3 : ¬ v 411) (x4 : ¬ v 412) (x5 : ¬ v 414) : v 413 := u7x5 (i3087 v h) x0 x1 x2 x3 x4 x5
theorem q3087x414 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 44) (x1 : ¬ v 409) (x2 : ¬ v 410) (x3 : ¬ v 411) (x4 : ¬ v 412) (x5 : ¬ v 413) : v 414 := u7x6 (i3087 v h) x0 x1 x2 x3 x4 x5
theorem q3088xn415 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 415 := u2x0 (i3088 v h) x0
theorem q3089xn415 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) : ¬ v 415 := u2x0 (i3089 v h) (neg2 x0)
theorem q3091xn416 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 416 := u2x0 (i3091 v h) x0
theorem q3094xn417 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 417 := u2x0 (i3094 v h) x0
theorem q3096xn417 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 69) : ¬ v 417 := u2x0 (i3096 v h) x0
theorem q3096x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 417) (x1 : ¬ v 69) : False := u2x2 (i3096 v h) (neg2 x0) x1
theorem q3096x69 (v : Nat → Prop) (h : Inputs v) (x0 : v 417) : v 69 := u2x1 (i3096 v h) (neg2 x0)
theorem q3097xn418 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 418 := u2x0 (i3097 v h) x0
theorem q3098xn418 (v : Nat → Prop) (h : Inputs v) (x0 : v 117) : ¬ v 418 := u2x0 (i3098 v h) (neg2 x0)
theorem q3098x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 418) (x1 : v 117) : False := u2x2 (i3098 v h) (neg2 x0) (neg2 x1)
theorem q3099xn418 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 77) : ¬ v 418 := u2x0 (i3099 v h) x0
theorem q3099x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 418) (x1 : ¬ v 77) : False := u2x2 (i3099 v h) (neg2 x0) x1
theorem q3099x77 (v : Nat → Prop) (h : Inputs v) (x0 : v 418) : v 77 := u2x1 (i3099 v h) (neg2 x0)
theorem q3100x140 (v : Nat → Prop) (h : Inputs v) (x0 : v 419) : v 140 := u2x1 (i3100 v h) (neg2 x0)
theorem q3101xn139 (v : Nat → Prop) (h : Inputs v) (x0 : v 419) : ¬ v 139 := u2x1 (i3101 v h) (neg2 x0)
theorem q3102xn419 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 85) : ¬ v 419 := u2x0 (i3102 v h) x0
theorem q3102x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 419) (x1 : ¬ v 85) : False := u2x2 (i3102 v h) (neg2 x0) x1
theorem q3102x85 (v : Nat → Prop) (h : Inputs v) (x0 : v 419) : v 85 := u2x1 (i3102 v h) (neg2 x0)
theorem q3103xn420 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 420 := u2x0 (i3103 v h) x0
theorem q3103x148 (v : Nat → Prop) (h : Inputs v) (x0 : v 420) : v 148 := u2x1 (i3103 v h) (neg2 x0)
theorem q3104xn420 (v : Nat → Prop) (h : Inputs v) (x0 : v 147) : ¬ v 420 := u2x0 (i3104 v h) (neg2 x0)
theorem q3105xn420 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 93) : ¬ v 420 := u2x0 (i3105 v h) x0
theorem q3105x93 (v : Nat → Prop) (h : Inputs v) (x0 : v 420) : v 93 := u2x1 (i3105 v h) (neg2 x0)
theorem q3106x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 45) (x1 : ¬ v 415) (x2 : ¬ v 416) (x3 : ¬ v 417) (x4 : ¬ v 418) (x5 : ¬ v 419) (x6 : ¬ v 420) : False := u7x7 (i3106 v h) x0 x1 x2 x3 x4 x5 x6
theorem q3106x45 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 415) (x1 : ¬ v 416) (x2 : ¬ v 417) (x3 : ¬ v 418) (x4 : ¬ v 419) (x5 : ¬ v 420) : v 45 := u7x0 (i3106 v h) x0 x1 x2 x3 x4 x5
theorem q3106x417 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 45) (x1 : ¬ v 415) (x2 : ¬ v 416) (x3 : ¬ v 418) (x4 : ¬ v 419) (x5 : ¬ v 420) : v 417 := u7x3 (i3106 v h) x0 x1 x2 x3 x4 x5
theorem q3106x418 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 45) (x1 : ¬ v 415) (x2 : ¬ v 416) (x3 : ¬ v 417) (x4 : ¬ v 419) (x5 : ¬ v 420) : v 418 := u7x4 (i3106 v h) x0 x1 x2 x3 x4 x5
theorem q3106x419 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 45) (x1 : ¬ v 415) (x2 : ¬ v 416) (x3 : ¬ v 417) (x4 : ¬ v 418) (x5 : ¬ v 420) : v 419 := u7x5 (i3106 v h) x0 x1 x2 x3 x4 x5
theorem q3106x420 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 45) (x1 : ¬ v 415) (x2 : ¬ v 416) (x3 : ¬ v 417) (x4 : ¬ v 418) (x5 : ¬ v 419) : v 420 := u7x6 (i3106 v h) x0 x1 x2 x3 x4 x5
theorem q3107xn421 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 421 := u2x0 (i3107 v h) x0
theorem q3110xn422 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 422 := u2x0 (i3110 v h) x0
theorem q3113xn423 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 423 := u2x0 (i3113 v h) x0
theorem q3115xn423 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 71) : ¬ v 423 := u2x0 (i3115 v h) x0
theorem q3115x71 (v : Nat → Prop) (h : Inputs v) (x0 : v 423) : v 71 := u2x1 (i3115 v h) (neg2 x0)
theorem q3116xn424 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 424 := u2x0 (i3116 v h) x0
theorem q3116x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 424) (x1 : ¬ v 118) : False := u2x2 (i3116 v h) (neg2 x0) x1
theorem q3118xn424 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 79) : ¬ v 424 := u2x0 (i3118 v h) x0
theorem q3118x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 424) (x1 : ¬ v 79) : False := u2x2 (i3118 v h) (neg2 x0) x1
theorem q3118x79 (v : Nat → Prop) (h : Inputs v) (x0 : v 424) : v 79 := u2x1 (i3118 v h) (neg2 x0)
theorem q3119xn425 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 140) : ¬ v 425 := u2x0 (i3119 v h) x0
theorem q3119x140 (v : Nat → Prop) (h : Inputs v) (x0 : v 425) : v 140 := u2x1 (i3119 v h) (neg2 x0)
theorem q3121xn425 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 87) : ¬ v 425 := u2x0 (i3121 v h) x0
theorem q3121x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 425) (x1 : ¬ v 87) : False := u2x2 (i3121 v h) (neg2 x0) x1
theorem q3121x87 (v : Nat → Prop) (h : Inputs v) (x0 : v 425) : v 87 := u2x1 (i3121 v h) (neg2 x0)
theorem q3122xn426 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 426 := u2x0 (i3122 v h) x0
theorem q3122x148 (v : Nat → Prop) (h : Inputs v) (x0 : v 426) : v 148 := u2x1 (i3122 v h) (neg2 x0)
theorem q3124xn426 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 95) : ¬ v 426 := u2x0 (i3124 v h) x0
theorem q3124x95 (v : Nat → Prop) (h : Inputs v) (x0 : v 426) : v 95 := u2x1 (i3124 v h) (neg2 x0)
theorem q3125x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 47) (x1 : ¬ v 421) (x2 : ¬ v 422) (x3 : ¬ v 423) (x4 : ¬ v 424) (x5 : ¬ v 425) (x6 : ¬ v 426) : False := u7x7 (i3125 v h) x0 x1 x2 x3 x4 x5 x6
theorem q3125x47 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 421) (x1 : ¬ v 422) (x2 : ¬ v 423) (x3 : ¬ v 424) (x4 : ¬ v 425) (x5 : ¬ v 426) : v 47 := u7x0 (i3125 v h) x0 x1 x2 x3 x4 x5
theorem q3125x423 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 47) (x1 : ¬ v 421) (x2 : ¬ v 422) (x3 : ¬ v 424) (x4 : ¬ v 425) (x5 : ¬ v 426) : v 423 := u7x3 (i3125 v h) x0 x1 x2 x3 x4 x5
theorem q3125x424 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 47) (x1 : ¬ v 421) (x2 : ¬ v 422) (x3 : ¬ v 423) (x4 : ¬ v 425) (x5 : ¬ v 426) : v 424 := u7x4 (i3125 v h) x0 x1 x2 x3 x4 x5
theorem q3125x425 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 47) (x1 : ¬ v 421) (x2 : ¬ v 422) (x3 : ¬ v 423) (x4 : ¬ v 424) (x5 : ¬ v 426) : v 425 := u7x5 (i3125 v h) x0 x1 x2 x3 x4 x5
theorem q3125x426 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 47) (x1 : ¬ v 421) (x2 : ¬ v 422) (x3 : ¬ v 423) (x4 : ¬ v 424) (x5 : ¬ v 425) : v 426 := u7x6 (i3125 v h) x0 x1 x2 x3 x4 x5
theorem q3126xn427 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) : ¬ v 427 := u2x0 (i3126 v h) x0
theorem q3129xn428 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 102) : ¬ v 428 := u2x0 (i3129 v h) x0
theorem q3132xn429 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 110) : ¬ v 429 := u2x0 (i3132 v h) x0
theorem q3134xn429 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 72) : ¬ v 429 := u2x0 (i3134 v h) x0
theorem q3134x72 (v : Nat → Prop) (h : Inputs v) (x0 : v 429) : v 72 := u2x1 (i3134 v h) (neg2 x0)
theorem q3135xn430 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 118) : ¬ v 430 := u2x0 (i3135 v h) x0
theorem q3135x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 430) (x1 : ¬ v 118) : False := u2x2 (i3135 v h) (neg2 x0) x1
theorem q3137xn430 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 80) : ¬ v 430 := u2x0 (i3137 v h) x0
theorem q3137x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 430) (x1 : ¬ v 80) : False := u2x2 (i3137 v h) (neg2 x0) x1
theorem q3137x80 (v : Nat → Prop) (h : Inputs v) (x0 : v 430) : v 80 := u2x1 (i3137 v h) (neg2 x0)
theorem q3138xn431 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 140) : ¬ v 431 := u2x0 (i3138 v h) x0
theorem q3138x140 (v : Nat → Prop) (h : Inputs v) (x0 : v 431) : v 140 := u2x1 (i3138 v h) (neg2 x0)
theorem q3140xn431 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 88) : ¬ v 431 := u2x0 (i3140 v h) x0
theorem q3140x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 431) (x1 : ¬ v 88) : False := u2x2 (i3140 v h) (neg2 x0) x1
theorem q3140x88 (v : Nat → Prop) (h : Inputs v) (x0 : v 431) : v 88 := u2x1 (i3140 v h) (neg2 x0)
theorem q3141xn432 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 148) : ¬ v 432 := u2x0 (i3141 v h) x0
theorem q3141x148 (v : Nat → Prop) (h : Inputs v) (x0 : v 432) : v 148 := u2x1 (i3141 v h) (neg2 x0)
theorem q3143xn432 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 96) : ¬ v 432 := u2x0 (i3143 v h) x0
theorem q3143x96 (v : Nat → Prop) (h : Inputs v) (x0 : v 432) : v 96 := u2x1 (i3143 v h) (neg2 x0)
theorem q3144x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 48) (x1 : ¬ v 427) (x2 : ¬ v 428) (x3 : ¬ v 429) (x4 : ¬ v 430) (x5 : ¬ v 431) (x6 : ¬ v 432) : False := u7x7 (i3144 v h) x0 x1 x2 x3 x4 x5 x6
theorem q3144x48 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 427) (x1 : ¬ v 428) (x2 : ¬ v 429) (x3 : ¬ v 430) (x4 : ¬ v 431) (x5 : ¬ v 432) : v 48 := u7x0 (i3144 v h) x0 x1 x2 x3 x4 x5
theorem q3144x429 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 48) (x1 : ¬ v 427) (x2 : ¬ v 428) (x3 : ¬ v 430) (x4 : ¬ v 431) (x5 : ¬ v 432) : v 429 := u7x3 (i3144 v h) x0 x1 x2 x3 x4 x5
theorem q3144x430 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 48) (x1 : ¬ v 427) (x2 : ¬ v 428) (x3 : ¬ v 429) (x4 : ¬ v 431) (x5 : ¬ v 432) : v 430 := u7x4 (i3144 v h) x0 x1 x2 x3 x4 x5
theorem q3144x431 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 48) (x1 : ¬ v 427) (x2 : ¬ v 428) (x3 : ¬ v 429) (x4 : ¬ v 430) (x5 : ¬ v 432) : v 431 := u7x5 (i3144 v h) x0 x1 x2 x3 x4 x5
theorem q3144x432 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 48) (x1 : ¬ v 427) (x2 : ¬ v 428) (x3 : ¬ v 429) (x4 : ¬ v 430) (x5 : ¬ v 431) : v 432 := u7x6 (i3144 v h) x0 x1 x2 x3 x4 x5
theorem q3145x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : ¬ v 121) : False := u2x2 (i3145 v h) (neg2 x0) x1
theorem q3145x121 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) : v 121 := u2x1 (i3145 v h) (neg2 x0)
theorem q3147x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : v 98) (x3 : ¬ v 97) : False := u4x4 (i3147 v h) (neg2 x0) (neg2 x1) (neg2 x2) x3
theorem q3150x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : ¬ v 97) (x3 : ¬ v 98) (x4 : v 106) (x5 : ¬ v 105) : False := u6x6 (i3150 v h) (neg2 x0) (neg2 x1) x2 x3 (neg2 x4) x5
theorem q3150x97 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : ¬ v 98) (x3 : v 106) (x4 : ¬ v 105) : v 97 := u6x2 (i3150 v h) (neg2 x0) (neg2 x1) x2 (neg2 x3) x4
theorem q3156x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : ¬ v 97) (x3 : ¬ v 98) (x4 : ¬ v 105) (x5 : ¬ v 106) (x6 : v 114) (x7 : ¬ v 113) : False := u8x8 (i3156 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 (neg2 x6) x7
theorem q3168xn136 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : ¬ v 97) (x3 : ¬ v 98) (x4 : ¬ v 105) (x5 : ¬ v 106) (x6 : ¬ v 113) (x7 : ¬ v 114) (x8 : ¬ v 122) : ¬ v 136 := u10x8 (i3168 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 x8
theorem q3168x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : ¬ v 97) (x3 : ¬ v 98) (x4 : ¬ v 105) (x5 : ¬ v 106) (x6 : ¬ v 113) (x7 : ¬ v 114) (x8 : v 136) (x9 : ¬ v 122) : False := u10x10 (i3168 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8) x9
theorem q3168x122 (v : Nat → Prop) (h : Inputs v) (x0 : v 121) (x1 : v 125) (x2 : ¬ v 97) (x3 : ¬ v 98) (x4 : ¬ v 105) (x5 : ¬ v 106) (x6 : ¬ v 113) (x7 : ¬ v 114) (x8 : v 136) : v 122 := u10x9 (i3168 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8)
theorem q3176x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : ¬ v 125) : False := u2x2 (i3176 v h) (neg2 x0) x1
theorem q3176x125 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) : v 125 := u2x1 (i3176 v h) (neg2 x0)
theorem q3177x125 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 126) (x1 : v 99) (x2 : ¬ v 98) : v 125 := u4x0 (i3177 v h) x0 (neg2 x1) x2
theorem q3178x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 126) (x2 : v 99) (x3 : ¬ v 98) : False := u4x4 (i3178 v h) (neg2 x0) (neg2 x1) (neg2 x2) x3
theorem q3181x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 126) (x2 : ¬ v 98) (x3 : ¬ v 99) (x4 : v 107) (x5 : ¬ v 106) : False := u6x6 (i3181 v h) (neg2 x0) (neg2 x1) x2 x3 (neg2 x4) x5
theorem q3187x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 126) (x2 : ¬ v 98) (x3 : ¬ v 99) (x4 : ¬ v 106) (x5 : ¬ v 107) (x6 : v 115) (x7 : ¬ v 114) : False := u8x8 (i3187 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 (neg2 x6) x7
theorem q3199xn125 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : ¬ v 98) (x2 : ¬ v 99) (x3 : ¬ v 106) (x4 : ¬ v 107) (x5 : ¬ v 114) (x6 : ¬ v 115) (x7 : v 137) (x8 : ¬ v 136) : ¬ v 125 := u10x0 (i3199 v h) (neg2 x0) x1 x2 x3 x4 x5 x6 (neg2 x7) x8
theorem q3199x136 (v : Nat → Prop) (h : Inputs v) (x0 : v 125) (x1 : v 126) (x2 : ¬ v 98) (x3 : ¬ v 99) (x4 : ¬ v 106) (x5 : ¬ v 107) (x6 : ¬ v 114) (x7 : ¬ v 115) (x8 : v 137) : v 136 := u10x9 (i3199 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8)
theorem q3207xn127 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 126) : ¬ v 127 := u2x0 (i3207 v h) x0
theorem q3207x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : ¬ v 126) : False := u2x2 (i3207 v h) (neg2 x0) x1
theorem q3207x126 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) : v 126 := u2x1 (i3207 v h) (neg2 x0)
theorem q3208xn100 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 126) (x1 : ¬ v 127) (x2 : ¬ v 99) : ¬ v 100 := u4x2 (i3208 v h) x0 x1 x2
theorem q3208x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 126) (x1 : ¬ v 127) (x2 : v 100) (x3 : ¬ v 99) : False := u4x4 (i3208 v h) x0 x1 (neg2 x2) x3
theorem q3208x126 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) (x1 : v 100) (x2 : ¬ v 99) : v 126 := u4x0 (i3208 v h) x0 (neg2 x1) x2
theorem q3209xn100 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) : ¬ v 100 := u4x2 (i3209 v h) (neg2 x0) (neg2 x1) x2
theorem q3209x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : v 100) (x3 : ¬ v 99) : False := u4x4 (i3209 v h) (neg2 x0) (neg2 x1) (neg2 x2) x3
theorem q3210x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 126) (x1 : ¬ v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : v 108) (x5 : ¬ v 107) : False := u6x6 (i3210 v h) x0 x1 x2 x3 (neg2 x4) x5
theorem q3212xn108 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : ¬ v 107) : ¬ v 108 := u6x4 (i3212 v h) (neg2 x0) (neg2 x1) x2 x3 x4
theorem q3212x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : v 108) (x5 : ¬ v 107) : False := u6x6 (i3212 v h) (neg2 x0) (neg2 x1) x2 x3 (neg2 x4) x5
theorem q3218x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : ¬ v 107) (x5 : ¬ v 108) (x6 : v 116) (x7 : ¬ v 115) : False := u8x8 (i3218 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 (neg2 x6) x7
theorem q3230xn138 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : ¬ v 107) (x5 : ¬ v 108) (x6 : ¬ v 115) (x7 : ¬ v 116) (x8 : ¬ v 137) : ¬ v 138 := u10x8 (i3230 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 x8
theorem q3230x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : ¬ v 107) (x5 : ¬ v 108) (x6 : ¬ v 115) (x7 : ¬ v 116) (x8 : v 138) (x9 : ¬ v 137) : False := u10x10 (i3230 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8) x9
theorem q3230x115 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : ¬ v 107) (x5 : ¬ v 108) (x6 : ¬ v 116) (x7 : v 138) (x8 : ¬ v 137) : v 115 := u10x6 (i3230 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 (neg2 x7) x8
theorem q3230x137 (v : Nat → Prop) (h : Inputs v) (x0 : v 126) (x1 : v 127) (x2 : ¬ v 99) (x3 : ¬ v 100) (x4 : ¬ v 107) (x5 : ¬ v 108) (x6 : ¬ v 115) (x7 : ¬ v 116) (x8 : v 138) : v 137 := u10x9 (i3230 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8)
theorem q3238xn128 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) : ¬ v 128 := u2x0 (i3238 v h) x0
theorem q3238x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) (x1 : ¬ v 127) : False := u2x2 (i3238 v h) (neg2 x0) x1
theorem q3238x127 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) : v 127 := u2x1 (i3238 v h) (neg2 x0)
theorem q3239x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) (x1 : ¬ v 128) (x2 : v 101) (x3 : ¬ v 100) : False := u4x4 (i3239 v h) x0 x1 (neg2 x2) x3
theorem q3240x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : v 101) (x3 : ¬ v 100) : False := u4x4 (i3240 v h) (neg2 x0) (neg2 x1) (neg2 x2) x3
theorem q3241x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) (x1 : ¬ v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : v 109) (x5 : ¬ v 108) : False := u6x6 (i3241 v h) x0 x1 x2 x3 (neg2 x4) x5
theorem q3241x100 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) (x1 : ¬ v 128) (x2 : ¬ v 101) (x3 : v 109) (x4 : ¬ v 108) : v 100 := u6x2 (i3241 v h) x0 x1 x2 (neg2 x3) x4
theorem q3243xn128 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : ¬ v 100) (x2 : ¬ v 101) (x3 : v 109) (x4 : ¬ v 108) : ¬ v 128 := u6x1 (i3243 v h) (neg2 x0) x1 x2 (neg2 x3) x4
theorem q3243xn109 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) : ¬ v 109 := u6x4 (i3243 v h) (neg2 x0) (neg2 x1) x2 x3 x4
theorem q3243x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : v 109) (x5 : ¬ v 108) : False := u6x6 (i3243 v h) (neg2 x0) (neg2 x1) x2 x3 (neg2 x4) x5
theorem q3245x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 127) (x1 : ¬ v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : ¬ v 109) (x6 : v 117) (x7 : ¬ v 116) : False := u8x8 (i3245 v h) x0 x1 x2 x3 x4 x5 (neg2 x6) x7
theorem q3249xn128 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : ¬ v 100) (x2 : ¬ v 101) (x3 : ¬ v 108) (x4 : ¬ v 109) (x5 : v 117) (x6 : ¬ v 116) : ¬ v 128 := u8x1 (i3249 v h) (neg2 x0) x1 x2 x3 x4 (neg2 x5) x6
theorem q3249xn117 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : ¬ v 109) (x6 : ¬ v 116) : ¬ v 117 := u8x6 (i3249 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6
theorem q3249x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : ¬ v 109) (x6 : v 117) (x7 : ¬ v 116) : False := u8x8 (i3249 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 (neg2 x6) x7
theorem q3249x109 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : v 117) (x6 : ¬ v 116) : v 109 := u8x5 (i3249 v h) (neg2 x0) (neg2 x1) x2 x3 x4 (neg2 x5) x6
theorem q3261xn139 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : ¬ v 109) (x6 : ¬ v 116) (x7 : ¬ v 117) (x8 : ¬ v 138) : ¬ v 139 := u10x8 (i3261 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 x8
theorem q3261xn128 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : ¬ v 100) (x2 : ¬ v 101) (x3 : ¬ v 108) (x4 : ¬ v 109) (x5 : ¬ v 116) (x6 : ¬ v 117) (x7 : v 139) (x8 : ¬ v 138) : ¬ v 128 := u10x1 (i3261 v h) (neg2 x0) x1 x2 x3 x4 x5 x6 (neg2 x7) x8
theorem q3261x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : ¬ v 109) (x6 : ¬ v 116) (x7 : ¬ v 117) (x8 : v 139) (x9 : ¬ v 138) : False := u10x10 (i3261 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8) x9
theorem q3261x138 (v : Nat → Prop) (h : Inputs v) (x0 : v 127) (x1 : v 128) (x2 : ¬ v 100) (x3 : ¬ v 101) (x4 : ¬ v 108) (x5 : ¬ v 109) (x6 : ¬ v 116) (x7 : ¬ v 117) (x8 : v 139) : v 138 := u10x9 (i3261 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 x6 x7 (neg2 x8)
theorem q3269xn129 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) : ¬ v 129 := u2x0 (i3269 v h) x0
theorem q3269x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 129) (x1 : ¬ v 128) : False := u2x2 (i3269 v h) (neg2 x0) x1
theorem q3269x128 (v : Nat → Prop) (h : Inputs v) (x0 : v 129) : v 128 := u2x1 (i3269 v h) (neg2 x0)
theorem q3270xn102 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) (x1 : ¬ v 129) (x2 : ¬ v 101) : ¬ v 102 := u4x2 (i3270 v h) x0 x1 x2
theorem q3270x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) (x1 : ¬ v 129) (x2 : v 102) (x3 : ¬ v 101) : False := u4x4 (i3270 v h) x0 x1 (neg2 x2) x3
theorem q3270x128 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 129) (x1 : v 102) (x2 : ¬ v 101) : v 128 := u4x0 (i3270 v h) x0 (neg2 x1) x2
theorem q3272x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) (x1 : ¬ v 129) (x2 : ¬ v 101) (x3 : ¬ v 102) (x4 : v 110) (x5 : ¬ v 109) : False := u6x6 (i3272 v h) x0 x1 x2 x3 (neg2 x4) x5
theorem q3274x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) (x1 : v 129) (x2 : ¬ v 101) (x3 : ¬ v 102) (x4 : v 110) (x5 : ¬ v 109) : False := u6x6 (i3274 v h) (neg2 x0) (neg2 x1) x2 x3 (neg2 x4) x5
theorem q3276x0 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) (x1 : ¬ v 129) (x2 : ¬ v 101) (x3 : ¬ v 102) (x4 : ¬ v 109) (x5 : ¬ v 110) (x6 : v 118) (x7 : ¬ v 117) : False := u8x8 (i3276 v h) x0 x1 x2 x3 x4 x5 (neg2 x6) x7
theorem q3276x109 (v : Nat → Prop) (h : Inputs v) (x0 : ¬ v 128) (x1 : ¬ v 129) (x2 : ¬ v 101) (x3 : ¬ v 102) (x4 : ¬ v 110) (x5 : v 118) (x6 : ¬ v 117) : v 109 := u8x4 (i3276 v h) x0 x1 x2 x3 x4 (neg2 x5) x6
theorem q3280x0 (v : Nat → Prop) (h : Inputs v) (x0 : v 128) (x1 : v 129) (x2 : ¬ v 101) (x3 : ¬ v 102) (x4 : ¬ v 109) (x5 : ¬ v 110) (x6 : v 118) (x7 : ¬ v 117) : False := u8x8 (i3280 v h) (neg2 x0) (neg2 x1) x2 x3 x4 x5 (neg2 x6) x7
end Cached8101.FU72Trace
