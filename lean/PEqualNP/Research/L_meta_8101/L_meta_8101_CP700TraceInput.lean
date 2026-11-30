import PEqualNP.Defs

namespace Cached8101.CP700Trace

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

theorem u12x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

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

theorem u13x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (n13 rest)))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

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

theorem u17x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) (n16 : ¬ p16) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x17 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (n16 rest)))))))))))))))))))))))))))))))))

theorem u18x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n16 : ¬ p16) (n17 : ¬ p17) : p15 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (n22 rest)))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u26x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (False.elim (n25 rest))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x30 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (Or.elim rest n27 (fun rest => (Or.elim rest n28 (fun rest => (n29 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c1 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4
  c2 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6
  c3 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8
  c5 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12
  c11 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 14
  c12 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c13 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c15 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c17 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12
  c22 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16
  c23 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 17
  c24 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 18
  c25 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 19
  c28 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 16 ∨ ¬ v 17
  c29 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18
  c30 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 19
  c31 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20
  c33 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 18
  c37 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 19
  c38 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 20
  c40 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 20
  c42 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 21
  c43 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 23
  c44 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 24
  c45 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 22 ∨ ¬ v 25
  c46 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 26
  c47 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 27
  c49 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24
  c50 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 23 ∨ ¬ v 25
  c51 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 26
  c52 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 27
  c54 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 24 ∨ ¬ v 25
  c55 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 26
  c56 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 24 ∨ ¬ v 27
  c57 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 28
  c61 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 27
  c62 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 26 ∨ ¬ v 28
  c63 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 28
  c65 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 31
  c66 : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 32
  c68 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 34
  c70 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 31
  c71 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 32
  c73 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34
  c74 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 35
  c75 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32
  c77 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34
  c78 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 35
  c80 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34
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
  c98 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 41
  c99 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 42
  c100 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 40
  c102 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 39 ∨ ¬ v 42
  c104 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 42
  c105 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 42
  c106 : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 44
  c107 : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45
  c109 : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 43 ∨ ¬ v 47
  c110 : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 48
  c112 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45
  c113 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46
  c114 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 47
  c115 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 48
  c116 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 49
  c121 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 47
  c122 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 48

structure Input1 (v : Nat → Prop) : Prop where
  c124 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 48
  c126 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 49
  c127 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 15 ∨ ¬ v 16
  c128 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 15 ∨ ¬ v 17
  c129 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18
  c130 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 19
  c131 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20
  c132 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21
  c134 : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 18
  c138 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 18
  c141 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 21
  c142 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 19
  c143 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20
  c147 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 21
  c148 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 22 ∨ ¬ v 23
  c149 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24
  c150 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 25
  c151 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 26
  c152 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27
  c153 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 28
  c154 : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 24
  c159 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 24 ∨ ¬ v 25
  c160 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 26
  c161 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 24 ∨ ¬ v 27
  c162 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28
  c165 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 28
  c168 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 28
  c169 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 29 ∨ ¬ v 30
  c170 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31
  c171 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32
  c173 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34
  c180 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32
  c181 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 33
  c184 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 33
  c185 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34
  c186 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 35
  c187 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 34
  c189 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 35
  c190 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 37
  c191 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38
  c192 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 39
  c193 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 40
  c194 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 41
  c195 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 36 ∨ ¬ v 42
  c201 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 39
  c202 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 40
  c204 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 42
  c205 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 40
  c207 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 39 ∨ ¬ v 42
  c209 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 40 ∨ ¬ v 42
  c210 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 42
  c211 : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ ¬ v 44
  c212 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45
  c213 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46
  c215 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 48
  c220 : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 44 ∨ ¬ v 48
  c222 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46
  c224 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 48
  c226 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 47
  c227 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 48
  c229 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 48
  c231 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 49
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
  c247 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 26
  c248 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 27
  c250 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 27
  c251 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 28

structure Input2 (v : Nat → Prop) : Prop where
  c252 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 28
  c253 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30
  c255 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32
  c260 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32
  c264 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 32
  c268 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 32 ∨ ¬ v 33
  c269 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34
  c270 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35
  c273 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 35
  c274 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 37
  c276 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 39
  c277 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 40
  c279 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 42
  c281 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 39
  c282 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 37 ∨ ¬ v 40
  c284 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 42
  c288 : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 42
  c289 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 39 ∨ ¬ v 40
  c290 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 39 ∨ ¬ v 41
  c291 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 39 ∨ ¬ v 42
  c293 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 40 ∨ ¬ v 42
  c294 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 42
  c295 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44
  c297 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 46
  c299 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 48
  c301 : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45
  c302 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 46
  c304 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 48
  c305 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 49
  c308 : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 45 ∨ ¬ v 48
  c310 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 47
  c311 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 48
  c312 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 46 ∨ ¬ v 49
  c313 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 47 ∨ ¬ v 48
  c315 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 48 ∨ ¬ v 49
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
  c337 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 37
  c338 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 38
  c339 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 36 ∨ ¬ v 39
  c340 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 36 ∨ ¬ v 40
  c342 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 42
  c343 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 38
  c344 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 37 ∨ ¬ v 39
  c345 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 40
  c347 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 37 ∨ ¬ v 42
  c348 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 39
  c349 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 40
  c351 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 42
  c352 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 40
  c354 : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 39 ∨ ¬ v 42
  c355 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 41
  c356 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 40 ∨ ¬ v 42
  c357 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 41 ∨ ¬ v 42
  c358 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 44
  c359 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 45
  c361 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 47
  c362 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 48
  c364 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 45
  c366 : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 47
  c367 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 48
  c368 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 44 ∨ ¬ v 49

structure Input3 (v : Nat → Prop) : Prop where
  c369 : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 45 ∨ ¬ v 46
  c370 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 47
  c371 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 45 ∨ ¬ v 48
  c372 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 49
  c373 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 47
  c374 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 46 ∨ ¬ v 48
  c376 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 47 ∨ ¬ v 48
  c377 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 47 ∨ ¬ v 49
  c378 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 48 ∨ ¬ v 49
  c379 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 37
  c381 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 39
  c382 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 40
  c383 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41
  c384 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 42
  c388 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 41
  c389 : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 42
  c390 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39
  c392 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 41
  c393 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 42
  c394 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 40
  c395 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 41
  c396 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 42
  c397 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 41
  c398 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42
  c399 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 42
  c402 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 46
  c404 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 48
  c407 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 46
  c409 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 48
  c411 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 46
  c413 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 48
  c415 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 47
  c416 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 48
  c418 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 48
  c420 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 48 ∨ ¬ v 49
  c421 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 44
  c422 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 45
  c423 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 46
  c424 : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 47
  c425 : ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 48
  c426 : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 49
  c427 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 45
  c428 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 44 ∨ ¬ v 46
  c429 : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 47
  c430 : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 48
  c431 : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 49
  c432 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46
  c433 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 47
  c434 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 48
  c435 : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 49
  c436 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 47
  c437 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 48
  c438 : ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 49
  c439 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 48
  c440 : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 49
  c441 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 49
  c442 : ¬ v 50
  c443 : v 51 ∨ v 52 ∨ v 53 ∨ v 54 ∨ v 55
  c444 : v 60 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 64
  c445 : ¬ v 60 ∨ v 56
  c447 : ¬ v 61 ∨ v 50
  c450 : ¬ v 62 ∨ v 67
  c452 : ¬ v 63 ∨ v 68
  c454 : ¬ v 64 ∨ v 69
  c455 : ¬ v 51 ∨ v 56
  c457 : ¬ v 51 ∨ ¬ v 71 ∨ v 3
  c458 : ¬ v 51 ∨ ¬ v 72 ∨ v 15
  c459 : ¬ v 51 ∨ ¬ v 73 ∨ v 22
  c460 : ¬ v 51 ∨ ¬ v 74 ∨ v 29
  c461 : ¬ v 51 ∨ ¬ v 75 ∨ v 36
  c462 : ¬ v 51 ∨ ¬ v 76 ∨ v 43
  c463 : ¬ v 52 ∨ v 50
  c471 : ¬ v 53 ∨ v 57
  c472 : ¬ v 53 ∨ ¬ v 84
  c473 : ¬ v 53 ∨ ¬ v 85 ∨ v 3
  c474 : ¬ v 53 ∨ ¬ v 86 ∨ v 15
  c475 : ¬ v 53 ∨ ¬ v 87 ∨ v 22
  c476 : ¬ v 53 ∨ ¬ v 88 ∨ v 29
  c478 : ¬ v 53 ∨ ¬ v 90 ∨ v 43
  c479 : ¬ v 54 ∨ v 58

structure Input4 (v : Nat → Prop) : Prop where
  c483 : ¬ v 54 ∨ ¬ v 94 ∨ v 22
  c487 : ¬ v 55 ∨ v 59
  c488 : ¬ v 55 ∨ ¬ v 98
  c490 : ¬ v 55 ∨ ¬ v 100 ∨ v 15
  c492 : ¬ v 55 ∨ ¬ v 102 ∨ v 29
  c493 : ¬ v 55 ∨ ¬ v 103 ∨ v 36
  c494 : ¬ v 55 ∨ ¬ v 104 ∨ v 43
  c588 : ¬ v 145 ∨ ¬ v 73
  c596 : ¬ v 146 ∨ v 50
  c606 : ¬ v 147 ∨ ¬ v 87
  c619 : ¬ v 148 ∨ ¬ v 129 ∨ v 25
  c628 : ¬ v 149 ∨ ¬ v 136 ∨ v 25
  c632 : v 22 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149
  c633 : ¬ v 150 ∨ v 56
  c642 : ¬ v 151 ∨ v 50
  c652 : ¬ v 152 ∨ ¬ v 88
  c666 : ¬ v 153 ∨ ¬ v 130 ∨ v 33
  c669 : ¬ v 154 ∨ v 59
  c678 : v 29 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154
  c771 : ¬ v 78
  c772 : v 165 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169
  c773 : v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174
  c774 : ¬ v 170 ∨ v 71
  c776 : ¬ v 171 ∨ v 78
  c778 : ¬ v 172 ∨ v 85
  c779 : ¬ v 172 ∨ v 67
  c780 : ¬ v 173 ∨ v 92
  c781 : ¬ v 173 ∨ v 68
  c782 : ¬ v 174 ∨ v 99
  c783 : ¬ v 174 ∨ v 69
  c784 : ¬ v 165 ∨ v 71
  c786 : ¬ v 165 ∨ ¬ v 56 ∨ v 2
  c787 : ¬ v 165 ∨ ¬ v 72 ∨ v 16
  c788 : ¬ v 165 ∨ ¬ v 73 ∨ v 23
  c789 : ¬ v 165 ∨ ¬ v 74 ∨ v 30
  c790 : ¬ v 165 ∨ ¬ v 75 ∨ v 37
  c791 : ¬ v 165 ∨ ¬ v 76 ∨ v 44
  c792 : ¬ v 166 ∨ v 78
  c800 : ¬ v 167 ∨ v 85
  c801 : ¬ v 167 ∨ ¬ v 120
  c802 : ¬ v 167 ∨ ¬ v 57 ∨ v 2
  c803 : ¬ v 167 ∨ ¬ v 86 ∨ v 16
  c804 : ¬ v 167 ∨ ¬ v 87 ∨ v 23
  c805 : ¬ v 167 ∨ ¬ v 88 ∨ v 30
  c806 : ¬ v 167 ∨ ¬ v 89 ∨ v 37
  c808 : ¬ v 168 ∨ v 92
  c809 : ¬ v 168 ∨ ¬ v 127
  c810 : ¬ v 168 ∨ ¬ v 58 ∨ v 2
  c811 : ¬ v 168 ∨ ¬ v 93 ∨ v 16
  c812 : ¬ v 168 ∨ ¬ v 94 ∨ v 23
  c816 : ¬ v 169 ∨ v 99
  c818 : ¬ v 169 ∨ ¬ v 59 ∨ v 2
  c820 : ¬ v 169 ∨ ¬ v 101 ∨ v 23
  c823 : ¬ v 169 ∨ ¬ v 104 ∨ v 44
  c825 : ¬ v 175 ∨ ¬ v 56
  c833 : ¬ v 176 ∨ v 78
  c842 : ¬ v 177 ∨ v 85
  c851 : ¬ v 178 ∨ v 92
  c860 : ¬ v 179 ∨ v 99
  c869 : v 2 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179
  c871 : ¬ v 180 ∨ ¬ v 72
  c879 : ¬ v 181 ∨ v 78
  c888 : ¬ v 182 ∨ v 85
  c898 : ¬ v 183 ∨ ¬ v 93
  c906 : ¬ v 184 ∨ v 99
  c915 : v 16 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184
  c917 : ¬ v 185 ∨ ¬ v 73
  c925 : ¬ v 186 ∨ v 78
  c935 : ¬ v 187 ∨ ¬ v 87
  c943 : ¬ v 188 ∨ v 92
  c952 : ¬ v 189 ∨ v 99
  c961 : v 23 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189
  c1008 : ¬ v 195 ∨ v 71
  c1009 : ¬ v 195 ∨ ¬ v 75
  c1017 : ¬ v 196 ∨ v 78
  c1032 : ¬ v 197 ∨ ¬ v 123 ∨ v 40
  c1033 : ¬ v 197 ∨ ¬ v 124 ∨ v 41
  c1035 : ¬ v 198 ∨ v 92
  c1036 : ¬ v 198 ∨ ¬ v 96
  c1045 : ¬ v 199 ∨ ¬ v 103

structure Input5 (v : Nat → Prop) : Prop where
  c1046 : ¬ v 199 ∨ ¬ v 98 ∨ v 36
  c1053 : v 37 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199
  c1054 : ¬ v 200 ∨ v 71
  c1055 : ¬ v 200 ∨ ¬ v 76
  c1063 : ¬ v 201 ∨ v 78
  c1072 : ¬ v 202 ∨ v 85
  c1078 : ¬ v 202 ∨ ¬ v 123 ∨ v 47
  c1080 : ¬ v 202 ∨ ¬ v 125 ∨ v 49
  c1081 : ¬ v 203 ∨ v 92
  c1082 : ¬ v 203 ∨ ¬ v 97
  c1083 : ¬ v 203 ∨ ¬ v 91 ∨ v 43
  c1091 : ¬ v 204 ∨ ¬ v 104
  c1092 : ¬ v 204 ∨ ¬ v 98 ∨ v 43
  c1099 : v 44 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204
  c1100 : ¬ v 79
  c1101 : v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209
  c1102 : v 210 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214
  c1103 : ¬ v 210 ∨ v 72
  c1105 : ¬ v 211 ∨ v 79
  c1107 : ¬ v 212 ∨ v 86
  c1108 : ¬ v 212 ∨ v 67
  c1109 : ¬ v 213 ∨ v 93
  c1110 : ¬ v 213 ∨ v 68
  c1111 : ¬ v 214 ∨ v 100
  c1112 : ¬ v 214 ∨ v 69
  c1113 : ¬ v 205 ∨ v 72
  c1115 : ¬ v 205 ∨ ¬ v 56 ∨ v 5
  c1116 : ¬ v 205 ∨ ¬ v 71 ∨ v 6
  c1117 : ¬ v 205 ∨ ¬ v 73 ∨ v 24
  c1118 : ¬ v 205 ∨ ¬ v 74 ∨ v 31
  c1119 : ¬ v 205 ∨ ¬ v 75 ∨ v 38
  c1120 : ¬ v 205 ∨ ¬ v 76 ∨ v 45
  c1121 : ¬ v 206 ∨ v 79
  c1129 : ¬ v 207 ∨ v 86
  c1130 : ¬ v 207 ∨ ¬ v 121
  c1131 : ¬ v 207 ∨ ¬ v 57 ∨ v 5
  c1132 : ¬ v 207 ∨ ¬ v 85 ∨ v 6
  c1133 : ¬ v 207 ∨ ¬ v 87 ∨ v 24
  c1134 : ¬ v 207 ∨ ¬ v 88 ∨ v 31
  c1135 : ¬ v 207 ∨ ¬ v 89 ∨ v 38
  c1136 : ¬ v 207 ∨ ¬ v 90 ∨ v 45
  c1137 : ¬ v 208 ∨ v 93
  c1138 : ¬ v 208 ∨ ¬ v 128
  c1140 : ¬ v 208 ∨ ¬ v 92 ∨ v 6
  c1141 : ¬ v 208 ∨ ¬ v 94 ∨ v 24
  c1142 : ¬ v 208 ∨ ¬ v 95 ∨ v 31
  c1143 : ¬ v 208 ∨ ¬ v 96 ∨ v 38
  c1144 : ¬ v 208 ∨ ¬ v 97 ∨ v 45
  c1145 : ¬ v 209 ∨ v 100
  c1154 : ¬ v 215 ∨ ¬ v 56
  c1162 : ¬ v 216 ∨ v 79
  c1171 : ¬ v 217 ∨ v 86
  c1180 : ¬ v 218 ∨ v 93
  c1188 : ¬ v 218 ∨ ¬ v 132 ∨ v 13
  c1189 : ¬ v 219 ∨ v 100
  c1198 : v 5 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219
  c1199 : ¬ v 220 ∨ v 72
  c1200 : ¬ v 220 ∨ ¬ v 71
  c1208 : ¬ v 221 ∨ v 79
  c1220 : ¬ v 222 ∨ ¬ v 120 ∨ v 4
  c1222 : ¬ v 222 ∨ ¬ v 122 ∨ v 8
  c1224 : ¬ v 222 ∨ ¬ v 124 ∨ v 12
  c1226 : ¬ v 223 ∨ v 93
  c1230 : ¬ v 223 ∨ ¬ v 128 ∨ v 6
  c1235 : ¬ v 224 ∨ v 100
  c1238 : ¬ v 224 ∨ ¬ v 134 ∨ v 4
  c1244 : v 6 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224
  c1245 : ¬ v 225 ∨ v 72
  c1254 : ¬ v 226 ∨ v 79
  c1268 : ¬ v 227 ∨ ¬ v 122 ∨ v 25
  c1269 : ¬ v 227 ∨ ¬ v 123 ∨ v 26
  c1270 : ¬ v 227 ∨ ¬ v 124 ∨ v 27
  c1273 : ¬ v 228 ∨ ¬ v 94
  c1281 : ¬ v 229 ∨ v 100
  c1284 : ¬ v 229 ∨ ¬ v 134 ∨ v 23
  c1285 : ¬ v 229 ∨ ¬ v 135 ∨ v 24
  c1290 : v 24 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229
  c1291 : ¬ v 230 ∨ v 72
  c1300 : ¬ v 231 ∨ v 79
  c1310 : ¬ v 232 ∨ ¬ v 88

structure Input6 (v : Nat → Prop) : Prop where
  c1312 : ¬ v 232 ∨ ¬ v 120 ∨ v 30
  c1315 : ¬ v 232 ∨ ¬ v 123 ∨ v 33
  c1318 : ¬ v 233 ∨ v 93
  c1319 : ¬ v 233 ∨ ¬ v 95
  c1327 : ¬ v 234 ∨ v 100
  c1329 : ¬ v 234 ∨ ¬ v 98 ∨ v 29
  c1331 : ¬ v 234 ∨ ¬ v 135 ∨ v 31
  c1336 : v 31 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234
  c1337 : ¬ v 235 ∨ v 72
  c1338 : ¬ v 235 ∨ ¬ v 75
  c1346 : ¬ v 236 ∨ v 79
  c1355 : ¬ v 237 ∨ v 86
  c1360 : ¬ v 237 ∨ ¬ v 122 ∨ v 39
  c1362 : ¬ v 237 ∨ ¬ v 124 ∨ v 41
  c1364 : ¬ v 238 ∨ v 93
  c1365 : ¬ v 238 ∨ ¬ v 96
  c1371 : ¬ v 238 ∨ ¬ v 131 ∨ v 41
  c1373 : ¬ v 239 ∨ v 100
  c1374 : ¬ v 239 ∨ ¬ v 103
  c1382 : v 38 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239
  c1383 : ¬ v 240 ∨ v 72
  c1384 : ¬ v 240 ∨ ¬ v 76
  c1392 : ¬ v 241 ∨ v 79
  c1404 : ¬ v 242 ∨ ¬ v 120 ∨ v 44
  c1407 : ¬ v 242 ∨ ¬ v 123 ∨ v 47
  c1409 : ¬ v 242 ∨ ¬ v 125 ∨ v 49
  c1410 : ¬ v 243 ∨ v 93
  c1411 : ¬ v 243 ∨ ¬ v 97
  c1414 : ¬ v 243 ∨ ¬ v 128 ∨ v 45
  c1419 : ¬ v 244 ∨ v 100
  c1420 : ¬ v 244 ∨ ¬ v 104
  c1427 : ¬ v 244 ∨ ¬ v 139 ∨ v 49
  c1428 : v 45 ∨ v 240 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244
  c1429 : ¬ v 80
  c1430 : v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249
  c1431 : v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254
  c1432 : ¬ v 250 ∨ v 73
  c1434 : ¬ v 251 ∨ v 80
  c1436 : ¬ v 252 ∨ v 87
  c1437 : ¬ v 252 ∨ v 67
  c1438 : ¬ v 253 ∨ v 94
  c1439 : ¬ v 253 ∨ v 68
  c1440 : ¬ v 254 ∨ v 101
  c1441 : ¬ v 254 ∨ v 69
  c1442 : ¬ v 245 ∨ v 73
  c1447 : ¬ v 245 ∨ ¬ v 74 ∨ v 32
  c1448 : ¬ v 245 ∨ ¬ v 75 ∨ v 39
  c1450 : ¬ v 246 ∨ v 80
  c1458 : ¬ v 247 ∨ v 87
  c1459 : ¬ v 247 ∨ ¬ v 122
  c1460 : ¬ v 247 ∨ ¬ v 57 ∨ v 7
  c1461 : ¬ v 247 ∨ ¬ v 85 ∨ v 8
  c1462 : ¬ v 247 ∨ ¬ v 86 ∨ v 18
  c1463 : ¬ v 247 ∨ ¬ v 88 ∨ v 32
  c1464 : ¬ v 247 ∨ ¬ v 89 ∨ v 39
  c1465 : ¬ v 247 ∨ ¬ v 90 ∨ v 46
  c1466 : ¬ v 248 ∨ v 94
  c1467 : ¬ v 248 ∨ ¬ v 129
  c1468 : ¬ v 248 ∨ ¬ v 58 ∨ v 7
  c1469 : ¬ v 248 ∨ ¬ v 92 ∨ v 8
  c1470 : ¬ v 248 ∨ ¬ v 93 ∨ v 18
  c1471 : ¬ v 248 ∨ ¬ v 95 ∨ v 32
  c1472 : ¬ v 248 ∨ ¬ v 96 ∨ v 39
  c1473 : ¬ v 248 ∨ ¬ v 97 ∨ v 46
  c1474 : ¬ v 249 ∨ v 101
  c1475 : ¬ v 249 ∨ ¬ v 136
  c1480 : ¬ v 249 ∨ ¬ v 103 ∨ v 39
  c1483 : ¬ v 255 ∨ ¬ v 56
  c1491 : ¬ v 256 ∨ v 80
  c1500 : ¬ v 257 ∨ v 87
  c1505 : ¬ v 257 ∨ ¬ v 122 ∨ v 7
  c1516 : ¬ v 258 ∨ ¬ v 131 ∨ v 11
  c1517 : ¬ v 258 ∨ ¬ v 132 ∨ v 13
  c1518 : ¬ v 259 ∨ v 101
  c1527 : v 7 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 ∨ v 259
  c1528 : ¬ v 260 ∨ v 73
  c1529 : ¬ v 260 ∨ ¬ v 71
  c1537 : ¬ v 261 ∨ v 80
  c1546 : ¬ v 262 ∨ v 87
  c1549 : ¬ v 262 ∨ ¬ v 120 ∨ v 4

structure Input7 (v : Nat → Prop) : Prop where
  c1551 : ¬ v 262 ∨ ¬ v 122 ∨ v 8
  c1553 : ¬ v 262 ∨ ¬ v 124 ∨ v 12
  c1554 : ¬ v 262 ∨ ¬ v 125 ∨ v 14
  c1555 : ¬ v 263 ∨ v 94
  c1558 : ¬ v 263 ∨ ¬ v 127 ∨ v 4
  c1562 : ¬ v 263 ∨ ¬ v 131 ∨ v 12
  c1563 : ¬ v 263 ∨ ¬ v 132 ∨ v 14
  c1564 : ¬ v 264 ∨ v 101
  c1568 : ¬ v 264 ∨ ¬ v 135 ∨ v 6
  c1573 : v 8 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264
  c1575 : ¬ v 265 ∨ ¬ v 72
  c1583 : ¬ v 266 ∨ v 80
  c1596 : ¬ v 267 ∨ ¬ v 121 ∨ v 17
  c1601 : ¬ v 268 ∨ v 94
  c1610 : ¬ v 269 ∨ v 101
  c1619 : v 18 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269
  c1621 : ¬ v 270 ∨ ¬ v 74
  c1629 : ¬ v 271 ∨ v 80
  c1644 : ¬ v 272 ∨ ¬ v 123 ∨ v 33
  c1648 : ¬ v 273 ∨ ¬ v 95
  c1656 : ¬ v 274 ∨ v 101
  c1665 : v 32 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274
  c1666 : ¬ v 275 ∨ v 73
  c1675 : ¬ v 276 ∨ v 80
  c1684 : ¬ v 277 ∨ v 87
  c1686 : ¬ v 277 ∨ ¬ v 84 ∨ v 36
  c1687 : ¬ v 277 ∨ ¬ v 120 ∨ v 37
  c1689 : ¬ v 277 ∨ ¬ v 122 ∨ v 39
  c1691 : ¬ v 277 ∨ ¬ v 124 ∨ v 41
  c1693 : ¬ v 278 ∨ v 94
  c1694 : ¬ v 278 ∨ ¬ v 96
  c1695 : ¬ v 278 ∨ ¬ v 91 ∨ v 36
  c1696 : ¬ v 278 ∨ ¬ v 127 ∨ v 37
  c1697 : ¬ v 278 ∨ ¬ v 128 ∨ v 38
  c1700 : ¬ v 278 ∨ ¬ v 131 ∨ v 41
  c1702 : ¬ v 279 ∨ v 101
  c1703 : ¬ v 279 ∨ ¬ v 103
  c1711 : v 39 ∨ v 275 ∨ v 276 ∨ v 277 ∨ v 278 ∨ v 279
  c1712 : ¬ v 280 ∨ v 73
  c1721 : ¬ v 281 ∨ v 80
  c1730 : ¬ v 282 ∨ v 87
  c1732 : ¬ v 282 ∨ ¬ v 84 ∨ v 43
  c1733 : ¬ v 282 ∨ ¬ v 120 ∨ v 44
  c1734 : ¬ v 282 ∨ ¬ v 121 ∨ v 45
  c1739 : ¬ v 283 ∨ v 94
  c1740 : ¬ v 283 ∨ ¬ v 97
  c1747 : ¬ v 283 ∨ ¬ v 132 ∨ v 49
  c1748 : ¬ v 284 ∨ v 101
  c1749 : ¬ v 284 ∨ ¬ v 104
  c1757 : v 46 ∨ v 280 ∨ v 281 ∨ v 282 ∨ v 283 ∨ v 284
  c1758 : ¬ v 81
  c1759 : v 285 ∨ v 286 ∨ v 287 ∨ v 288 ∨ v 289
  c1760 : v 290 ∨ v 291 ∨ v 292 ∨ v 293 ∨ v 294
  c1761 : ¬ v 290 ∨ v 74
  c1763 : ¬ v 291 ∨ v 81
  c1765 : ¬ v 292 ∨ v 88
  c1766 : ¬ v 292 ∨ v 67
  c1767 : ¬ v 293 ∨ v 95
  c1768 : ¬ v 293 ∨ v 68
  c1769 : ¬ v 294 ∨ v 102
  c1770 : ¬ v 294 ∨ v 69
  c1771 : ¬ v 285 ∨ v 74
  c1774 : ¬ v 285 ∨ ¬ v 71 ∨ v 10
  c1776 : ¬ v 285 ∨ ¬ v 73 ∨ v 26
  c1779 : ¬ v 286 ∨ v 81
  c1787 : ¬ v 287 ∨ v 88
  c1788 : ¬ v 287 ∨ ¬ v 123
  c1790 : ¬ v 287 ∨ ¬ v 85 ∨ v 10
  c1791 : ¬ v 287 ∨ ¬ v 86 ∨ v 19
  c1792 : ¬ v 287 ∨ ¬ v 87 ∨ v 26
  c1793 : ¬ v 287 ∨ ¬ v 89 ∨ v 40
  c1794 : ¬ v 287 ∨ ¬ v 90 ∨ v 47
  c1795 : ¬ v 288 ∨ v 95
  c1796 : ¬ v 288 ∨ ¬ v 130
  c1798 : ¬ v 288 ∨ ¬ v 92 ∨ v 10
  c1799 : ¬ v 288 ∨ ¬ v 93 ∨ v 19
  c1800 : ¬ v 288 ∨ ¬ v 94 ∨ v 26
  c1801 : ¬ v 288 ∨ ¬ v 96 ∨ v 40
  c1802 : ¬ v 288 ∨ ¬ v 97 ∨ v 47
  c1803 : ¬ v 289 ∨ v 102

structure Input8 (v : Nat → Prop) : Prop where
  c1804 : ¬ v 289 ∨ ¬ v 137
  c1807 : ¬ v 289 ∨ ¬ v 100 ∨ v 19
  c1808 : ¬ v 289 ∨ ¬ v 101 ∨ v 26
  c1809 : ¬ v 289 ∨ ¬ v 103 ∨ v 40
  c1810 : ¬ v 289 ∨ ¬ v 104 ∨ v 47
  c1812 : ¬ v 295 ∨ ¬ v 56
  c1820 : ¬ v 296 ∨ v 81
  c1829 : ¬ v 297 ∨ v 88
  c1831 : ¬ v 297 ∨ ¬ v 84 ∨ v 1
  c1836 : ¬ v 297 ∨ ¬ v 124 ∨ v 11
  c1838 : ¬ v 298 ∨ v 95
  c1840 : ¬ v 298 ∨ ¬ v 91 ∨ v 1
  c1847 : ¬ v 299 ∨ v 102
  c1849 : ¬ v 299 ∨ ¬ v 98 ∨ v 1
  c1851 : ¬ v 299 ∨ ¬ v 135 ∨ v 5
  c1856 : v 9 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299
  c1858 : ¬ v 300 ∨ ¬ v 71
  c1866 : ¬ v 301 ∨ v 81
  c1875 : ¬ v 302 ∨ v 88
  c1878 : ¬ v 302 ∨ ¬ v 120 ∨ v 4
  c1881 : ¬ v 302 ∨ ¬ v 123 ∨ v 10
  c1884 : ¬ v 303 ∨ v 95
  c1887 : ¬ v 303 ∨ ¬ v 127 ∨ v 4
  c1889 : ¬ v 303 ∨ ¬ v 129 ∨ v 8
  c1892 : ¬ v 303 ∨ ¬ v 132 ∨ v 14
  c1893 : ¬ v 304 ∨ v 102
  c1902 : v 10 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304
  c1904 : ¬ v 305 ∨ ¬ v 72
  c1912 : ¬ v 306 ∨ v 81
  c1922 : ¬ v 307 ∨ ¬ v 86
  c1938 : ¬ v 308 ∨ ¬ v 132 ∨ v 21
  c1939 : ¬ v 309 ∨ v 102
  c1948 : v 19 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309
  c1949 : ¬ v 310 ∨ v 74
  c1950 : ¬ v 310 ∨ ¬ v 73
  c1958 : ¬ v 311 ∨ v 81
  c1968 : ¬ v 312 ∨ ¬ v 87
  c1979 : ¬ v 313 ∨ ¬ v 127 ∨ v 23
  c1981 : ¬ v 313 ∨ ¬ v 129 ∨ v 25
  c1985 : ¬ v 314 ∨ v 102
  c1994 : v 26 ∨ v 310 ∨ v 311 ∨ v 312 ∨ v 313 ∨ v 314
  c1995 : ¬ v 315 ∨ v 74
  c1996 : ¬ v 315 ∨ ¬ v 75
  c2004 : ¬ v 316 ∨ v 81
  c2013 : ¬ v 317 ∨ v 88
  c2018 : ¬ v 317 ∨ ¬ v 122 ∨ v 39
  c2019 : ¬ v 317 ∨ ¬ v 123 ∨ v 40
  c2029 : ¬ v 318 ∨ ¬ v 131 ∨ v 41
  c2032 : ¬ v 319 ∨ ¬ v 103
  c2040 : v 40 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318 ∨ v 319
  c2041 : ¬ v 320 ∨ v 74
  c2042 : ¬ v 320 ∨ ¬ v 76
  c2050 : ¬ v 321 ∨ v 81
  c2059 : ¬ v 322 ∨ v 88
  c2062 : ¬ v 322 ∨ ¬ v 120 ∨ v 44
  c2065 : ¬ v 322 ∨ ¬ v 123 ∨ v 47
  c2067 : ¬ v 322 ∨ ¬ v 125 ∨ v 49
  c2070 : ¬ v 323 ∨ ¬ v 91 ∨ v 43
  c2071 : ¬ v 323 ∨ ¬ v 127 ∨ v 44
  c2072 : ¬ v 323 ∨ ¬ v 128 ∨ v 45
  c2076 : ¬ v 323 ∨ ¬ v 132 ∨ v 49
  c2078 : ¬ v 324 ∨ ¬ v 104
  c2086 : v 47 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324
  c2087 : ¬ v 82
  c2088 : v 325 ∨ v 326 ∨ v 327 ∨ v 328 ∨ v 329
  c2089 : v 330 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334
  c2090 : ¬ v 330 ∨ v 75
  c2092 : ¬ v 331 ∨ v 82
  c2094 : ¬ v 332 ∨ v 89
  c2095 : ¬ v 332 ∨ v 67
  c2096 : ¬ v 333 ∨ v 96
  c2097 : ¬ v 333 ∨ v 68
  c2098 : ¬ v 334 ∨ v 103
  c2099 : ¬ v 334 ∨ v 69
  c2100 : ¬ v 325 ∨ v 75
  c2105 : ¬ v 325 ∨ ¬ v 73 ∨ v 27
  c2106 : ¬ v 325 ∨ ¬ v 74 ∨ v 34
  c2108 : ¬ v 326 ∨ v 82
  c2116 : ¬ v 327 ∨ v 89
  c2117 : ¬ v 327 ∨ ¬ v 124

structure Input9 (v : Nat → Prop) : Prop where
  c2120 : ¬ v 327 ∨ ¬ v 86 ∨ v 20
  c2121 : ¬ v 327 ∨ ¬ v 87 ∨ v 27
  c2122 : ¬ v 327 ∨ ¬ v 88 ∨ v 34
  c2123 : ¬ v 327 ∨ ¬ v 90 ∨ v 48
  c2124 : ¬ v 328 ∨ v 96
  c2125 : ¬ v 328 ∨ ¬ v 131
  c2127 : ¬ v 328 ∨ ¬ v 92 ∨ v 12
  c2128 : ¬ v 328 ∨ ¬ v 93 ∨ v 20
  c2129 : ¬ v 328 ∨ ¬ v 94 ∨ v 27
  c2130 : ¬ v 328 ∨ ¬ v 95 ∨ v 34
  c2131 : ¬ v 328 ∨ ¬ v 97 ∨ v 48
  c2132 : ¬ v 329 ∨ v 103
  c2133 : ¬ v 329 ∨ ¬ v 138
  c2134 : ¬ v 329 ∨ ¬ v 59 ∨ v 11
  c2135 : ¬ v 329 ∨ ¬ v 99 ∨ v 12
  c2136 : ¬ v 329 ∨ ¬ v 100 ∨ v 20
  c2137 : ¬ v 329 ∨ ¬ v 101 ∨ v 27
  c2138 : ¬ v 329 ∨ ¬ v 102 ∨ v 34
  c2139 : ¬ v 329 ∨ ¬ v 104 ∨ v 48
  c2141 : ¬ v 335 ∨ ¬ v 56
  c2149 : ¬ v 336 ∨ v 82
  c2158 : ¬ v 337 ∨ v 89
  c2163 : ¬ v 337 ∨ ¬ v 122 ∨ v 7
  c2167 : ¬ v 338 ∨ v 96
  c2171 : ¬ v 338 ∨ ¬ v 128 ∨ v 5
  c2172 : ¬ v 338 ∨ ¬ v 129 ∨ v 7
  c2176 : ¬ v 339 ∨ v 103
  c2178 : ¬ v 339 ∨ ¬ v 98 ∨ v 1
  c2181 : ¬ v 339 ∨ ¬ v 136 ∨ v 7
  c2183 : ¬ v 339 ∨ ¬ v 138 ∨ v 11
  c2185 : v 11 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339
  c2187 : ¬ v 340 ∨ ¬ v 71
  c2195 : ¬ v 341 ∨ v 82
  c2204 : ¬ v 342 ∨ v 89
  c2207 : ¬ v 342 ∨ ¬ v 120 ∨ v 4
  c2213 : ¬ v 343 ∨ v 96
  c2221 : ¬ v 343 ∨ ¬ v 132 ∨ v 14
  c2222 : ¬ v 344 ∨ v 103
  c2225 : ¬ v 344 ∨ ¬ v 134 ∨ v 4
  c2231 : v 12 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344
  c2278 : ¬ v 350 ∨ v 75
  c2279 : ¬ v 350 ∨ ¬ v 73
  c2287 : ¬ v 351 ∨ v 82
  c2296 : ¬ v 352 ∨ v 89
  c2297 : ¬ v 352 ∨ ¬ v 87
  c2305 : ¬ v 353 ∨ v 96
  c2306 : ¬ v 353 ∨ ¬ v 94
  c2307 : ¬ v 353 ∨ ¬ v 91 ∨ v 22
  c2309 : ¬ v 353 ∨ ¬ v 128 ∨ v 24
  c2310 : ¬ v 353 ∨ ¬ v 129 ∨ v 25
  c2312 : ¬ v 353 ∨ ¬ v 131 ∨ v 27
  c2314 : ¬ v 354 ∨ v 103
  c2315 : ¬ v 354 ∨ ¬ v 101
  c2316 : ¬ v 354 ∨ ¬ v 98 ∨ v 22
  c2317 : ¬ v 354 ∨ ¬ v 134 ∨ v 23
  c2318 : ¬ v 354 ∨ ¬ v 135 ∨ v 24
  c2319 : ¬ v 354 ∨ ¬ v 136 ∨ v 25
  c2321 : ¬ v 354 ∨ ¬ v 138 ∨ v 27
  c2323 : v 27 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354
  c2324 : ¬ v 355 ∨ v 75
  c2325 : ¬ v 355 ∨ ¬ v 74
  c2333 : ¬ v 356 ∨ v 82
  c2342 : ¬ v 357 ∨ v 89
  c2343 : ¬ v 357 ∨ ¬ v 88
  c2346 : ¬ v 357 ∨ ¬ v 121 ∨ v 31
  c2351 : ¬ v 358 ∨ v 96
  c2352 : ¬ v 358 ∨ ¬ v 95
  c2360 : ¬ v 359 ∨ v 103
  c2361 : ¬ v 359 ∨ ¬ v 102
  c2362 : ¬ v 359 ∨ ¬ v 98 ∨ v 29
  c2366 : ¬ v 359 ∨ ¬ v 137 ∨ v 33
  c2369 : v 34 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359
  c2370 : ¬ v 360 ∨ v 75
  c2379 : ¬ v 361 ∨ v 82
  c2392 : ¬ v 362 ∨ ¬ v 121 ∨ v 45
  c2398 : ¬ v 363 ∨ ¬ v 97
  c2406 : ¬ v 364 ∨ v 103
  c2415 : v 48 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c2416 : ¬ v 83
  c2417 : v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369

structure Input10 (v : Nat → Prop) : Prop where
  c2418 : v 370 ∨ v 371 ∨ v 372 ∨ v 373 ∨ v 374
  c2419 : ¬ v 370 ∨ v 76
  c2421 : ¬ v 371 ∨ v 83
  c2423 : ¬ v 372 ∨ v 90
  c2424 : ¬ v 372 ∨ v 67
  c2425 : ¬ v 373 ∨ v 97
  c2426 : ¬ v 373 ∨ v 68
  c2427 : ¬ v 374 ∨ v 104
  c2428 : ¬ v 374 ∨ v 69
  c2435 : ¬ v 365 ∨ ¬ v 74 ∨ v 35
  c2436 : ¬ v 365 ∨ ¬ v 75 ∨ v 42
  c2437 : ¬ v 366 ∨ v 83
  c2445 : ¬ v 367 ∨ v 90
  c2446 : ¬ v 367 ∨ ¬ v 125
  c2449 : ¬ v 367 ∨ ¬ v 86 ∨ v 21
  c2453 : ¬ v 368 ∨ v 97
  c2454 : ¬ v 368 ∨ ¬ v 132
  c2457 : ¬ v 368 ∨ ¬ v 93 ∨ v 21
  c2458 : ¬ v 368 ∨ ¬ v 94 ∨ v 28
  c2459 : ¬ v 368 ∨ ¬ v 95 ∨ v 35
  c2460 : ¬ v 368 ∨ ¬ v 96 ∨ v 42
  c2461 : ¬ v 369 ∨ v 104
  c2462 : ¬ v 369 ∨ ¬ v 139
  c2464 : ¬ v 369 ∨ ¬ v 99 ∨ v 14
  c2465 : ¬ v 369 ∨ ¬ v 100 ∨ v 21
  c2466 : ¬ v 369 ∨ ¬ v 101 ∨ v 28
  c2467 : ¬ v 369 ∨ ¬ v 102 ∨ v 35
  c2468 : ¬ v 369 ∨ ¬ v 103 ∨ v 42
  c2470 : ¬ v 375 ∨ ¬ v 56
  c2478 : ¬ v 376 ∨ v 83
  c2487 : ¬ v 377 ∨ v 90
  c2488 : ¬ v 377 ∨ ¬ v 57
  c2496 : ¬ v 378 ∨ v 97
  c2501 : ¬ v 378 ∨ ¬ v 129 ∨ v 7
  c2505 : ¬ v 379 ∨ v 104
  c2507 : ¬ v 379 ∨ ¬ v 98 ∨ v 1
  c2514 : v 13 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379
  c2515 : ¬ v 380 ∨ v 76
  c2516 : ¬ v 380 ∨ ¬ v 71
  c2524 : ¬ v 381 ∨ v 83
  c2533 : ¬ v 382 ∨ v 90
  c2542 : ¬ v 383 ∨ v 97
  c2550 : ¬ v 383 ∨ ¬ v 132 ∨ v 14
  c2556 : ¬ v 384 ∨ ¬ v 136 ∨ v 8
  c2560 : v 14 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384
  c2562 : ¬ v 385 ∨ ¬ v 72
  c2570 : ¬ v 386 ∨ v 83
  c2579 : ¬ v 387 ∨ v 90
  c2580 : ¬ v 387 ∨ ¬ v 86
  c2592 : ¬ v 388 ∨ ¬ v 128 ∨ v 17
  c2595 : ¬ v 388 ∨ ¬ v 131 ∨ v 20
  c2602 : ¬ v 389 ∨ ¬ v 136 ∨ v 18
  c2605 : ¬ v 389 ∨ ¬ v 139 ∨ v 21
  c2606 : v 21 ∨ v 385 ∨ v 386 ∨ v 387 ∨ v 388 ∨ v 389
  c2607 : ¬ v 390 ∨ v 76
  c2616 : ¬ v 391 ∨ v 83
  c2625 : ¬ v 392 ∨ v 90
  c2626 : ¬ v 392 ∨ ¬ v 87
  c2631 : ¬ v 392 ∨ ¬ v 123 ∨ v 26
  c2632 : ¬ v 392 ∨ ¬ v 124 ∨ v 27
  c2633 : ¬ v 392 ∨ ¬ v 125 ∨ v 28
  c2634 : ¬ v 393 ∨ v 97
  c2635 : ¬ v 393 ∨ ¬ v 94
  c2636 : ¬ v 393 ∨ ¬ v 91 ∨ v 22
  c2639 : ¬ v 393 ∨ ¬ v 129 ∨ v 25
  c2641 : ¬ v 393 ∨ ¬ v 131 ∨ v 27
  c2642 : ¬ v 393 ∨ ¬ v 132 ∨ v 28
  c2643 : ¬ v 394 ∨ v 104
  c2644 : ¬ v 394 ∨ ¬ v 101
  c2646 : ¬ v 394 ∨ ¬ v 134 ∨ v 23
  c2647 : ¬ v 394 ∨ ¬ v 135 ∨ v 24
  c2648 : ¬ v 394 ∨ ¬ v 136 ∨ v 25
  c2652 : v 28 ∨ v 390 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394
  c2653 : ¬ v 395 ∨ v 76
  c2654 : ¬ v 395 ∨ ¬ v 74
  c2662 : ¬ v 396 ∨ v 83
  c2671 : ¬ v 397 ∨ v 90
  c2672 : ¬ v 397 ∨ ¬ v 88
  c2679 : ¬ v 397 ∨ ¬ v 125 ∨ v 35
  c2680 : ¬ v 398 ∨ v 97

structure Input11 (v : Nat → Prop) : Prop where
  c2681 : ¬ v 398 ∨ ¬ v 95
  c2686 : ¬ v 398 ∨ ¬ v 130 ∨ v 33
  c2688 : ¬ v 398 ∨ ¬ v 132 ∨ v 35
  c2689 : ¬ v 399 ∨ v 104
  c2690 : ¬ v 399 ∨ ¬ v 102
  c2691 : ¬ v 399 ∨ ¬ v 98 ∨ v 29
  c2692 : ¬ v 399 ∨ ¬ v 134 ∨ v 30
  c2695 : ¬ v 399 ∨ ¬ v 137 ∨ v 33
  c2698 : v 35 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398 ∨ v 399
  c2699 : ¬ v 400 ∨ v 76
  c2700 : ¬ v 400 ∨ ¬ v 75
  c2708 : ¬ v 401 ∨ v 83
  c2717 : ¬ v 402 ∨ v 90
  c2718 : ¬ v 402 ∨ ¬ v 89
  c2727 : ¬ v 403 ∨ ¬ v 96
  c2733 : ¬ v 403 ∨ ¬ v 131 ∨ v 41
  c2736 : ¬ v 404 ∨ ¬ v 103
  c2742 : ¬ v 404 ∨ ¬ v 138 ∨ v 41
  c2744 : v 42 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403 ∨ v 404
  c2759 : ¬ v 67 ∨ ¬ v 84
  c2760 : ¬ v 67 ∨ ¬ v 120
  c2761 : ¬ v 67 ∨ ¬ v 121
  c2762 : ¬ v 67 ∨ ¬ v 122
  c2763 : ¬ v 67 ∨ ¬ v 123
  c2764 : ¬ v 67 ∨ ¬ v 124
  c2765 : ¬ v 67 ∨ ¬ v 125
  c2766 : ¬ v 68 ∨ ¬ v 91
  c2767 : ¬ v 68 ∨ ¬ v 127
  c2768 : ¬ v 68 ∨ ¬ v 128
  c2769 : ¬ v 68 ∨ ¬ v 129
  c2770 : ¬ v 68 ∨ ¬ v 130
  c2771 : ¬ v 68 ∨ ¬ v 131
  c2772 : ¬ v 68 ∨ ¬ v 132
  c2773 : ¬ v 69 ∨ ¬ v 98
  c2774 : ¬ v 69 ∨ ¬ v 134
  c2775 : ¬ v 69 ∨ ¬ v 135
  c2776 : ¬ v 69 ∨ ¬ v 136
  c2777 : ¬ v 69 ∨ ¬ v 137
  c2778 : ¬ v 69 ∨ ¬ v 138
  c2779 : ¬ v 69 ∨ ¬ v 139
  c2780 : ¬ v 70
  c2781 : v 405 ∨ v 406 ∨ v 407 ∨ v 408 ∨ v 409
  c2782 : v 410 ∨ v 411 ∨ v 412 ∨ v 413 ∨ v 414
  c2783 : ¬ v 410 ∨ v 70
  c2785 : ¬ v 411 ∨ v 77
  c2787 : ¬ v 412 ∨ v 84
  c2788 : ¬ v 412 ∨ v 417
  c2789 : ¬ v 413 ∨ v 91
  c2790 : ¬ v 413 ∨ v 418
  c2791 : ¬ v 414 ∨ v 98
  c2792 : ¬ v 414 ∨ v 419
  c2793 : ¬ v 405 ∨ v 70
  c2801 : ¬ v 406 ∨ v 77
  c2804 : ¬ v 406 ∨ ¬ v 114 ∨ v 5
  c2805 : ¬ v 406 ∨ ¬ v 115 ∨ v 7
  c2806 : ¬ v 406 ∨ ¬ v 116 ∨ v 9
  c2807 : ¬ v 406 ∨ ¬ v 117 ∨ v 11
  c2808 : ¬ v 406 ∨ ¬ v 118 ∨ v 13
  c2809 : ¬ v 407 ∨ v 84
  c2812 : ¬ v 407 ∨ ¬ v 121 ∨ v 5
  c2814 : ¬ v 407 ∨ ¬ v 123 ∨ v 9
  c2815 : ¬ v 407 ∨ ¬ v 124 ∨ v 11
  c2816 : ¬ v 407 ∨ ¬ v 125 ∨ v 13
  c2817 : ¬ v 408 ∨ v 91
  c2820 : ¬ v 408 ∨ ¬ v 128 ∨ v 5
  c2822 : ¬ v 408 ∨ ¬ v 130 ∨ v 9
  c2823 : ¬ v 408 ∨ ¬ v 131 ∨ v 11
  c2825 : ¬ v 409 ∨ v 98
  c2827 : ¬ v 409 ∨ ¬ v 134 ∨ v 2
  c2829 : ¬ v 409 ∨ ¬ v 136 ∨ v 7
  c2830 : ¬ v 409 ∨ ¬ v 137 ∨ v 9
  c2831 : ¬ v 409 ∨ ¬ v 138 ∨ v 11
  c2832 : ¬ v 409 ∨ ¬ v 139 ∨ v 13
  c2833 : ¬ v 420 ∨ v 70
  c2842 : ¬ v 421 ∨ v 77
  c2851 : ¬ v 422 ∨ v 84
  c2854 : ¬ v 422 ∨ ¬ v 85 ∨ v 4
  c2860 : ¬ v 423 ∨ v 91
  c2867 : ¬ v 423 ∨ ¬ v 96 ∨ v 37
  c2869 : ¬ v 424 ∨ v 98

structure Input12 (v : Nat → Prop) : Prop where
  c2878 : v 2 ∨ v 420 ∨ v 421 ∨ v 422 ∨ v 423 ∨ v 424
  c2879 : ¬ v 425 ∨ v 70
  c2888 : ¬ v 426 ∨ v 77
  c2889 : ¬ v 426 ∨ ¬ v 114
  c2897 : ¬ v 427 ∨ v 84
  c2898 : ¬ v 427 ∨ ¬ v 121
  c2901 : ¬ v 427 ∨ ¬ v 86 ∨ v 17
  c2906 : ¬ v 428 ∨ v 91
  c2907 : ¬ v 428 ∨ ¬ v 128
  c2910 : ¬ v 428 ∨ ¬ v 93 ∨ v 17
  c2911 : ¬ v 428 ∨ ¬ v 94 ∨ v 24
  c2912 : ¬ v 428 ∨ ¬ v 95 ∨ v 31
  c2913 : ¬ v 428 ∨ ¬ v 96 ∨ v 38
  c2915 : ¬ v 429 ∨ v 98
  c2916 : ¬ v 429 ∨ ¬ v 135
  c2921 : ¬ v 429 ∨ ¬ v 102 ∨ v 31
  c2922 : ¬ v 429 ∨ ¬ v 103 ∨ v 38
  c2923 : ¬ v 429 ∨ ¬ v 104 ∨ v 45
  c2924 : v 5 ∨ v 425 ∨ v 426 ∨ v 427 ∨ v 428 ∨ v 429
  c2925 : ¬ v 430 ∨ v 70
  c2934 : ¬ v 431 ∨ v 77
  c2935 : ¬ v 431 ∨ ¬ v 115
  c2943 : ¬ v 432 ∨ v 84
  c2944 : ¬ v 432 ∨ ¬ v 122
  c2948 : ¬ v 432 ∨ ¬ v 87 ∨ v 25
  c2952 : ¬ v 433 ∨ v 91
  c2953 : ¬ v 433 ∨ ¬ v 129
  c2957 : ¬ v 433 ∨ ¬ v 94 ∨ v 25
  c2958 : ¬ v 433 ∨ ¬ v 95 ∨ v 32
  c2959 : ¬ v 433 ∨ ¬ v 96 ∨ v 39
  c2960 : ¬ v 433 ∨ ¬ v 97 ∨ v 46
  c2961 : ¬ v 434 ∨ v 98
  c2962 : ¬ v 434 ∨ ¬ v 136
  c2966 : ¬ v 434 ∨ ¬ v 101 ∨ v 25
  c2967 : ¬ v 434 ∨ ¬ v 102 ∨ v 32
  c2968 : ¬ v 434 ∨ ¬ v 103 ∨ v 39
  c2969 : ¬ v 434 ∨ ¬ v 104 ∨ v 46
  c2970 : v 7 ∨ v 430 ∨ v 431 ∨ v 432 ∨ v 433 ∨ v 434
  c2971 : ¬ v 435 ∨ v 70
  c2980 : ¬ v 436 ∨ v 77
  c2981 : ¬ v 436 ∨ ¬ v 116
  c2989 : ¬ v 437 ∨ v 84
  c2990 : ¬ v 437 ∨ ¬ v 123
  c2994 : ¬ v 437 ∨ ¬ v 87 ∨ v 26
  c2995 : ¬ v 437 ∨ ¬ v 88 ∨ v 33
  c2998 : ¬ v 438 ∨ v 91
  c2999 : ¬ v 438 ∨ ¬ v 130
  c3002 : ¬ v 438 ∨ ¬ v 93 ∨ v 19
  c3003 : ¬ v 438 ∨ ¬ v 94 ∨ v 26
  c3004 : ¬ v 438 ∨ ¬ v 95 ∨ v 33
  c3005 : ¬ v 438 ∨ ¬ v 96 ∨ v 40
  c3006 : ¬ v 438 ∨ ¬ v 97 ∨ v 47
  c3007 : ¬ v 439 ∨ v 98
  c3008 : ¬ v 439 ∨ ¬ v 137
  c3013 : ¬ v 439 ∨ ¬ v 102 ∨ v 33
  c3014 : ¬ v 439 ∨ ¬ v 103 ∨ v 40
  c3015 : ¬ v 439 ∨ ¬ v 104 ∨ v 47
  c3016 : v 9 ∨ v 435 ∨ v 436 ∨ v 437 ∨ v 438 ∨ v 439
  c3017 : ¬ v 440 ∨ v 70
  c3026 : ¬ v 441 ∨ v 77
  c3027 : ¬ v 441 ∨ ¬ v 117
  c3035 : ¬ v 442 ∨ v 84
  c3036 : ¬ v 442 ∨ ¬ v 124
  c3039 : ¬ v 442 ∨ ¬ v 86 ∨ v 20
  c3040 : ¬ v 442 ∨ ¬ v 87 ∨ v 27
  c3042 : ¬ v 442 ∨ ¬ v 89 ∨ v 41
  c3044 : ¬ v 443 ∨ v 91
  c3045 : ¬ v 443 ∨ ¬ v 131
  c3049 : ¬ v 443 ∨ ¬ v 94 ∨ v 27
  c3050 : ¬ v 443 ∨ ¬ v 95 ∨ v 34
  c3051 : ¬ v 443 ∨ ¬ v 96 ∨ v 41
  c3052 : ¬ v 443 ∨ ¬ v 97 ∨ v 48
  c3053 : ¬ v 444 ∨ v 98
  c3054 : ¬ v 444 ∨ ¬ v 138
  c3058 : ¬ v 444 ∨ ¬ v 101 ∨ v 27
  c3060 : ¬ v 444 ∨ ¬ v 103 ∨ v 41
  c3062 : v 11 ∨ v 440 ∨ v 441 ∨ v 442 ∨ v 443 ∨ v 444
  c3063 : ¬ v 445 ∨ v 70
  c3072 : ¬ v 446 ∨ v 77
  c3073 : ¬ v 446 ∨ ¬ v 118

structure Input13 (v : Nat → Prop) : Prop where
  c3081 : ¬ v 447 ∨ v 84
  c3082 : ¬ v 447 ∨ ¬ v 125
  c3084 : ¬ v 447 ∨ ¬ v 85 ∨ v 14
  c3085 : ¬ v 447 ∨ ¬ v 86 ∨ v 21
  c3086 : ¬ v 447 ∨ ¬ v 87 ∨ v 28
  c3087 : ¬ v 447 ∨ ¬ v 88 ∨ v 35
  c3090 : ¬ v 448 ∨ v 91
  c3091 : ¬ v 448 ∨ ¬ v 132
  c3094 : ¬ v 448 ∨ ¬ v 93 ∨ v 21
  c3095 : ¬ v 448 ∨ ¬ v 94 ∨ v 28
  c3096 : ¬ v 448 ∨ ¬ v 95 ∨ v 35
  c3098 : ¬ v 448 ∨ ¬ v 97 ∨ v 49
  c3099 : ¬ v 449 ∨ v 98
  c3100 : ¬ v 449 ∨ ¬ v 139
  c3107 : ¬ v 449 ∨ ¬ v 104 ∨ v 49
  c3108 : v 13 ∨ v 445 ∨ v 446 ∨ v 447 ∨ v 448 ∨ v 449
  c3109 : ¬ v 106
  c3110 : v 450 ∨ v 451 ∨ v 452 ∨ v 453 ∨ v 454
  c3111 : v 455 ∨ v 456 ∨ v 457 ∨ v 458 ∨ v 459
  c3112 : ¬ v 455 ∨ v 106
  c3114 : ¬ v 456 ∨ v 113
  c3116 : ¬ v 457 ∨ v 120
  c3117 : ¬ v 457 ∨ v 417
  c3118 : ¬ v 458 ∨ v 127
  c3119 : ¬ v 458 ∨ v 418
  c3120 : ¬ v 459 ∨ v 134
  c3121 : ¬ v 459 ∨ v 419
  c3122 : ¬ v 450 ∨ v 106
  c3130 : ¬ v 451 ∨ v 113
  c3132 : ¬ v 451 ∨ ¬ v 77 ∨ v 3
  c3133 : ¬ v 451 ∨ ¬ v 114 ∨ v 6
  c3134 : ¬ v 451 ∨ ¬ v 115 ∨ v 8
  c3135 : ¬ v 451 ∨ ¬ v 116 ∨ v 10
  c3136 : ¬ v 451 ∨ ¬ v 117 ∨ v 12
  c3137 : ¬ v 451 ∨ ¬ v 118 ∨ v 14
  c3138 : ¬ v 452 ∨ v 120
  c3139 : ¬ v 452 ∨ ¬ v 85
  c3142 : ¬ v 452 ∨ ¬ v 122 ∨ v 8
  c3143 : ¬ v 452 ∨ ¬ v 123 ∨ v 10
  c3144 : ¬ v 452 ∨ ¬ v 124 ∨ v 12
  c3145 : ¬ v 452 ∨ ¬ v 125 ∨ v 14
  c3146 : ¬ v 453 ∨ v 127
  c3147 : ¬ v 453 ∨ ¬ v 92
  c3149 : ¬ v 453 ∨ ¬ v 128 ∨ v 6
  c3150 : ¬ v 453 ∨ ¬ v 129 ∨ v 8
  c3151 : ¬ v 453 ∨ ¬ v 130 ∨ v 10
  c3152 : ¬ v 453 ∨ ¬ v 131 ∨ v 12
  c3153 : ¬ v 453 ∨ ¬ v 132 ∨ v 14
  c3154 : ¬ v 454 ∨ v 134
  c3157 : ¬ v 454 ∨ ¬ v 135 ∨ v 6
  c3158 : ¬ v 454 ∨ ¬ v 136 ∨ v 8
  c3159 : ¬ v 454 ∨ ¬ v 137 ∨ v 10
  c3160 : ¬ v 454 ∨ ¬ v 138 ∨ v 12
  c3161 : ¬ v 454 ∨ ¬ v 139 ∨ v 14
  c3162 : ¬ v 460 ∨ v 106
  c3171 : ¬ v 461 ∨ v 113
  c3172 : ¬ v 461 ∨ ¬ v 77
  c3180 : ¬ v 462 ∨ v 120
  c3181 : ¬ v 462 ∨ ¬ v 84
  c3183 : ¬ v 462 ∨ ¬ v 85 ∨ v 3
  c3189 : ¬ v 463 ∨ v 127
  c3194 : ¬ v 463 ∨ ¬ v 94 ∨ v 22
  c3198 : ¬ v 464 ∨ v 134
  c3199 : ¬ v 464 ∨ ¬ v 98
  c3205 : ¬ v 464 ∨ ¬ v 103 ∨ v 36
  c3206 : ¬ v 464 ∨ ¬ v 104 ∨ v 43
  c3207 : v 3 ∨ v 460 ∨ v 461 ∨ v 462 ∨ v 463 ∨ v 464
  c3208 : ¬ v 465 ∨ v 106
  c3217 : ¬ v 466 ∨ v 113
  c3218 : ¬ v 466 ∨ ¬ v 114
  c3226 : ¬ v 467 ∨ v 120
  c3227 : ¬ v 467 ∨ ¬ v 121
  c3230 : ¬ v 467 ∨ ¬ v 86 ∨ v 17
  c3235 : ¬ v 468 ∨ v 127
  c3236 : ¬ v 468 ∨ ¬ v 128
  c3239 : ¬ v 468 ∨ ¬ v 93 ∨ v 17
  c3240 : ¬ v 468 ∨ ¬ v 94 ∨ v 24
  c3242 : ¬ v 468 ∨ ¬ v 96 ∨ v 38
  c3244 : ¬ v 469 ∨ v 134
  c3245 : ¬ v 469 ∨ ¬ v 135

structure Input14 (v : Nat → Prop) : Prop where
  c3248 : ¬ v 469 ∨ ¬ v 100 ∨ v 17
  c3249 : ¬ v 469 ∨ ¬ v 101 ∨ v 24
  c3250 : ¬ v 469 ∨ ¬ v 102 ∨ v 31
  c3251 : ¬ v 469 ∨ ¬ v 103 ∨ v 38
  c3252 : ¬ v 469 ∨ ¬ v 104 ∨ v 45
  c3253 : v 6 ∨ v 465 ∨ v 466 ∨ v 467 ∨ v 468 ∨ v 469
  c3254 : ¬ v 470 ∨ v 106
  c3263 : ¬ v 471 ∨ v 113
  c3264 : ¬ v 471 ∨ ¬ v 115
  c3272 : ¬ v 472 ∨ v 120
  c3273 : ¬ v 472 ∨ ¬ v 122
  c3275 : ¬ v 472 ∨ ¬ v 85 ∨ v 8
  c3277 : ¬ v 472 ∨ ¬ v 87 ∨ v 25
  c3281 : ¬ v 473 ∨ v 127
  c3282 : ¬ v 473 ∨ ¬ v 129
  c3286 : ¬ v 473 ∨ ¬ v 94 ∨ v 25
  c3287 : ¬ v 473 ∨ ¬ v 95 ∨ v 32
  c3288 : ¬ v 473 ∨ ¬ v 96 ∨ v 39
  c3289 : ¬ v 473 ∨ ¬ v 97 ∨ v 46
  c3290 : ¬ v 474 ∨ v 134
  c3291 : ¬ v 474 ∨ ¬ v 136
  c3294 : ¬ v 474 ∨ ¬ v 100 ∨ v 18
  c3297 : ¬ v 474 ∨ ¬ v 103 ∨ v 39
  c3298 : ¬ v 474 ∨ ¬ v 104 ∨ v 46
  c3299 : v 8 ∨ v 470 ∨ v 471 ∨ v 472 ∨ v 473 ∨ v 474
  c3300 : ¬ v 475 ∨ v 106
  c3309 : ¬ v 476 ∨ v 113
  c3310 : ¬ v 476 ∨ ¬ v 116
  c3318 : ¬ v 477 ∨ v 120
  c3319 : ¬ v 477 ∨ ¬ v 123
  c3324 : ¬ v 477 ∨ ¬ v 88 ∨ v 33
  c3327 : ¬ v 478 ∨ v 127
  c3328 : ¬ v 478 ∨ ¬ v 130
  c3333 : ¬ v 478 ∨ ¬ v 95 ∨ v 33
  c3334 : ¬ v 478 ∨ ¬ v 96 ∨ v 40
  c3335 : ¬ v 478 ∨ ¬ v 97 ∨ v 47
  c3336 : ¬ v 479 ∨ v 134
  c3337 : ¬ v 479 ∨ ¬ v 137
  c3342 : ¬ v 479 ∨ ¬ v 102 ∨ v 33
  c3343 : ¬ v 479 ∨ ¬ v 103 ∨ v 40
  c3344 : ¬ v 479 ∨ ¬ v 104 ∨ v 47
  c3345 : v 10 ∨ v 475 ∨ v 476 ∨ v 477 ∨ v 478 ∨ v 479
  c3346 : ¬ v 480 ∨ v 106
  c3355 : ¬ v 481 ∨ v 113
  c3356 : ¬ v 481 ∨ ¬ v 117
  c3364 : ¬ v 482 ∨ v 120
  c3365 : ¬ v 482 ∨ ¬ v 124
  c3368 : ¬ v 482 ∨ ¬ v 86 ∨ v 20
  c3369 : ¬ v 482 ∨ ¬ v 87 ∨ v 27
  c3370 : ¬ v 482 ∨ ¬ v 88 ∨ v 34
  c3371 : ¬ v 482 ∨ ¬ v 89 ∨ v 41
  c3373 : ¬ v 483 ∨ v 127
  c3374 : ¬ v 483 ∨ ¬ v 131
  c3378 : ¬ v 483 ∨ ¬ v 94 ∨ v 27
  c3379 : ¬ v 483 ∨ ¬ v 95 ∨ v 34
  c3380 : ¬ v 483 ∨ ¬ v 96 ∨ v 41
  c3381 : ¬ v 483 ∨ ¬ v 97 ∨ v 48
  c3382 : ¬ v 484 ∨ v 134
  c3383 : ¬ v 484 ∨ ¬ v 138
  c3389 : ¬ v 484 ∨ ¬ v 103 ∨ v 41
  c3390 : ¬ v 484 ∨ ¬ v 104 ∨ v 48
  c3391 : v 12 ∨ v 480 ∨ v 481 ∨ v 482 ∨ v 483 ∨ v 484
  c3392 : ¬ v 485 ∨ v 106
  c3401 : ¬ v 486 ∨ v 113
  c3402 : ¬ v 486 ∨ ¬ v 118
  c3410 : ¬ v 487 ∨ v 120
  c3411 : ¬ v 487 ∨ ¬ v 125
  c3413 : ¬ v 487 ∨ ¬ v 85 ∨ v 14
  c3414 : ¬ v 487 ∨ ¬ v 86 ∨ v 21
  c3415 : ¬ v 487 ∨ ¬ v 87 ∨ v 28
  c3416 : ¬ v 487 ∨ ¬ v 88 ∨ v 35
  c3419 : ¬ v 488 ∨ v 127
  c3420 : ¬ v 488 ∨ ¬ v 132
  c3423 : ¬ v 488 ∨ ¬ v 93 ∨ v 21
  c3424 : ¬ v 488 ∨ ¬ v 94 ∨ v 28
  c3425 : ¬ v 488 ∨ ¬ v 95 ∨ v 35
  c3428 : ¬ v 489 ∨ v 134
  c3429 : ¬ v 489 ∨ ¬ v 139
  c3436 : ¬ v 489 ∨ ¬ v 104 ∨ v 49
  c3437 : v 14 ∨ v 485 ∨ v 486 ∨ v 487 ∨ v 488 ∨ v 489

structure Input15 (v : Nat → Prop) : Prop where
  c3438 : ¬ v 107
  c3439 : v 490 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494
  c3440 : v 495 ∨ v 496 ∨ v 497 ∨ v 498 ∨ v 499
  c3441 : ¬ v 495 ∨ v 107
  c3443 : ¬ v 496 ∨ v 114
  c3445 : ¬ v 497 ∨ v 121
  c3446 : ¬ v 497 ∨ v 417
  c3447 : ¬ v 498 ∨ v 128
  c3448 : ¬ v 498 ∨ v 418
  c3449 : ¬ v 499 ∨ v 135
  c3450 : ¬ v 499 ∨ v 419
  c3451 : ¬ v 490 ∨ v 107
  c3459 : ¬ v 491 ∨ v 114
  c3461 : ¬ v 491 ∨ ¬ v 77 ∨ v 15
  c3462 : ¬ v 491 ∨ ¬ v 113 ∨ v 16
  c3463 : ¬ v 491 ∨ ¬ v 115 ∨ v 18
  c3464 : ¬ v 491 ∨ ¬ v 116 ∨ v 19
  c3465 : ¬ v 491 ∨ ¬ v 117 ∨ v 20
  c3466 : ¬ v 491 ∨ ¬ v 118 ∨ v 21
  c3467 : ¬ v 492 ∨ v 121
  c3468 : ¬ v 492 ∨ ¬ v 86
  c3469 : ¬ v 492 ∨ ¬ v 84 ∨ v 15
  c3472 : ¬ v 492 ∨ ¬ v 123 ∨ v 19
  c3473 : ¬ v 492 ∨ ¬ v 124 ∨ v 20
  c3474 : ¬ v 492 ∨ ¬ v 125 ∨ v 21
  c3475 : ¬ v 493 ∨ v 128
  c3476 : ¬ v 493 ∨ ¬ v 93
  c3477 : ¬ v 493 ∨ ¬ v 91 ∨ v 15
  c3478 : ¬ v 493 ∨ ¬ v 127 ∨ v 16
  c3479 : ¬ v 493 ∨ ¬ v 129 ∨ v 18
  c3480 : ¬ v 493 ∨ ¬ v 130 ∨ v 19
  c3481 : ¬ v 493 ∨ ¬ v 131 ∨ v 20
  c3482 : ¬ v 493 ∨ ¬ v 132 ∨ v 21
  c3483 : ¬ v 494 ∨ v 135
  c3484 : ¬ v 494 ∨ ¬ v 100
  c3485 : ¬ v 494 ∨ ¬ v 98 ∨ v 15
  c3488 : ¬ v 494 ∨ ¬ v 137 ∨ v 19
  c3489 : ¬ v 494 ∨ ¬ v 138 ∨ v 20
  c3490 : ¬ v 494 ∨ ¬ v 139 ∨ v 21
  c3491 : ¬ v 500 ∨ v 107
  c3500 : ¬ v 501 ∨ v 114
  c3501 : ¬ v 501 ∨ ¬ v 77
  c3509 : ¬ v 502 ∨ v 121
  c3510 : ¬ v 502 ∨ ¬ v 84
  c3512 : ¬ v 502 ∨ ¬ v 85 ∨ v 3
  c3513 : ¬ v 502 ∨ ¬ v 86 ∨ v 15
  c3514 : ¬ v 502 ∨ ¬ v 87 ∨ v 22
  c3518 : ¬ v 503 ∨ v 128
  c3519 : ¬ v 503 ∨ ¬ v 91
  c3523 : ¬ v 503 ∨ ¬ v 94 ∨ v 22
  c3524 : ¬ v 503 ∨ ¬ v 95 ∨ v 29
  c3525 : ¬ v 503 ∨ ¬ v 96 ∨ v 36
  c3526 : ¬ v 503 ∨ ¬ v 97 ∨ v 43
  c3527 : ¬ v 504 ∨ v 135
  c3528 : ¬ v 504 ∨ ¬ v 98
  c3531 : ¬ v 504 ∨ ¬ v 100 ∨ v 15
  c3534 : ¬ v 504 ∨ ¬ v 103 ∨ v 36
  c3535 : ¬ v 504 ∨ ¬ v 104 ∨ v 43
  c3536 : v 15 ∨ v 500 ∨ v 501 ∨ v 502 ∨ v 503 ∨ v 504
  c3537 : ¬ v 505 ∨ v 107
  c3546 : ¬ v 506 ∨ v 114
  c3547 : ¬ v 506 ∨ ¬ v 113
  c3555 : ¬ v 507 ∨ v 121
  c3556 : ¬ v 507 ∨ ¬ v 120
  c3559 : ¬ v 507 ∨ ¬ v 86 ∨ v 16
  c3564 : ¬ v 508 ∨ v 128
  c3565 : ¬ v 508 ∨ ¬ v 127
  c3568 : ¬ v 508 ∨ ¬ v 93 ∨ v 16
  c3569 : ¬ v 508 ∨ ¬ v 94 ∨ v 23
  c3570 : ¬ v 508 ∨ ¬ v 95 ∨ v 30
  c3571 : ¬ v 508 ∨ ¬ v 96 ∨ v 37
  c3573 : ¬ v 509 ∨ v 135
  c3574 : ¬ v 509 ∨ ¬ v 134
  c3578 : ¬ v 509 ∨ ¬ v 101 ∨ v 23
  c3580 : ¬ v 509 ∨ ¬ v 103 ∨ v 37
  c3581 : ¬ v 509 ∨ ¬ v 104 ∨ v 44
  c3582 : v 16 ∨ v 505 ∨ v 506 ∨ v 507 ∨ v 508 ∨ v 509
  c3583 : ¬ v 510 ∨ v 107
  c3592 : ¬ v 511 ∨ v 114
  c3593 : ¬ v 511 ∨ ¬ v 115

structure Input16 (v : Nat → Prop) : Prop where
  c3601 : ¬ v 512 ∨ v 121
  c3602 : ¬ v 512 ∨ ¬ v 122
  c3606 : ¬ v 512 ∨ ¬ v 87 ∨ v 25
  c3610 : ¬ v 513 ∨ v 128
  c3611 : ¬ v 513 ∨ ¬ v 129
  c3615 : ¬ v 513 ∨ ¬ v 94 ∨ v 25
  c3619 : ¬ v 514 ∨ v 135
  c3620 : ¬ v 514 ∨ ¬ v 136
  c3623 : ¬ v 514 ∨ ¬ v 100 ∨ v 18
  c3626 : ¬ v 514 ∨ ¬ v 103 ∨ v 39
  c3627 : ¬ v 514 ∨ ¬ v 104 ∨ v 46
  c3628 : v 18 ∨ v 510 ∨ v 511 ∨ v 512 ∨ v 513 ∨ v 514
  c3629 : ¬ v 515 ∨ v 107
  c3638 : ¬ v 516 ∨ v 114
  c3639 : ¬ v 516 ∨ ¬ v 116
  c3647 : ¬ v 517 ∨ v 121
  c3648 : ¬ v 517 ∨ ¬ v 123
  c3656 : ¬ v 518 ∨ v 128
  c3662 : ¬ v 518 ∨ ¬ v 95 ∨ v 33
  c3665 : ¬ v 519 ∨ v 135
  c3666 : ¬ v 519 ∨ ¬ v 137
  c3671 : ¬ v 519 ∨ ¬ v 102 ∨ v 33
  c3672 : ¬ v 519 ∨ ¬ v 103 ∨ v 40
  c3673 : ¬ v 519 ∨ ¬ v 104 ∨ v 47
  c3674 : v 19 ∨ v 515 ∨ v 516 ∨ v 517 ∨ v 518 ∨ v 519
  c3675 : ¬ v 520 ∨ v 107
  c3684 : ¬ v 521 ∨ v 114
  c3685 : ¬ v 521 ∨ ¬ v 117
  c3693 : ¬ v 522 ∨ v 121
  c3694 : ¬ v 522 ∨ ¬ v 124
  c3697 : ¬ v 522 ∨ ¬ v 86 ∨ v 20
  c3698 : ¬ v 522 ∨ ¬ v 87 ∨ v 27
  c3702 : ¬ v 523 ∨ v 128
  c3703 : ¬ v 523 ∨ ¬ v 131
  c3707 : ¬ v 523 ∨ ¬ v 94 ∨ v 27
  c3709 : ¬ v 523 ∨ ¬ v 96 ∨ v 41
  c3711 : ¬ v 524 ∨ v 135
  c3712 : ¬ v 524 ∨ ¬ v 138
  c3718 : ¬ v 524 ∨ ¬ v 103 ∨ v 41
  c3720 : v 20 ∨ v 520 ∨ v 521 ∨ v 522 ∨ v 523 ∨ v 524
  c3721 : ¬ v 525 ∨ v 107
  c3730 : ¬ v 526 ∨ v 114
  c3731 : ¬ v 526 ∨ ¬ v 118
  c3739 : ¬ v 527 ∨ v 121
  c3740 : ¬ v 527 ∨ ¬ v 125
  c3743 : ¬ v 527 ∨ ¬ v 86 ∨ v 21
  c3745 : ¬ v 527 ∨ ¬ v 88 ∨ v 35
  c3748 : ¬ v 528 ∨ v 128
  c3749 : ¬ v 528 ∨ ¬ v 132
  c3752 : ¬ v 528 ∨ ¬ v 93 ∨ v 21
  c3753 : ¬ v 528 ∨ ¬ v 94 ∨ v 28
  c3754 : ¬ v 528 ∨ ¬ v 95 ∨ v 35
  c3756 : ¬ v 528 ∨ ¬ v 97 ∨ v 49
  c3757 : ¬ v 529 ∨ v 135
  c3758 : ¬ v 529 ∨ ¬ v 139
  c3761 : ¬ v 529 ∨ ¬ v 100 ∨ v 21
  c3765 : ¬ v 529 ∨ ¬ v 104 ∨ v 49
  c3766 : v 21 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 528 ∨ v 529
  c3767 : ¬ v 108
  c3768 : v 530 ∨ v 531 ∨ v 532 ∨ v 533 ∨ v 534
  c3769 : v 535 ∨ v 536 ∨ v 537 ∨ v 538 ∨ v 539
  c3770 : ¬ v 535 ∨ v 108
  c3772 : ¬ v 536 ∨ v 115
  c3774 : ¬ v 537 ∨ v 122
  c3775 : ¬ v 537 ∨ v 417
  c3776 : ¬ v 538 ∨ v 129
  c3777 : ¬ v 538 ∨ v 418
  c3778 : ¬ v 539 ∨ v 136
  c3779 : ¬ v 539 ∨ v 419
  c3780 : ¬ v 530 ∨ v 108
  c3788 : ¬ v 531 ∨ v 115
  c3790 : ¬ v 531 ∨ ¬ v 77 ∨ v 22
  c3791 : ¬ v 531 ∨ ¬ v 113 ∨ v 23
  c3792 : ¬ v 531 ∨ ¬ v 114 ∨ v 24
  c3793 : ¬ v 531 ∨ ¬ v 116 ∨ v 26
  c3794 : ¬ v 531 ∨ ¬ v 117 ∨ v 27
  c3795 : ¬ v 531 ∨ ¬ v 118 ∨ v 28
  c3796 : ¬ v 532 ∨ v 122
  c3797 : ¬ v 532 ∨ ¬ v 87
  c3798 : ¬ v 532 ∨ ¬ v 84 ∨ v 22

structure Input17 (v : Nat → Prop) : Prop where
  c3799 : ¬ v 532 ∨ ¬ v 120 ∨ v 23
  c3800 : ¬ v 532 ∨ ¬ v 121 ∨ v 24
  c3802 : ¬ v 532 ∨ ¬ v 124 ∨ v 27
  c3803 : ¬ v 532 ∨ ¬ v 125 ∨ v 28
  c3804 : ¬ v 533 ∨ v 129
  c3805 : ¬ v 533 ∨ ¬ v 94
  c3806 : ¬ v 533 ∨ ¬ v 91 ∨ v 22
  c3807 : ¬ v 533 ∨ ¬ v 127 ∨ v 23
  c3808 : ¬ v 533 ∨ ¬ v 128 ∨ v 24
  c3810 : ¬ v 533 ∨ ¬ v 131 ∨ v 27
  c3811 : ¬ v 533 ∨ ¬ v 132 ∨ v 28
  c3812 : ¬ v 534 ∨ v 136
  c3813 : ¬ v 534 ∨ ¬ v 101
  c3814 : ¬ v 534 ∨ ¬ v 98 ∨ v 22
  c3815 : ¬ v 534 ∨ ¬ v 134 ∨ v 23
  c3816 : ¬ v 534 ∨ ¬ v 135 ∨ v 24
  c3817 : ¬ v 534 ∨ ¬ v 137 ∨ v 26
  c3818 : ¬ v 534 ∨ ¬ v 138 ∨ v 27
  c3819 : ¬ v 534 ∨ ¬ v 139 ∨ v 28
  c3820 : ¬ v 540 ∨ v 108
  c3829 : ¬ v 541 ∨ v 115
  c3830 : ¬ v 541 ∨ ¬ v 77
  c3838 : ¬ v 542 ∨ v 122
  c3839 : ¬ v 542 ∨ ¬ v 84
  c3840 : ¬ v 542 ∨ ¬ v 57 ∨ v 1
  c3841 : ¬ v 542 ∨ ¬ v 85 ∨ v 3
  c3842 : ¬ v 542 ∨ ¬ v 86 ∨ v 15
  c3843 : ¬ v 542 ∨ ¬ v 87 ∨ v 22
  c3847 : ¬ v 543 ∨ v 129
  c3848 : ¬ v 543 ∨ ¬ v 91
  c3852 : ¬ v 543 ∨ ¬ v 94 ∨ v 22
  c3853 : ¬ v 543 ∨ ¬ v 95 ∨ v 29
  c3854 : ¬ v 543 ∨ ¬ v 96 ∨ v 36
  c3856 : ¬ v 544 ∨ v 136
  c3857 : ¬ v 544 ∨ ¬ v 98
  c3860 : ¬ v 544 ∨ ¬ v 100 ∨ v 15
  c3861 : ¬ v 544 ∨ ¬ v 101 ∨ v 22
  c3862 : ¬ v 544 ∨ ¬ v 102 ∨ v 29
  c3863 : ¬ v 544 ∨ ¬ v 103 ∨ v 36
  c3864 : ¬ v 544 ∨ ¬ v 104 ∨ v 43
  c3865 : v 22 ∨ v 540 ∨ v 541 ∨ v 542 ∨ v 543 ∨ v 544
  c3866 : ¬ v 545 ∨ v 108
  c3875 : ¬ v 546 ∨ v 115
  c3876 : ¬ v 546 ∨ ¬ v 113
  c3884 : ¬ v 547 ∨ v 122
  c3885 : ¬ v 547 ∨ ¬ v 120
  c3887 : ¬ v 547 ∨ ¬ v 85 ∨ v 4
  c3888 : ¬ v 547 ∨ ¬ v 86 ∨ v 16
  c3889 : ¬ v 547 ∨ ¬ v 87 ∨ v 23
  c3893 : ¬ v 548 ∨ v 129
  c3894 : ¬ v 548 ∨ ¬ v 127
  c3898 : ¬ v 548 ∨ ¬ v 94 ∨ v 23
  c3900 : ¬ v 548 ∨ ¬ v 96 ∨ v 37
  c3902 : ¬ v 549 ∨ v 136
  c3903 : ¬ v 549 ∨ ¬ v 134
  c3906 : ¬ v 549 ∨ ¬ v 100 ∨ v 16
  c3907 : ¬ v 549 ∨ ¬ v 101 ∨ v 23
  c3909 : ¬ v 549 ∨ ¬ v 103 ∨ v 37
  c3910 : ¬ v 549 ∨ ¬ v 104 ∨ v 44
  c3911 : v 23 ∨ v 545 ∨ v 546 ∨ v 547 ∨ v 548 ∨ v 549
  c3912 : ¬ v 550 ∨ v 108
  c3921 : ¬ v 551 ∨ v 115
  c3922 : ¬ v 551 ∨ ¬ v 114
  c3930 : ¬ v 552 ∨ v 122
  c3934 : ¬ v 552 ∨ ¬ v 86 ∨ v 17
  c3935 : ¬ v 552 ∨ ¬ v 87 ∨ v 24
  c3939 : ¬ v 553 ∨ v 129
  c3940 : ¬ v 553 ∨ ¬ v 128
  c3944 : ¬ v 553 ∨ ¬ v 94 ∨ v 24
  c3947 : ¬ v 553 ∨ ¬ v 97 ∨ v 45
  c3948 : ¬ v 554 ∨ v 136
  c3949 : ¬ v 554 ∨ ¬ v 135
  c3952 : ¬ v 554 ∨ ¬ v 100 ∨ v 17
  c3954 : ¬ v 554 ∨ ¬ v 102 ∨ v 31
  c3955 : ¬ v 554 ∨ ¬ v 103 ∨ v 38
  c3956 : ¬ v 554 ∨ ¬ v 104 ∨ v 45
  c3957 : v 24 ∨ v 550 ∨ v 551 ∨ v 552 ∨ v 553 ∨ v 554
  c3958 : ¬ v 555 ∨ v 108
  c3968 : ¬ v 556 ∨ ¬ v 116
  c3976 : ¬ v 557 ∨ v 122

structure Input18 (v : Nat → Prop) : Prop where
  c3977 : ¬ v 557 ∨ ¬ v 123
  c3985 : ¬ v 558 ∨ v 129
  c3991 : ¬ v 558 ∨ ¬ v 95 ∨ v 33
  c3994 : ¬ v 559 ∨ v 136
  c3995 : ¬ v 559 ∨ ¬ v 137
  c3999 : ¬ v 559 ∨ ¬ v 101 ∨ v 26
  c4000 : ¬ v 559 ∨ ¬ v 102 ∨ v 33
  c4002 : ¬ v 559 ∨ ¬ v 104 ∨ v 47
  c4003 : v 26 ∨ v 555 ∨ v 556 ∨ v 557 ∨ v 558 ∨ v 559
  c4004 : ¬ v 560 ∨ v 108
  c4013 : ¬ v 561 ∨ v 115
  c4014 : ¬ v 561 ∨ ¬ v 117
  c4022 : ¬ v 562 ∨ v 122
  c4023 : ¬ v 562 ∨ ¬ v 124
  c4031 : ¬ v 563 ∨ v 129
  c4032 : ¬ v 563 ∨ ¬ v 131
  c4036 : ¬ v 563 ∨ ¬ v 94 ∨ v 27
  c4038 : ¬ v 563 ∨ ¬ v 96 ∨ v 41
  c4040 : ¬ v 564 ∨ v 136
  c4041 : ¬ v 564 ∨ ¬ v 138
  c4045 : ¬ v 564 ∨ ¬ v 101 ∨ v 27
  c4047 : ¬ v 564 ∨ ¬ v 103 ∨ v 41
  c4048 : ¬ v 564 ∨ ¬ v 104 ∨ v 48
  c4049 : v 27 ∨ v 560 ∨ v 561 ∨ v 562 ∨ v 563 ∨ v 564
  c4050 : ¬ v 565 ∨ v 108
  c4059 : ¬ v 566 ∨ v 115
  c4060 : ¬ v 566 ∨ ¬ v 118
  c4068 : ¬ v 567 ∨ v 122
  c4069 : ¬ v 567 ∨ ¬ v 125
  c4070 : ¬ v 567 ∨ ¬ v 57 ∨ v 13
  c4071 : ¬ v 567 ∨ ¬ v 85 ∨ v 14
  c4072 : ¬ v 567 ∨ ¬ v 86 ∨ v 21
  c4073 : ¬ v 567 ∨ ¬ v 87 ∨ v 28
  c4077 : ¬ v 568 ∨ v 129
  c4078 : ¬ v 568 ∨ ¬ v 132
  c4082 : ¬ v 568 ∨ ¬ v 94 ∨ v 28
  c4085 : ¬ v 568 ∨ ¬ v 97 ∨ v 49
  c4086 : ¬ v 569 ∨ v 136
  c4087 : ¬ v 569 ∨ ¬ v 139
  c4094 : ¬ v 569 ∨ ¬ v 104 ∨ v 49
  c4095 : v 28 ∨ v 565 ∨ v 566 ∨ v 567 ∨ v 568 ∨ v 569
  c4096 : ¬ v 109
  c4097 : v 570 ∨ v 571 ∨ v 572 ∨ v 573 ∨ v 574
  c4098 : v 575 ∨ v 576 ∨ v 577 ∨ v 578 ∨ v 579
  c4099 : ¬ v 575 ∨ v 109
  c4101 : ¬ v 576 ∨ v 116
  c4103 : ¬ v 577 ∨ v 123
  c4104 : ¬ v 577 ∨ v 417
  c4105 : ¬ v 578 ∨ v 130
  c4106 : ¬ v 578 ∨ v 418
  c4107 : ¬ v 579 ∨ v 137
  c4108 : ¬ v 579 ∨ v 419
  c4109 : ¬ v 570 ∨ v 109
  c4117 : ¬ v 571 ∨ v 116
  c4119 : ¬ v 571 ∨ ¬ v 77 ∨ v 29
  c4120 : ¬ v 571 ∨ ¬ v 113 ∨ v 30
  c4121 : ¬ v 571 ∨ ¬ v 114 ∨ v 31
  c4122 : ¬ v 571 ∨ ¬ v 115 ∨ v 32
  c4123 : ¬ v 571 ∨ ¬ v 117 ∨ v 34
  c4124 : ¬ v 571 ∨ ¬ v 118 ∨ v 35
  c4125 : ¬ v 572 ∨ v 123
  c4126 : ¬ v 572 ∨ ¬ v 88
  c4127 : ¬ v 572 ∨ ¬ v 84 ∨ v 29
  c4128 : ¬ v 572 ∨ ¬ v 120 ∨ v 30
  c4129 : ¬ v 572 ∨ ¬ v 121 ∨ v 31
  c4130 : ¬ v 572 ∨ ¬ v 122 ∨ v 32
  c4131 : ¬ v 572 ∨ ¬ v 124 ∨ v 34
  c4132 : ¬ v 572 ∨ ¬ v 125 ∨ v 35
  c4133 : ¬ v 573 ∨ v 130
  c4134 : ¬ v 573 ∨ ¬ v 95
  c4135 : ¬ v 573 ∨ ¬ v 91 ∨ v 29
  c4136 : ¬ v 573 ∨ ¬ v 127 ∨ v 30
  c4137 : ¬ v 573 ∨ ¬ v 128 ∨ v 31
  c4138 : ¬ v 573 ∨ ¬ v 129 ∨ v 32
  c4139 : ¬ v 573 ∨ ¬ v 131 ∨ v 34
  c4140 : ¬ v 573 ∨ ¬ v 132 ∨ v 35
  c4141 : ¬ v 574 ∨ v 137
  c4142 : ¬ v 574 ∨ ¬ v 102
  c4143 : ¬ v 574 ∨ ¬ v 98 ∨ v 29
  c4144 : ¬ v 574 ∨ ¬ v 134 ∨ v 30

structure Input19 (v : Nat → Prop) : Prop where
  c4145 : ¬ v 574 ∨ ¬ v 135 ∨ v 31
  c4147 : ¬ v 574 ∨ ¬ v 138 ∨ v 34
  c4148 : ¬ v 574 ∨ ¬ v 139 ∨ v 35
  c4149 : ¬ v 580 ∨ v 109
  c4158 : ¬ v 581 ∨ v 116
  c4159 : ¬ v 581 ∨ ¬ v 77
  c4167 : ¬ v 582 ∨ v 123
  c4168 : ¬ v 582 ∨ ¬ v 84
  c4169 : ¬ v 582 ∨ ¬ v 57 ∨ v 1
  c4170 : ¬ v 582 ∨ ¬ v 85 ∨ v 3
  c4171 : ¬ v 582 ∨ ¬ v 86 ∨ v 15
  c4172 : ¬ v 582 ∨ ¬ v 87 ∨ v 22
  c4173 : ¬ v 582 ∨ ¬ v 88 ∨ v 29
  c4176 : ¬ v 583 ∨ v 130
  c4177 : ¬ v 583 ∨ ¬ v 91
  c4183 : ¬ v 583 ∨ ¬ v 96 ∨ v 36
  c4184 : ¬ v 583 ∨ ¬ v 97 ∨ v 43
  c4185 : ¬ v 584 ∨ v 137
  c4186 : ¬ v 584 ∨ ¬ v 98
  c4192 : ¬ v 584 ∨ ¬ v 103 ∨ v 36
  c4193 : ¬ v 584 ∨ ¬ v 104 ∨ v 43
  c4194 : v 29 ∨ v 580 ∨ v 581 ∨ v 582 ∨ v 583 ∨ v 584
  c4195 : ¬ v 585 ∨ v 109
  c4204 : ¬ v 586 ∨ v 116
  c4205 : ¬ v 586 ∨ ¬ v 113
  c4213 : ¬ v 587 ∨ v 123
  c4214 : ¬ v 587 ∨ ¬ v 120
  c4216 : ¬ v 587 ∨ ¬ v 85 ∨ v 4
  c4217 : ¬ v 587 ∨ ¬ v 86 ∨ v 16
  c4218 : ¬ v 587 ∨ ¬ v 87 ∨ v 23
  c4222 : ¬ v 588 ∨ v 130
  c4223 : ¬ v 588 ∨ ¬ v 127
  c4231 : ¬ v 589 ∨ v 137
  c4232 : ¬ v 589 ∨ ¬ v 134
  c4238 : ¬ v 589 ∨ ¬ v 103 ∨ v 37
  c4239 : ¬ v 589 ∨ ¬ v 104 ∨ v 44
  c4240 : v 30 ∨ v 585 ∨ v 586 ∨ v 587 ∨ v 588 ∨ v 589
  c4241 : ¬ v 590 ∨ v 109
  c4250 : ¬ v 591 ∨ v 116
  c4251 : ¬ v 591 ∨ ¬ v 114
  c4259 : ¬ v 592 ∨ v 123
  c4263 : ¬ v 592 ∨ ¬ v 86 ∨ v 17
  c4264 : ¬ v 592 ∨ ¬ v 87 ∨ v 24
  c4267 : ¬ v 592 ∨ ¬ v 90 ∨ v 45
  c4268 : ¬ v 593 ∨ v 130
  c4276 : ¬ v 593 ∨ ¬ v 97 ∨ v 45
  c4277 : ¬ v 594 ∨ v 137
  c4278 : ¬ v 594 ∨ ¬ v 135
  c4282 : ¬ v 594 ∨ ¬ v 101 ∨ v 24
  c4284 : ¬ v 594 ∨ ¬ v 103 ∨ v 38
  c4285 : ¬ v 594 ∨ ¬ v 104 ∨ v 45
  c4286 : v 31 ∨ v 590 ∨ v 591 ∨ v 592 ∨ v 593 ∨ v 594
  c4287 : ¬ v 595 ∨ v 109
  c4296 : ¬ v 596 ∨ v 116
  c4297 : ¬ v 596 ∨ ¬ v 115
  c4305 : ¬ v 597 ∨ v 123
  c4306 : ¬ v 597 ∨ ¬ v 122
  c4310 : ¬ v 597 ∨ ¬ v 87 ∨ v 25
  c4314 : ¬ v 598 ∨ v 130
  c4315 : ¬ v 598 ∨ ¬ v 129
  c4319 : ¬ v 598 ∨ ¬ v 94 ∨ v 25
  c4323 : ¬ v 599 ∨ v 137
  c4324 : ¬ v 599 ∨ ¬ v 136
  c4330 : ¬ v 599 ∨ ¬ v 103 ∨ v 39
  c4332 : v 32 ∨ v 595 ∨ v 596 ∨ v 597 ∨ v 598 ∨ v 599
  c4333 : ¬ v 600 ∨ v 109
  c4342 : ¬ v 601 ∨ v 116
  c4343 : ¬ v 601 ∨ ¬ v 117
  c4351 : ¬ v 602 ∨ v 123
  c4352 : ¬ v 602 ∨ ¬ v 124
  c4353 : ¬ v 602 ∨ ¬ v 57 ∨ v 11
  c4354 : ¬ v 602 ∨ ¬ v 85 ∨ v 12
  c4357 : ¬ v 602 ∨ ¬ v 88 ∨ v 34
  c4358 : ¬ v 602 ∨ ¬ v 89 ∨ v 41
  c4360 : ¬ v 603 ∨ v 130
  c4361 : ¬ v 603 ∨ ¬ v 131
  c4366 : ¬ v 603 ∨ ¬ v 95 ∨ v 34
  c4369 : ¬ v 604 ∨ v 137
  c4370 : ¬ v 604 ∨ ¬ v 138
  c4376 : ¬ v 604 ∨ ¬ v 103 ∨ v 41

structure Input20 (v : Nat → Prop) : Prop where
  c4378 : v 34 ∨ v 600 ∨ v 601 ∨ v 602 ∨ v 603 ∨ v 604
  c4379 : ¬ v 605 ∨ v 109
  c4388 : ¬ v 606 ∨ v 116
  c4389 : ¬ v 606 ∨ ¬ v 118
  c4397 : ¬ v 607 ∨ v 123
  c4398 : ¬ v 607 ∨ ¬ v 125
  c4400 : ¬ v 607 ∨ ¬ v 85 ∨ v 14
  c4401 : ¬ v 607 ∨ ¬ v 86 ∨ v 21
  c4402 : ¬ v 607 ∨ ¬ v 87 ∨ v 28
  c4403 : ¬ v 607 ∨ ¬ v 88 ∨ v 35
  c4405 : ¬ v 607 ∨ ¬ v 90 ∨ v 49
  c4406 : ¬ v 608 ∨ v 130
  c4407 : ¬ v 608 ∨ ¬ v 132
  c4412 : ¬ v 608 ∨ ¬ v 95 ∨ v 35
  c4415 : ¬ v 609 ∨ v 137
  c4416 : ¬ v 609 ∨ ¬ v 139
  c4423 : ¬ v 609 ∨ ¬ v 104 ∨ v 49
  c4424 : v 35 ∨ v 605 ∨ v 606 ∨ v 607 ∨ v 608 ∨ v 609
  c4425 : ¬ v 110
  c4426 : v 610 ∨ v 611 ∨ v 612 ∨ v 613 ∨ v 614
  c4427 : v 615 ∨ v 616 ∨ v 617 ∨ v 618 ∨ v 619
  c4428 : ¬ v 615 ∨ v 110
  c4430 : ¬ v 616 ∨ v 117
  c4432 : ¬ v 617 ∨ v 124
  c4433 : ¬ v 617 ∨ v 417
  c4434 : ¬ v 618 ∨ v 131
  c4435 : ¬ v 618 ∨ v 418
  c4436 : ¬ v 619 ∨ v 138
  c4437 : ¬ v 619 ∨ v 419
  c4438 : ¬ v 610 ∨ v 110
  c4446 : ¬ v 611 ∨ v 117
  c4448 : ¬ v 611 ∨ ¬ v 77 ∨ v 36
  c4449 : ¬ v 611 ∨ ¬ v 113 ∨ v 37
  c4450 : ¬ v 611 ∨ ¬ v 114 ∨ v 38
  c4451 : ¬ v 611 ∨ ¬ v 115 ∨ v 39
  c4452 : ¬ v 611 ∨ ¬ v 116 ∨ v 40
  c4453 : ¬ v 611 ∨ ¬ v 118 ∨ v 42
  c4454 : ¬ v 612 ∨ v 124
  c4455 : ¬ v 612 ∨ ¬ v 89
  c4456 : ¬ v 612 ∨ ¬ v 84 ∨ v 36
  c4457 : ¬ v 612 ∨ ¬ v 120 ∨ v 37
  c4458 : ¬ v 612 ∨ ¬ v 121 ∨ v 38
  c4459 : ¬ v 612 ∨ ¬ v 122 ∨ v 39
  c4460 : ¬ v 612 ∨ ¬ v 123 ∨ v 40
  c4461 : ¬ v 612 ∨ ¬ v 125 ∨ v 42
  c4462 : ¬ v 613 ∨ v 131
  c4463 : ¬ v 613 ∨ ¬ v 96
  c4464 : ¬ v 613 ∨ ¬ v 91 ∨ v 36
  c4465 : ¬ v 613 ∨ ¬ v 127 ∨ v 37
  c4466 : ¬ v 613 ∨ ¬ v 128 ∨ v 38
  c4467 : ¬ v 613 ∨ ¬ v 129 ∨ v 39
  c4468 : ¬ v 613 ∨ ¬ v 130 ∨ v 40
  c4469 : ¬ v 613 ∨ ¬ v 132 ∨ v 42
  c4470 : ¬ v 614 ∨ v 138
  c4471 : ¬ v 614 ∨ ¬ v 103
  c4472 : ¬ v 614 ∨ ¬ v 98 ∨ v 36
  c4473 : ¬ v 614 ∨ ¬ v 134 ∨ v 37
  c4474 : ¬ v 614 ∨ ¬ v 135 ∨ v 38
  c4475 : ¬ v 614 ∨ ¬ v 136 ∨ v 39
  c4476 : ¬ v 614 ∨ ¬ v 137 ∨ v 40
  c4478 : ¬ v 620 ∨ v 110
  c4487 : ¬ v 621 ∨ v 117
  c4488 : ¬ v 621 ∨ ¬ v 77
  c4496 : ¬ v 622 ∨ v 124
  c4497 : ¬ v 622 ∨ ¬ v 84
  c4498 : ¬ v 622 ∨ ¬ v 57 ∨ v 1
  c4499 : ¬ v 622 ∨ ¬ v 85 ∨ v 3
  c4500 : ¬ v 622 ∨ ¬ v 86 ∨ v 15
  c4501 : ¬ v 622 ∨ ¬ v 87 ∨ v 22
  c4502 : ¬ v 622 ∨ ¬ v 88 ∨ v 29
  c4505 : ¬ v 623 ∨ v 131
  c4506 : ¬ v 623 ∨ ¬ v 91
  c4509 : ¬ v 623 ∨ ¬ v 93 ∨ v 15
  c4510 : ¬ v 623 ∨ ¬ v 94 ∨ v 22
  c4512 : ¬ v 623 ∨ ¬ v 96 ∨ v 36
  c4514 : ¬ v 624 ∨ v 138
  c4515 : ¬ v 624 ∨ ¬ v 98
  c4518 : ¬ v 624 ∨ ¬ v 100 ∨ v 15
  c4519 : ¬ v 624 ∨ ¬ v 101 ∨ v 22
  c4522 : ¬ v 624 ∨ ¬ v 104 ∨ v 43

structure Input21 (v : Nat → Prop) : Prop where
  c4523 : v 36 ∨ v 620 ∨ v 621 ∨ v 622 ∨ v 623 ∨ v 624
  c4524 : ¬ v 625 ∨ v 110
  c4533 : ¬ v 626 ∨ v 117
  c4534 : ¬ v 626 ∨ ¬ v 113
  c4542 : ¬ v 627 ∨ v 124
  c4543 : ¬ v 627 ∨ ¬ v 120
  c4545 : ¬ v 627 ∨ ¬ v 85 ∨ v 4
  c4546 : ¬ v 627 ∨ ¬ v 86 ∨ v 16
  c4547 : ¬ v 627 ∨ ¬ v 87 ∨ v 23
  c4548 : ¬ v 627 ∨ ¬ v 88 ∨ v 30
  c4549 : ¬ v 627 ∨ ¬ v 89 ∨ v 37
  c4551 : ¬ v 628 ∨ v 131
  c4552 : ¬ v 628 ∨ ¬ v 127
  c4555 : ¬ v 628 ∨ ¬ v 93 ∨ v 16
  c4556 : ¬ v 628 ∨ ¬ v 94 ∨ v 23
  c4558 : ¬ v 628 ∨ ¬ v 96 ∨ v 37
  c4560 : ¬ v 629 ∨ v 138
  c4561 : ¬ v 629 ∨ ¬ v 134
  c4564 : ¬ v 629 ∨ ¬ v 100 ∨ v 16
  c4565 : ¬ v 629 ∨ ¬ v 101 ∨ v 23
  c4568 : ¬ v 629 ∨ ¬ v 104 ∨ v 44
  c4569 : v 37 ∨ v 625 ∨ v 626 ∨ v 627 ∨ v 628 ∨ v 629
  c4570 : ¬ v 630 ∨ v 110
  c4579 : ¬ v 631 ∨ v 117
  c4580 : ¬ v 631 ∨ ¬ v 114
  c4588 : ¬ v 632 ∨ v 124
  c4589 : ¬ v 632 ∨ ¬ v 121
  c4591 : ¬ v 632 ∨ ¬ v 85 ∨ v 6
  c4592 : ¬ v 632 ∨ ¬ v 86 ∨ v 17
  c4593 : ¬ v 632 ∨ ¬ v 87 ∨ v 24
  c4597 : ¬ v 633 ∨ v 131
  c4598 : ¬ v 633 ∨ ¬ v 128
  c4601 : ¬ v 633 ∨ ¬ v 93 ∨ v 17
  c4602 : ¬ v 633 ∨ ¬ v 94 ∨ v 24
  c4604 : ¬ v 633 ∨ ¬ v 96 ∨ v 38
  c4605 : ¬ v 633 ∨ ¬ v 97 ∨ v 45
  c4606 : ¬ v 634 ∨ v 138
  c4607 : ¬ v 634 ∨ ¬ v 135
  c4610 : ¬ v 634 ∨ ¬ v 100 ∨ v 17
  c4611 : ¬ v 634 ∨ ¬ v 101 ∨ v 24
  c4614 : ¬ v 634 ∨ ¬ v 104 ∨ v 45
  c4615 : v 38 ∨ v 630 ∨ v 631 ∨ v 632 ∨ v 633 ∨ v 634
  c4616 : ¬ v 635 ∨ v 110
  c4625 : ¬ v 636 ∨ v 117
  c4626 : ¬ v 636 ∨ ¬ v 115
  c4634 : ¬ v 637 ∨ v 124
  c4635 : ¬ v 637 ∨ ¬ v 122
  c4637 : ¬ v 637 ∨ ¬ v 85 ∨ v 8
  c4639 : ¬ v 637 ∨ ¬ v 87 ∨ v 25
  c4643 : ¬ v 638 ∨ v 131
  c4644 : ¬ v 638 ∨ ¬ v 129
  c4648 : ¬ v 638 ∨ ¬ v 94 ∨ v 25
  c4649 : ¬ v 638 ∨ ¬ v 95 ∨ v 32
  c4650 : ¬ v 638 ∨ ¬ v 96 ∨ v 39
  c4652 : ¬ v 639 ∨ v 138
  c4653 : ¬ v 639 ∨ ¬ v 136
  c4657 : ¬ v 639 ∨ ¬ v 101 ∨ v 25
  c4659 : ¬ v 639 ∨ ¬ v 103 ∨ v 39
  c4661 : v 39 ∨ v 635 ∨ v 636 ∨ v 637 ∨ v 638 ∨ v 639
  c4662 : ¬ v 640 ∨ v 110
  c4671 : ¬ v 641 ∨ v 117
  c4672 : ¬ v 641 ∨ ¬ v 116
  c4680 : ¬ v 642 ∨ v 124
  c4681 : ¬ v 642 ∨ ¬ v 123
  c4686 : ¬ v 642 ∨ ¬ v 88 ∨ v 33
  c4689 : ¬ v 643 ∨ v 131
  c4690 : ¬ v 643 ∨ ¬ v 130
  c4695 : ¬ v 643 ∨ ¬ v 95 ∨ v 33
  c4698 : ¬ v 644 ∨ v 138
  c4699 : ¬ v 644 ∨ ¬ v 137
  c4704 : ¬ v 644 ∨ ¬ v 102 ∨ v 33
  c4705 : ¬ v 644 ∨ ¬ v 103 ∨ v 40
  c4706 : ¬ v 644 ∨ ¬ v 104 ∨ v 47
  c4707 : v 40 ∨ v 640 ∨ v 641 ∨ v 642 ∨ v 643 ∨ v 644
  c4708 : ¬ v 645 ∨ v 110
  c4717 : ¬ v 646 ∨ v 117
  c4718 : ¬ v 646 ∨ ¬ v 118
  c4726 : ¬ v 647 ∨ v 124
  c4727 : ¬ v 647 ∨ ¬ v 125
  c4735 : ¬ v 648 ∨ v 131

structure Input22 (v : Nat → Prop) : Prop where
  c4736 : ¬ v 648 ∨ ¬ v 132
  c4744 : ¬ v 649 ∨ v 138
  c4752 : ¬ v 649 ∨ ¬ v 104 ∨ v 49
  c4753 : v 42 ∨ v 645 ∨ v 646 ∨ v 647 ∨ v 648 ∨ v 649
  c4754 : ¬ v 111
  c4755 : v 650 ∨ v 651 ∨ v 652 ∨ v 653 ∨ v 654
  c4756 : v 655 ∨ v 656 ∨ v 657 ∨ v 658 ∨ v 659
  c4757 : ¬ v 655 ∨ v 111
  c4759 : ¬ v 656 ∨ v 118
  c4761 : ¬ v 657 ∨ v 125
  c4762 : ¬ v 657 ∨ v 417
  c4763 : ¬ v 658 ∨ v 132
  c4764 : ¬ v 658 ∨ v 418
  c4765 : ¬ v 659 ∨ v 139
  c4766 : ¬ v 659 ∨ v 419
  c4767 : ¬ v 650 ∨ v 111
  c4775 : ¬ v 651 ∨ v 118
  c4777 : ¬ v 651 ∨ ¬ v 77 ∨ v 43
  c4778 : ¬ v 651 ∨ ¬ v 113 ∨ v 44
  c4779 : ¬ v 651 ∨ ¬ v 114 ∨ v 45
  c4780 : ¬ v 651 ∨ ¬ v 115 ∨ v 46
  c4781 : ¬ v 651 ∨ ¬ v 116 ∨ v 47
  c4782 : ¬ v 651 ∨ ¬ v 117 ∨ v 48
  c4783 : ¬ v 652 ∨ v 125
  c4784 : ¬ v 652 ∨ ¬ v 90
  c4785 : ¬ v 652 ∨ ¬ v 84 ∨ v 43
  c4786 : ¬ v 652 ∨ ¬ v 120 ∨ v 44
  c4787 : ¬ v 652 ∨ ¬ v 121 ∨ v 45
  c4788 : ¬ v 652 ∨ ¬ v 122 ∨ v 46
  c4789 : ¬ v 652 ∨ ¬ v 123 ∨ v 47
  c4791 : ¬ v 653 ∨ v 132
  c4792 : ¬ v 653 ∨ ¬ v 97
  c4793 : ¬ v 653 ∨ ¬ v 91 ∨ v 43
  c4794 : ¬ v 653 ∨ ¬ v 127 ∨ v 44
  c4795 : ¬ v 653 ∨ ¬ v 128 ∨ v 45
  c4796 : ¬ v 653 ∨ ¬ v 129 ∨ v 46
  c4797 : ¬ v 653 ∨ ¬ v 130 ∨ v 47
  c4799 : ¬ v 654 ∨ v 139
  c4800 : ¬ v 654 ∨ ¬ v 104
  c4801 : ¬ v 654 ∨ ¬ v 98 ∨ v 43
  c4802 : ¬ v 654 ∨ ¬ v 134 ∨ v 44
  c4803 : ¬ v 654 ∨ ¬ v 135 ∨ v 45
  c4804 : ¬ v 654 ∨ ¬ v 136 ∨ v 46
  c4805 : ¬ v 654 ∨ ¬ v 137 ∨ v 47
  c4807 : ¬ v 660 ∨ v 111
  c4816 : ¬ v 661 ∨ v 118
  c4817 : ¬ v 661 ∨ ¬ v 77
  c4825 : ¬ v 662 ∨ v 125
  c4826 : ¬ v 662 ∨ ¬ v 84
  c4827 : ¬ v 662 ∨ ¬ v 57 ∨ v 1
  c4828 : ¬ v 662 ∨ ¬ v 85 ∨ v 3
  c4829 : ¬ v 662 ∨ ¬ v 86 ∨ v 15
  c4830 : ¬ v 662 ∨ ¬ v 87 ∨ v 22
  c4831 : ¬ v 662 ∨ ¬ v 88 ∨ v 29
  c4834 : ¬ v 663 ∨ v 132
  c4837 : ¬ v 663 ∨ ¬ v 92 ∨ v 3
  c4838 : ¬ v 663 ∨ ¬ v 93 ∨ v 15
  c4839 : ¬ v 663 ∨ ¬ v 94 ∨ v 22
  c4840 : ¬ v 663 ∨ ¬ v 95 ∨ v 29
  c4841 : ¬ v 663 ∨ ¬ v 96 ∨ v 36
  c4842 : ¬ v 663 ∨ ¬ v 97 ∨ v 43
  c4843 : ¬ v 664 ∨ v 139
  c4844 : ¬ v 664 ∨ ¬ v 98
  c4847 : ¬ v 664 ∨ ¬ v 100 ∨ v 15
  c4852 : v 43 ∨ v 660 ∨ v 661 ∨ v 662 ∨ v 663 ∨ v 664
  c4853 : ¬ v 665 ∨ v 111
  c4862 : ¬ v 666 ∨ v 118
  c4863 : ¬ v 666 ∨ ¬ v 113
  c4871 : ¬ v 667 ∨ v 125
  c4872 : ¬ v 667 ∨ ¬ v 120
  c4874 : ¬ v 667 ∨ ¬ v 85 ∨ v 4
  c4875 : ¬ v 667 ∨ ¬ v 86 ∨ v 16
  c4876 : ¬ v 667 ∨ ¬ v 87 ∨ v 23
  c4880 : ¬ v 668 ∨ v 132
  c4881 : ¬ v 668 ∨ ¬ v 127
  c4883 : ¬ v 668 ∨ ¬ v 92 ∨ v 4
  c4884 : ¬ v 668 ∨ ¬ v 93 ∨ v 16
  c4885 : ¬ v 668 ∨ ¬ v 94 ∨ v 23
  c4886 : ¬ v 668 ∨ ¬ v 95 ∨ v 30
  c4887 : ¬ v 668 ∨ ¬ v 96 ∨ v 37

structure Input23 (v : Nat → Prop) : Prop where
  c4889 : ¬ v 669 ∨ v 139
  c4890 : ¬ v 669 ∨ ¬ v 134
  c4893 : ¬ v 669 ∨ ¬ v 100 ∨ v 16
  c4898 : v 44 ∨ v 665 ∨ v 666 ∨ v 667 ∨ v 668 ∨ v 669
  c4899 : ¬ v 670 ∨ v 111
  c4908 : ¬ v 671 ∨ v 118
  c4909 : ¬ v 671 ∨ ¬ v 114
  c4917 : ¬ v 672 ∨ v 125
  c4918 : ¬ v 672 ∨ ¬ v 121
  c4920 : ¬ v 672 ∨ ¬ v 85 ∨ v 6
  c4921 : ¬ v 672 ∨ ¬ v 86 ∨ v 17
  c4922 : ¬ v 672 ∨ ¬ v 87 ∨ v 24
  c4923 : ¬ v 672 ∨ ¬ v 88 ∨ v 31
  c4926 : ¬ v 673 ∨ v 132
  c4930 : ¬ v 673 ∨ ¬ v 93 ∨ v 17
  c4931 : ¬ v 673 ∨ ¬ v 94 ∨ v 24
  c4932 : ¬ v 673 ∨ ¬ v 95 ∨ v 31
  c4933 : ¬ v 673 ∨ ¬ v 96 ∨ v 38
  c4935 : ¬ v 674 ∨ v 139
  c4936 : ¬ v 674 ∨ ¬ v 135
  c4943 : ¬ v 674 ∨ ¬ v 104 ∨ v 45
  c4944 : v 45 ∨ v 670 ∨ v 671 ∨ v 672 ∨ v 673 ∨ v 674
  c4945 : ¬ v 675 ∨ v 111
  c4954 : ¬ v 676 ∨ v 118
  c4955 : ¬ v 676 ∨ ¬ v 115
  c4963 : ¬ v 677 ∨ v 125
  c4964 : ¬ v 677 ∨ ¬ v 122
  c4967 : ¬ v 677 ∨ ¬ v 86 ∨ v 18
  c4968 : ¬ v 677 ∨ ¬ v 87 ∨ v 25
  c4971 : ¬ v 677 ∨ ¬ v 90 ∨ v 46
  c4972 : ¬ v 678 ∨ v 132
  c4973 : ¬ v 678 ∨ ¬ v 129
  c4977 : ¬ v 678 ∨ ¬ v 94 ∨ v 25
  c4978 : ¬ v 678 ∨ ¬ v 95 ∨ v 32
  c4979 : ¬ v 678 ∨ ¬ v 96 ∨ v 39
  c4981 : ¬ v 679 ∨ v 139
  c4982 : ¬ v 679 ∨ ¬ v 136
  c4988 : ¬ v 679 ∨ ¬ v 103 ∨ v 39
  c4990 : v 46 ∨ v 675 ∨ v 676 ∨ v 677 ∨ v 678 ∨ v 679
  c4991 : ¬ v 680 ∨ v 111
  c5000 : ¬ v 681 ∨ v 118
  c5001 : ¬ v 681 ∨ ¬ v 116
  c5009 : ¬ v 682 ∨ v 125
  c5010 : ¬ v 682 ∨ ¬ v 123
  c5013 : ¬ v 682 ∨ ¬ v 86 ∨ v 19
  c5014 : ¬ v 682 ∨ ¬ v 87 ∨ v 26
  c5015 : ¬ v 682 ∨ ¬ v 88 ∨ v 33
  c5018 : ¬ v 683 ∨ v 132
  c5019 : ¬ v 683 ∨ ¬ v 130
  c5023 : ¬ v 683 ∨ ¬ v 94 ∨ v 26
  c5024 : ¬ v 683 ∨ ¬ v 95 ∨ v 33
  c5025 : ¬ v 683 ∨ ¬ v 96 ∨ v 40
  c5026 : ¬ v 683 ∨ ¬ v 97 ∨ v 47
  c5027 : ¬ v 684 ∨ v 139
  c5028 : ¬ v 684 ∨ ¬ v 137
  c5035 : ¬ v 684 ∨ ¬ v 104 ∨ v 47
  c5036 : v 47 ∨ v 680 ∨ v 681 ∨ v 682 ∨ v 683 ∨ v 684
  c5037 : ¬ v 685 ∨ v 111
  c5046 : ¬ v 686 ∨ v 118
  c5047 : ¬ v 686 ∨ ¬ v 117
  c5055 : ¬ v 687 ∨ v 125
  c5056 : ¬ v 687 ∨ ¬ v 124
  c5058 : ¬ v 687 ∨ ¬ v 85 ∨ v 12
  c5059 : ¬ v 687 ∨ ¬ v 86 ∨ v 20
  c5060 : ¬ v 687 ∨ ¬ v 87 ∨ v 27
  c5062 : ¬ v 687 ∨ ¬ v 89 ∨ v 41
  c5063 : ¬ v 687 ∨ ¬ v 90 ∨ v 48
  c5064 : ¬ v 688 ∨ v 132
  c5071 : ¬ v 688 ∨ ¬ v 96 ∨ v 41
  c5073 : ¬ v 689 ∨ v 139
  c5074 : ¬ v 689 ∨ ¬ v 138
  c5080 : ¬ v 689 ∨ ¬ v 103 ∨ v 41
  c5081 : ¬ v 689 ∨ ¬ v 104 ∨ v 48
  c5082 : v 48 ∨ v 685 ∨ v 686 ∨ v 687 ∨ v 688 ∨ v 689
  c5097 : ¬ v 417 ∨ ¬ v 57
  c5098 : ¬ v 417 ∨ ¬ v 85
  c5099 : ¬ v 417 ∨ ¬ v 86
  c5100 : ¬ v 417 ∨ ¬ v 87
  c5101 : ¬ v 417 ∨ ¬ v 88
  c5102 : ¬ v 417 ∨ ¬ v 89

structure Input24 (v : Nat → Prop) : Prop where
  c5103 : ¬ v 417 ∨ ¬ v 90
  c5105 : ¬ v 418 ∨ ¬ v 92
  c5106 : ¬ v 418 ∨ ¬ v 93
  c5107 : ¬ v 418 ∨ ¬ v 94
  c5108 : ¬ v 418 ∨ ¬ v 95
  c5109 : ¬ v 418 ∨ ¬ v 96
  c5110 : ¬ v 418 ∨ ¬ v 97
  c5111 : ¬ v 419 ∨ ¬ v 59
  c5112 : ¬ v 419 ∨ ¬ v 99
  c5113 : ¬ v 419 ∨ ¬ v 100
  c5114 : ¬ v 419 ∨ ¬ v 101
  c5115 : ¬ v 419 ∨ ¬ v 102
  c5116 : ¬ v 419 ∨ ¬ v 103
  c5117 : ¬ v 419 ∨ ¬ v 104
  c5120 : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 407 ∨ ¬ v 451
  c5122 : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 408 ∨ ¬ v 451
  c5123 : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 408 ∨ ¬ v 452
  c5125 : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 409 ∨ ¬ v 451
  c5126 : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 409 ∨ ¬ v 452
  c5139 : ¬ v 53 ∨ ¬ v 165
  c5151 : ¬ v 54 ∨ ¬ v 165
  c5153 : ¬ v 54 ∨ ¬ v 167
  c5164 : ¬ v 55 ∨ ¬ v 165
  c5166 : ¬ v 55 ∨ ¬ v 167
  c5167 : ¬ v 55 ∨ ¬ v 168
  c5180 : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 452 ∨ ¬ v 491
  c5182 : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 453 ∨ ¬ v 491
  c5183 : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 453 ∨ ¬ v 492
  c5185 : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 454 ∨ ¬ v 491
  c5187 : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 454 ∨ ¬ v 493
  c5199 : ¬ v 167 ∨ ¬ v 205
  c5211 : ¬ v 168 ∨ ¬ v 205
  c5213 : ¬ v 168 ∨ ¬ v 207
  c5224 : ¬ v 169 ∨ ¬ v 205
  c5226 : ¬ v 169 ∨ ¬ v 207
  c5227 : ¬ v 169 ∨ ¬ v 208
  c5259 : ¬ v 207 ∨ ¬ v 245
  c5263 : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 492 ∨ ¬ v 531
  c5265 : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 493 ∨ ¬ v 531
  c5268 : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 494 ∨ ¬ v 531
  c5270 : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 494 ∨ ¬ v 533
  c5271 : ¬ v 208 ∨ ¬ v 245
  c5273 : ¬ v 208 ∨ ¬ v 247
  c5276 : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 492 ∨ ¬ v 531
  c5278 : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 493 ∨ ¬ v 531
  c5281 : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 494 ∨ ¬ v 531
  c5282 : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 494 ∨ ¬ v 532
  c5284 : ¬ v 209 ∨ ¬ v 245
  c5286 : ¬ v 209 ∨ ¬ v 247
  c5287 : ¬ v 209 ∨ ¬ v 248
  c5319 : ¬ v 247 ∨ ¬ v 285
  c5325 : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 533 ∨ ¬ v 571
  c5326 : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 533 ∨ ¬ v 572
  c5328 : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 534 ∨ ¬ v 571
  c5329 : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 534 ∨ ¬ v 572
  c5330 : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 534 ∨ ¬ v 573
  c5331 : ¬ v 248 ∨ ¬ v 285
  c5333 : ¬ v 248 ∨ ¬ v 287
  c5336 : ¬ v 248 ∨ ¬ v 288 ∨ ¬ v 532 ∨ ¬ v 571
  c5341 : ¬ v 248 ∨ ¬ v 288 ∨ ¬ v 534 ∨ ¬ v 571
  c5342 : ¬ v 248 ∨ ¬ v 288 ∨ ¬ v 534 ∨ ¬ v 572
  c5344 : ¬ v 249 ∨ ¬ v 285
  c5346 : ¬ v 249 ∨ ¬ v 287
  c5347 : ¬ v 249 ∨ ¬ v 288
  c5379 : ¬ v 287 ∨ ¬ v 325
  c5388 : ¬ v 287 ∨ ¬ v 327 ∨ ¬ v 574 ∨ ¬ v 611
  c5391 : ¬ v 288 ∨ ¬ v 325
  c5393 : ¬ v 288 ∨ ¬ v 327
  c5396 : ¬ v 288 ∨ ¬ v 328 ∨ ¬ v 572 ∨ ¬ v 611
  c5401 : ¬ v 288 ∨ ¬ v 328 ∨ ¬ v 574 ∨ ¬ v 611
  c5402 : ¬ v 288 ∨ ¬ v 328 ∨ ¬ v 574 ∨ ¬ v 612
  c5404 : ¬ v 289 ∨ ¬ v 325
  c5406 : ¬ v 289 ∨ ¬ v 327
  c5407 : ¬ v 289 ∨ ¬ v 328
  c5410 : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 572 ∨ ¬ v 611
  c5412 : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 573 ∨ ¬ v 611
  c5413 : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 573 ∨ ¬ v 612
  c5415 : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 574 ∨ ¬ v 611
  c5439 : ¬ v 327 ∨ ¬ v 365
  c5451 : ¬ v 328 ∨ ¬ v 365

structure Input25 (v : Nat → Prop) : Prop where
  c5453 : ¬ v 328 ∨ ¬ v 367
  c5456 : ¬ v 328 ∨ ¬ v 368 ∨ ¬ v 612 ∨ ¬ v 651
  c5461 : ¬ v 328 ∨ ¬ v 368 ∨ ¬ v 614 ∨ ¬ v 651
  c5463 : ¬ v 328 ∨ ¬ v 368 ∨ ¬ v 614 ∨ ¬ v 653
  c5464 : ¬ v 329 ∨ ¬ v 365
  c5466 : ¬ v 329 ∨ ¬ v 367
  c5467 : ¬ v 329 ∨ ¬ v 368
  c5470 : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 612 ∨ ¬ v 651
  c5472 : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 613 ∨ ¬ v 651
  c5473 : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 613 ∨ ¬ v 652
  c5476 : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 614 ∨ ¬ v 652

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
theorem i1 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 3 ∨ ¬ v 4 := h.g0.c1
theorem i2 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 3 ∨ ¬ v 6 := h.g0.c2
theorem i3 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 3 ∨ ¬ v 8 := h.g0.c3
theorem i5 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 3 ∨ ¬ v 12 := h.g0.c5
theorem i11 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 4 ∨ ¬ v 14 := h.g0.c11
theorem i12 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8 := h.g0.c12
theorem i13 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10 := h.g0.c13
theorem i15 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14 := h.g0.c15
theorem i17 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12 := h.g0.c17
theorem i22 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c22
theorem i23 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 15 ∨ ¬ v 17 := h.g0.c23
theorem i24 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 15 ∨ ¬ v 18 := h.g0.c24
theorem i25 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 15 ∨ ¬ v 19 := h.g0.c25
theorem i28 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 16 ∨ ¬ v 17 := h.g0.c28
theorem i29 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18 := h.g0.c29
theorem i30 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 19 := h.g0.c30
theorem i31 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20 := h.g0.c31
theorem i33 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 17 ∨ ¬ v 18 := h.g0.c33
theorem i37 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 19 := h.g0.c37
theorem i38 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 20 := h.g0.c38
theorem i40 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 20 := h.g0.c40
theorem i42 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 20 ∨ ¬ v 21 := h.g0.c42
theorem i43 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 22 ∨ ¬ v 23 := h.g0.c43
theorem i44 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 22 ∨ ¬ v 24 := h.g0.c44
theorem i45 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 22 ∨ ¬ v 25 := h.g0.c45
theorem i46 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 22 ∨ ¬ v 26 := h.g0.c46
theorem i47 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 22 ∨ ¬ v 27 := h.g0.c47
theorem i49 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24 := h.g0.c49
theorem i50 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 23 ∨ ¬ v 25 := h.g0.c50
theorem i51 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 26 := h.g0.c51
theorem i52 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 27 := h.g0.c52
theorem i54 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 24 ∨ ¬ v 25 := h.g0.c54
theorem i55 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 26 := h.g0.c55
theorem i56 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 24 ∨ ¬ v 27 := h.g0.c56
theorem i57 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 28 := h.g0.c57
theorem i61 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 27 := h.g0.c61
theorem i62 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 26 ∨ ¬ v 28 := h.g0.c62
theorem i63 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 28 := h.g0.c63
theorem i65 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 29 ∨ ¬ v 31 := h.g0.c65
theorem i66 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 29 ∨ ¬ v 32 := h.g0.c66
theorem i68 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 29 ∨ ¬ v 34 := h.g0.c68
theorem i70 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 31 := h.g0.c70
theorem i71 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 32 := h.g0.c71
theorem i73 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34 := h.g0.c73
theorem i74 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 35 := h.g0.c74
theorem i75 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32 := h.g0.c75
theorem i77 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34 := h.g0.c77
theorem i78 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 35 := h.g0.c78
theorem i80 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34 := h.g0.c80
theorem i84 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 34 ∨ ¬ v 35 := h.g0.c84
theorem i85 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 36 ∨ ¬ v 37 := h.g0.c85
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 36 ∨ ¬ v 38 := h.g0.c86
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 7 ∨ ¬ v 36 ∨ ¬ v 39 := h.g0.c87
theorem i88 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 36 ∨ ¬ v 40 := h.g0.c88
theorem i89 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 36 ∨ ¬ v 41 := h.g0.c89
theorem i90 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 13 ∨ ¬ v 36 ∨ ¬ v 42 := h.g0.c90
theorem i91 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 38 := h.g0.c91
theorem i92 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 39 := h.g0.c92
theorem i93 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 37 ∨ ¬ v 40 := h.g0.c93
theorem i94 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 41 := h.g0.c94
theorem i95 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 37 ∨ ¬ v 42 := h.g0.c95
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 39 := h.g0.c96
theorem i97 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 40 := h.g0.c97
theorem i98 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 41 := h.g0.c98
theorem i99 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 42 := h.g0.c99
theorem i100 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 40 := h.g0.c100
theorem i102 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 39 ∨ ¬ v 42 := h.g0.c102
theorem i104 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 42 := h.g0.c104
theorem i105 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 42 := h.g0.c105
theorem i106 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ ¬ v 43 ∨ ¬ v 44 := h.g0.c106
theorem i107 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 5 ∨ ¬ v 43 ∨ ¬ v 45 := h.g0.c107
theorem i109 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 9 ∨ ¬ v 43 ∨ ¬ v 47 := h.g0.c109
theorem i110 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 11 ∨ ¬ v 43 ∨ ¬ v 48 := h.g0.c110
theorem i112 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c112
theorem i113 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46 := h.g0.c113
theorem i114 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 44 ∨ ¬ v 47 := h.g0.c114
theorem i115 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 48 := h.g0.c115
theorem i116 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 49 := h.g0.c116
theorem i121 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 47 := h.g0.c121
theorem i122 (v : Nat → Prop) (h : Inputs v) : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 48 := h.g0.c122
theorem i124 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 48 := h.g1.c124
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 49 := h.g1.c126
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 15 ∨ ¬ v 16 := h.g1.c127
theorem i128 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 15 ∨ ¬ v 17 := h.g1.c128
theorem i129 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18 := h.g1.c129
theorem i130 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 19 := h.g1.c130
theorem i131 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20 := h.g1.c131
theorem i132 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21 := h.g1.c132
theorem i134 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 8 ∨ ¬ v 16 ∨ ¬ v 18 := h.g1.c134
theorem i138 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 17 ∨ ¬ v 18 := h.g1.c138
theorem i141 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 17 ∨ ¬ v 21 := h.g1.c141
theorem i142 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 19 := h.g1.c142
theorem i143 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20 := h.g1.c143
theorem i147 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 20 ∨ ¬ v 21 := h.g1.c147
theorem i148 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 22 ∨ ¬ v 23 := h.g1.c148
theorem i149 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24 := h.g1.c149
theorem i150 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 22 ∨ ¬ v 25 := h.g1.c150
theorem i151 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 26 := h.g1.c151
theorem i152 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27 := h.g1.c152
theorem i153 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 28 := h.g1.c153
theorem i154 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 6 ∨ ¬ v 23 ∨ ¬ v 24 := h.g1.c154
theorem i159 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 24 ∨ ¬ v 25 := h.g1.c159
theorem i160 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 26 := h.g1.c160
theorem i161 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 24 ∨ ¬ v 27 := h.g1.c161
theorem i162 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28 := h.g1.c162
theorem i165 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 25 ∨ ¬ v 28 := h.g1.c165
theorem i168 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 27 ∨ ¬ v 28 := h.g1.c168
theorem i169 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 29 ∨ ¬ v 30 := h.g1.c169
theorem i170 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31 := h.g1.c170
theorem i171 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32 := h.g1.c171
theorem i173 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34 := h.g1.c173
theorem i180 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32 := h.g1.c180
theorem i181 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 33 := h.g1.c181
theorem i184 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 33 := h.g1.c184
theorem i185 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34 := h.g1.c185
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 35 := h.g1.c186
theorem i187 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 34 := h.g1.c187
theorem i189 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 34 ∨ ¬ v 35 := h.g1.c189
theorem i190 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 36 ∨ ¬ v 37 := h.g1.c190
theorem i191 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38 := h.g1.c191
theorem i192 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 39 := h.g1.c192
theorem i193 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 36 ∨ ¬ v 40 := h.g1.c193
theorem i194 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 41 := h.g1.c194
theorem i195 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 36 ∨ ¬ v 42 := h.g1.c195
theorem i201 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 39 := h.g1.c201
theorem i202 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 38 ∨ ¬ v 40 := h.g1.c202
theorem i204 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 42 := h.g1.c204
theorem i205 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 40 := h.g1.c205
theorem i207 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 39 ∨ ¬ v 42 := h.g1.c207
theorem i209 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 40 ∨ ¬ v 42 := h.g1.c209
theorem i210 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 42 := h.g1.c210
theorem i211 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 4 ∨ ¬ v 43 ∨ ¬ v 44 := h.g1.c211
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45 := h.g1.c212
theorem i213 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46 := h.g1.c213
theorem i215 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 48 := h.g1.c215
theorem i220 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 12 ∨ ¬ v 44 ∨ ¬ v 48 := h.g1.c220
theorem i222 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46 := h.g1.c222
theorem i224 (v : Nat → Prop) (h : Inputs v) : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 48 := h.g1.c224
theorem i226 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 47 := h.g1.c226
theorem i227 (v : Nat → Prop) (h : Inputs v) : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 48 := h.g1.c227
theorem i229 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 48 := h.g1.c229
theorem i231 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 49 := h.g1.c231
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
theorem i247 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 25 ∨ ¬ v 26 := h.g1.c247
theorem i248 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 25 ∨ ¬ v 27 := h.g1.c248
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 27 := h.g1.c250
theorem i251 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 28 := h.g1.c251
theorem i252 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 27 ∨ ¬ v 28 := h.g2.c252
theorem i253 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30 := h.g2.c253
theorem i255 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32 := h.g2.c255
theorem i260 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32 := h.g2.c260
theorem i264 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 31 ∨ ¬ v 32 := h.g2.c264
theorem i268 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 32 ∨ ¬ v 33 := h.g2.c268
theorem i269 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34 := h.g2.c269
theorem i270 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35 := h.g2.c270
theorem i273 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 34 ∨ ¬ v 35 := h.g2.c273
theorem i274 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 37 := h.g2.c274
theorem i276 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 39 := h.g2.c276
theorem i277 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 36 ∨ ¬ v 40 := h.g2.c277
theorem i279 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 36 ∨ ¬ v 42 := h.g2.c279
theorem i281 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 39 := h.g2.c281
theorem i282 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 37 ∨ ¬ v 40 := h.g2.c282
theorem i284 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 42 := h.g2.c284
theorem i288 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 21 ∨ ¬ v 38 ∨ ¬ v 42 := h.g2.c288
theorem i289 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 39 ∨ ¬ v 40 := h.g2.c289
theorem i290 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 39 ∨ ¬ v 41 := h.g2.c290
theorem i291 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 39 ∨ ¬ v 42 := h.g2.c291
theorem i293 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c293
theorem i294 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 41 ∨ ¬ v 42 := h.g2.c294
theorem i295 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44 := h.g2.c295
theorem i297 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 46 := h.g2.c297
theorem i299 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 48 := h.g2.c299
theorem i301 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 17 ∨ ¬ v 44 ∨ ¬ v 45 := h.g2.c301
theorem i302 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 46 := h.g2.c302
theorem i304 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 48 := h.g2.c304
theorem i305 (v : Nat → Prop) (h : Inputs v) : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 49 := h.g2.c305
theorem i308 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 20 ∨ ¬ v 45 ∨ ¬ v 48 := h.g2.c308
theorem i310 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 47 := h.g2.c310
theorem i311 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 48 := h.g2.c311
theorem i312 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 46 ∨ ¬ v 49 := h.g2.c312
theorem i313 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 47 ∨ ¬ v 48 := h.g2.c313
theorem i315 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 48 ∨ ¬ v 49 := h.g2.c315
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
theorem i337 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 37 := h.g2.c337
theorem i338 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 38 := h.g2.c338
theorem i339 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 36 ∨ ¬ v 39 := h.g2.c339
theorem i340 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 36 ∨ ¬ v 40 := h.g2.c340
theorem i342 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 42 := h.g2.c342
theorem i343 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 38 := h.g2.c343
theorem i344 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 37 ∨ ¬ v 39 := h.g2.c344
theorem i345 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 37 ∨ ¬ v 40 := h.g2.c345
theorem i347 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 37 ∨ ¬ v 42 := h.g2.c347
theorem i348 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 39 := h.g2.c348
theorem i349 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 40 := h.g2.c349
theorem i351 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 42 := h.g2.c351
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 39 ∨ ¬ v 40 := h.g2.c352
theorem i354 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 28 ∨ ¬ v 39 ∨ ¬ v 42 := h.g2.c354
theorem i355 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 40 ∨ ¬ v 41 := h.g2.c355
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 40 ∨ ¬ v 42 := h.g2.c356
theorem i357 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 41 ∨ ¬ v 42 := h.g2.c357
theorem i358 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 44 := h.g2.c358
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 45 := h.g2.c359
theorem i361 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 43 ∨ ¬ v 47 := h.g2.c361
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 48 := h.g2.c362
theorem i364 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 45 := h.g2.c364
theorem i366 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 26 ∨ ¬ v 44 ∨ ¬ v 47 := h.g2.c366
theorem i367 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 48 := h.g2.c367
theorem i368 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 44 ∨ ¬ v 49 := h.g2.c368
theorem i369 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 25 ∨ ¬ v 45 ∨ ¬ v 46 := h.g3.c369
theorem i370 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 47 := h.g3.c370
theorem i371 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 45 ∨ ¬ v 48 := h.g3.c371
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 49 := h.g3.c372
theorem i373 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 46 ∨ ¬ v 47 := h.g3.c373
theorem i374 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 46 ∨ ¬ v 48 := h.g3.c374
theorem i376 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 47 ∨ ¬ v 48 := h.g3.c376
theorem i377 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 47 ∨ ¬ v 49 := h.g3.c377
theorem i378 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 48 ∨ ¬ v 49 := h.g3.c378
theorem i379 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 37 := h.g3.c379
theorem i381 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 39 := h.g3.c381
theorem i382 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 40 := h.g3.c382
theorem i383 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41 := h.g3.c383
theorem i384 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 42 := h.g3.c384
theorem i388 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 41 := h.g3.c388
theorem i389 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 42 := h.g3.c389
theorem i390 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39 := h.g3.c390
theorem i392 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 41 := h.g3.c392
theorem i393 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 42 := h.g3.c393
theorem i394 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 40 := h.g3.c394
theorem i395 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 41 := h.g3.c395
theorem i396 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 42 := h.g3.c396
theorem i397 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 41 := h.g3.c397
theorem i398 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42 := h.g3.c398
theorem i399 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 41 ∨ ¬ v 42 := h.g3.c399
theorem i402 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 46 := h.g3.c402
theorem i404 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 48 := h.g3.c404
theorem i407 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 46 := h.g3.c407
theorem i409 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 48 := h.g3.c409
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 46 := h.g3.c411
theorem i413 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 48 := h.g3.c413
theorem i415 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 47 := h.g3.c415
theorem i416 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 48 := h.g3.c416
theorem i418 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 48 := h.g3.c418
theorem i420 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 48 ∨ ¬ v 49 := h.g3.c420
theorem i421 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 44 := h.g3.c421
theorem i422 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 45 := h.g3.c422
theorem i423 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 46 := h.g3.c423
theorem i424 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 40 ∨ ¬ v 43 ∨ ¬ v 47 := h.g3.c424
theorem i425 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 48 := h.g3.c425
theorem i426 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 49 := h.g3.c426
theorem i427 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 45 := h.g3.c427
theorem i428 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 44 ∨ ¬ v 46 := h.g3.c428
theorem i429 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 40 ∨ ¬ v 44 ∨ ¬ v 47 := h.g3.c429
theorem i430 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 48 := h.g3.c430
theorem i431 (v : Nat → Prop) (h : Inputs v) : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 49 := h.g3.c431
theorem i432 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46 := h.g3.c432
theorem i433 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 47 := h.g3.c433
theorem i434 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 48 := h.g3.c434
theorem i435 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 49 := h.g3.c435
theorem i436 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 47 := h.g3.c436
theorem i437 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 48 := h.g3.c437
theorem i438 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 49 := h.g3.c438
theorem i439 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 48 := h.g3.c439
theorem i440 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 49 := h.g3.c440
theorem i441 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 49 := h.g3.c441
theorem i442 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 := h.g3.c442
theorem i443 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 54 ∨ v 55 := h.g3.c443
theorem i444 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 61 ∨ v 62 ∨ v 63 ∨ v 64 := h.g3.c444
theorem i445 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ v 56 := h.g3.c445
theorem i447 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ v 50 := h.g3.c447
theorem i450 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ v 67 := h.g3.c450
theorem i452 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ v 68 := h.g3.c452
theorem i454 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ v 69 := h.g3.c454
theorem i455 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ v 56 := h.g3.c455
theorem i457 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 71 ∨ v 3 := h.g3.c457
theorem i458 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 72 ∨ v 15 := h.g3.c458
theorem i459 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 73 ∨ v 22 := h.g3.c459
theorem i460 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 74 ∨ v 29 := h.g3.c460
theorem i461 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 75 ∨ v 36 := h.g3.c461
theorem i462 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 76 ∨ v 43 := h.g3.c462
theorem i463 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ v 50 := h.g3.c463
theorem i471 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ v 57 := h.g3.c471
theorem i472 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 84 := h.g3.c472
theorem i473 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 85 ∨ v 3 := h.g3.c473
theorem i474 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 86 ∨ v 15 := h.g3.c474
theorem i475 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 87 ∨ v 22 := h.g3.c475
theorem i476 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 88 ∨ v 29 := h.g3.c476
theorem i478 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 90 ∨ v 43 := h.g3.c478
theorem i479 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ v 58 := h.g3.c479
theorem i483 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 94 ∨ v 22 := h.g4.c483
theorem i487 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ v 59 := h.g4.c487
theorem i488 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 98 := h.g4.c488
theorem i490 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 100 ∨ v 15 := h.g4.c490
theorem i492 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 102 ∨ v 29 := h.g4.c492
theorem i493 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 103 ∨ v 36 := h.g4.c493
theorem i494 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 104 ∨ v 43 := h.g4.c494
theorem i588 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 73 := h.g4.c588
theorem i596 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 50 := h.g4.c596
theorem i606 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 87 := h.g4.c606
theorem i619 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 129 ∨ v 25 := h.g4.c619
theorem i628 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 136 ∨ v 25 := h.g4.c628
theorem i632 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 145 ∨ v 146 ∨ v 147 ∨ v 148 ∨ v 149 := h.g4.c632
theorem i633 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 56 := h.g4.c633
theorem i642 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 50 := h.g4.c642
theorem i652 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 88 := h.g4.c652
theorem i666 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 130 ∨ v 33 := h.g4.c666
theorem i669 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 59 := h.g4.c669
theorem i678 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 150 ∨ v 151 ∨ v 152 ∨ v 153 ∨ v 154 := h.g4.c678
theorem i771 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 := h.g4.c771
theorem i772 (v : Nat → Prop) (h : Inputs v) : v 165 ∨ v 166 ∨ v 167 ∨ v 168 ∨ v 169 := h.g4.c772
theorem i773 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ v 171 ∨ v 172 ∨ v 173 ∨ v 174 := h.g4.c773
theorem i774 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 71 := h.g4.c774
theorem i776 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 78 := h.g4.c776
theorem i778 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 85 := h.g4.c778
theorem i779 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 67 := h.g4.c779
theorem i780 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 92 := h.g4.c780
theorem i781 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 68 := h.g4.c781
theorem i782 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 99 := h.g4.c782
theorem i783 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 69 := h.g4.c783
theorem i784 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ v 71 := h.g4.c784
theorem i786 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 56 ∨ v 2 := h.g4.c786
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 72 ∨ v 16 := h.g4.c787
theorem i788 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 73 ∨ v 23 := h.g4.c788
theorem i789 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 74 ∨ v 30 := h.g4.c789
theorem i790 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 75 ∨ v 37 := h.g4.c790
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 76 ∨ v 44 := h.g4.c791
theorem i792 (v : Nat → Prop) (h : Inputs v) : ¬ v 166 ∨ v 78 := h.g4.c792
theorem i800 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ v 85 := h.g4.c800
theorem i801 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 120 := h.g4.c801
theorem i802 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 57 ∨ v 2 := h.g4.c802
theorem i803 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 86 ∨ v 16 := h.g4.c803
theorem i804 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 87 ∨ v 23 := h.g4.c804
theorem i805 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 88 ∨ v 30 := h.g4.c805
theorem i806 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 89 ∨ v 37 := h.g4.c806
theorem i808 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ v 92 := h.g4.c808
theorem i809 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 127 := h.g4.c809
theorem i810 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 58 ∨ v 2 := h.g4.c810
theorem i811 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 93 ∨ v 16 := h.g4.c811
theorem i812 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 94 ∨ v 23 := h.g4.c812
theorem i816 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 99 := h.g4.c816
theorem i818 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 59 ∨ v 2 := h.g4.c818
theorem i820 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 101 ∨ v 23 := h.g4.c820
theorem i823 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 104 ∨ v 44 := h.g4.c823
theorem i825 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 56 := h.g4.c825
theorem i833 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 78 := h.g4.c833
theorem i842 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 85 := h.g4.c842
theorem i851 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 92 := h.g4.c851
theorem i860 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 99 := h.g4.c860
theorem i869 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 175 ∨ v 176 ∨ v 177 ∨ v 178 ∨ v 179 := h.g4.c869
theorem i871 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 72 := h.g4.c871
theorem i879 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 78 := h.g4.c879
theorem i888 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 85 := h.g4.c888
theorem i898 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 93 := h.g4.c898
theorem i906 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 99 := h.g4.c906
theorem i915 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 := h.g4.c915
theorem i917 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 73 := h.g4.c917
theorem i925 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 78 := h.g4.c925
theorem i935 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 87 := h.g4.c935
theorem i943 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 92 := h.g4.c943
theorem i952 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 99 := h.g4.c952
theorem i961 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189 := h.g4.c961
theorem i1008 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 71 := h.g4.c1008
theorem i1009 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 75 := h.g4.c1009
theorem i1017 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 78 := h.g4.c1017
theorem i1032 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 123 ∨ v 40 := h.g4.c1032
theorem i1033 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 124 ∨ v 41 := h.g4.c1033
theorem i1035 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 92 := h.g4.c1035
theorem i1036 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 96 := h.g4.c1036
theorem i1045 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 103 := h.g4.c1045
theorem i1046 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 98 ∨ v 36 := h.g5.c1046
theorem i1053 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199 := h.g5.c1053
theorem i1054 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 71 := h.g5.c1054
theorem i1055 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 76 := h.g5.c1055
theorem i1063 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 78 := h.g5.c1063
theorem i1072 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 85 := h.g5.c1072
theorem i1078 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 123 ∨ v 47 := h.g5.c1078
theorem i1080 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 125 ∨ v 49 := h.g5.c1080
theorem i1081 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 92 := h.g5.c1081
theorem i1082 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 97 := h.g5.c1082
theorem i1083 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 91 ∨ v 43 := h.g5.c1083
theorem i1091 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 104 := h.g5.c1091
theorem i1092 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 98 ∨ v 43 := h.g5.c1092
theorem i1099 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204 := h.g5.c1099
theorem i1100 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 := h.g5.c1100
theorem i1101 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209 := h.g5.c1101
theorem i1102 (v : Nat → Prop) (h : Inputs v) : v 210 ∨ v 211 ∨ v 212 ∨ v 213 ∨ v 214 := h.g5.c1102
theorem i1103 (v : Nat → Prop) (h : Inputs v) : ¬ v 210 ∨ v 72 := h.g5.c1103
theorem i1105 (v : Nat → Prop) (h : Inputs v) : ¬ v 211 ∨ v 79 := h.g5.c1105
theorem i1107 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 86 := h.g5.c1107
theorem i1108 (v : Nat → Prop) (h : Inputs v) : ¬ v 212 ∨ v 67 := h.g5.c1108
theorem i1109 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 93 := h.g5.c1109
theorem i1110 (v : Nat → Prop) (h : Inputs v) : ¬ v 213 ∨ v 68 := h.g5.c1110
theorem i1111 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 100 := h.g5.c1111
theorem i1112 (v : Nat → Prop) (h : Inputs v) : ¬ v 214 ∨ v 69 := h.g5.c1112
theorem i1113 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 72 := h.g5.c1113
theorem i1115 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 56 ∨ v 5 := h.g5.c1115
theorem i1116 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 71 ∨ v 6 := h.g5.c1116
theorem i1117 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 73 ∨ v 24 := h.g5.c1117
theorem i1118 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 74 ∨ v 31 := h.g5.c1118
theorem i1119 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 75 ∨ v 38 := h.g5.c1119
theorem i1120 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 76 ∨ v 45 := h.g5.c1120
theorem i1121 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 79 := h.g5.c1121
theorem i1129 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 86 := h.g5.c1129
theorem i1130 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 121 := h.g5.c1130
theorem i1131 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 57 ∨ v 5 := h.g5.c1131
theorem i1132 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 85 ∨ v 6 := h.g5.c1132
theorem i1133 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 87 ∨ v 24 := h.g5.c1133
theorem i1134 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 88 ∨ v 31 := h.g5.c1134
theorem i1135 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 89 ∨ v 38 := h.g5.c1135
theorem i1136 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 90 ∨ v 45 := h.g5.c1136
theorem i1137 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 93 := h.g5.c1137
theorem i1138 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 128 := h.g5.c1138
theorem i1140 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 92 ∨ v 6 := h.g5.c1140
theorem i1141 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 94 ∨ v 24 := h.g5.c1141
theorem i1142 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 95 ∨ v 31 := h.g5.c1142
theorem i1143 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 96 ∨ v 38 := h.g5.c1143
theorem i1144 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 97 ∨ v 45 := h.g5.c1144
theorem i1145 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 100 := h.g5.c1145
theorem i1154 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 56 := h.g5.c1154
theorem i1162 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 79 := h.g5.c1162
theorem i1171 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 86 := h.g5.c1171
theorem i1180 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 93 := h.g5.c1180
theorem i1188 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 132 ∨ v 13 := h.g5.c1188
theorem i1189 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 100 := h.g5.c1189
theorem i1198 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219 := h.g5.c1198
theorem i1199 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 72 := h.g5.c1199
theorem i1200 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 71 := h.g5.c1200
theorem i1208 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 79 := h.g5.c1208
theorem i1220 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 120 ∨ v 4 := h.g5.c1220
theorem i1222 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 122 ∨ v 8 := h.g5.c1222
theorem i1224 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 124 ∨ v 12 := h.g5.c1224
theorem i1226 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 93 := h.g5.c1226
theorem i1230 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 128 ∨ v 6 := h.g5.c1230
theorem i1235 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 100 := h.g5.c1235
theorem i1238 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 134 ∨ v 4 := h.g5.c1238
theorem i1244 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224 := h.g5.c1244
theorem i1245 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 72 := h.g5.c1245
theorem i1254 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 79 := h.g5.c1254
theorem i1268 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 122 ∨ v 25 := h.g5.c1268
theorem i1269 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 123 ∨ v 26 := h.g5.c1269
theorem i1270 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 124 ∨ v 27 := h.g5.c1270
theorem i1273 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 94 := h.g5.c1273
theorem i1281 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 100 := h.g5.c1281
theorem i1284 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 134 ∨ v 23 := h.g5.c1284
theorem i1285 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 135 ∨ v 24 := h.g5.c1285
theorem i1290 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229 := h.g5.c1290
theorem i1291 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 72 := h.g5.c1291
theorem i1300 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 79 := h.g5.c1300
theorem i1310 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 88 := h.g5.c1310
theorem i1312 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 120 ∨ v 30 := h.g6.c1312
theorem i1315 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 123 ∨ v 33 := h.g6.c1315
theorem i1318 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 93 := h.g6.c1318
theorem i1319 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 95 := h.g6.c1319
theorem i1327 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 100 := h.g6.c1327
theorem i1329 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 98 ∨ v 29 := h.g6.c1329
theorem i1331 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 135 ∨ v 31 := h.g6.c1331
theorem i1336 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234 := h.g6.c1336
theorem i1337 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 72 := h.g6.c1337
theorem i1338 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 75 := h.g6.c1338
theorem i1346 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 79 := h.g6.c1346
theorem i1355 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 86 := h.g6.c1355
theorem i1360 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 122 ∨ v 39 := h.g6.c1360
theorem i1362 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ ¬ v 124 ∨ v 41 := h.g6.c1362
theorem i1364 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 93 := h.g6.c1364
theorem i1365 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ ¬ v 96 := h.g6.c1365
theorem i1371 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ ¬ v 131 ∨ v 41 := h.g6.c1371
theorem i1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 100 := h.g6.c1373
theorem i1374 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ ¬ v 103 := h.g6.c1374
theorem i1382 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239 := h.g6.c1382
theorem i1383 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 72 := h.g6.c1383
theorem i1384 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 76 := h.g6.c1384
theorem i1392 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 79 := h.g6.c1392
theorem i1404 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 120 ∨ v 44 := h.g6.c1404
theorem i1407 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 123 ∨ v 47 := h.g6.c1407
theorem i1409 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ ¬ v 125 ∨ v 49 := h.g6.c1409
theorem i1410 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 93 := h.g6.c1410
theorem i1411 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 97 := h.g6.c1411
theorem i1414 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ ¬ v 128 ∨ v 45 := h.g6.c1414
theorem i1419 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 100 := h.g6.c1419
theorem i1420 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 104 := h.g6.c1420
theorem i1427 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ ¬ v 139 ∨ v 49 := h.g6.c1427
theorem i1428 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 240 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244 := h.g6.c1428
theorem i1429 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 := h.g6.c1429
theorem i1430 (v : Nat → Prop) (h : Inputs v) : v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249 := h.g6.c1430
theorem i1431 (v : Nat → Prop) (h : Inputs v) : v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254 := h.g6.c1431
theorem i1432 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 73 := h.g6.c1432
theorem i1434 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 80 := h.g6.c1434
theorem i1436 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 87 := h.g6.c1436
theorem i1437 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 67 := h.g6.c1437
theorem i1438 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 94 := h.g6.c1438
theorem i1439 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 68 := h.g6.c1439
theorem i1440 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 101 := h.g6.c1440
theorem i1441 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 69 := h.g6.c1441
theorem i1442 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 73 := h.g6.c1442
theorem i1447 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 74 ∨ v 32 := h.g6.c1447
theorem i1448 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ ¬ v 75 ∨ v 39 := h.g6.c1448
theorem i1450 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 80 := h.g6.c1450
theorem i1458 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 87 := h.g6.c1458
theorem i1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 122 := h.g6.c1459
theorem i1460 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 57 ∨ v 7 := h.g6.c1460
theorem i1461 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 85 ∨ v 8 := h.g6.c1461
theorem i1462 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 86 ∨ v 18 := h.g6.c1462
theorem i1463 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 88 ∨ v 32 := h.g6.c1463
theorem i1464 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 89 ∨ v 39 := h.g6.c1464
theorem i1465 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 90 ∨ v 46 := h.g6.c1465
theorem i1466 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 94 := h.g6.c1466
theorem i1467 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 129 := h.g6.c1467
theorem i1468 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 58 ∨ v 7 := h.g6.c1468
theorem i1469 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 92 ∨ v 8 := h.g6.c1469
theorem i1470 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 93 ∨ v 18 := h.g6.c1470
theorem i1471 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 95 ∨ v 32 := h.g6.c1471
theorem i1472 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 96 ∨ v 39 := h.g6.c1472
theorem i1473 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 97 ∨ v 46 := h.g6.c1473
theorem i1474 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 101 := h.g6.c1474
theorem i1475 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 136 := h.g6.c1475
theorem i1480 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 103 ∨ v 39 := h.g6.c1480
theorem i1483 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 56 := h.g6.c1483
theorem i1491 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 80 := h.g6.c1491
theorem i1500 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 87 := h.g6.c1500
theorem i1505 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 122 ∨ v 7 := h.g6.c1505
theorem i1516 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 131 ∨ v 11 := h.g6.c1516
theorem i1517 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 132 ∨ v 13 := h.g6.c1517
theorem i1518 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 101 := h.g6.c1518
theorem i1527 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 ∨ v 259 := h.g6.c1527
theorem i1528 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 73 := h.g6.c1528
theorem i1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 71 := h.g6.c1529
theorem i1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 80 := h.g6.c1537
theorem i1546 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 87 := h.g6.c1546
theorem i1549 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 120 ∨ v 4 := h.g6.c1549
theorem i1551 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 122 ∨ v 8 := h.g7.c1551
theorem i1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 124 ∨ v 12 := h.g7.c1553
theorem i1554 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 125 ∨ v 14 := h.g7.c1554
theorem i1555 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 94 := h.g7.c1555
theorem i1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 127 ∨ v 4 := h.g7.c1558
theorem i1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 131 ∨ v 12 := h.g7.c1562
theorem i1563 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 132 ∨ v 14 := h.g7.c1563
theorem i1564 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 101 := h.g7.c1564
theorem i1568 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 135 ∨ v 6 := h.g7.c1568
theorem i1573 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264 := h.g7.c1573
theorem i1575 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 72 := h.g7.c1575
theorem i1583 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 80 := h.g7.c1583
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 121 ∨ v 17 := h.g7.c1596
theorem i1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 94 := h.g7.c1601
theorem i1610 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 101 := h.g7.c1610
theorem i1619 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269 := h.g7.c1619
theorem i1621 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 74 := h.g7.c1621
theorem i1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 80 := h.g7.c1629
theorem i1644 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ ¬ v 123 ∨ v 33 := h.g7.c1644
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 95 := h.g7.c1648
theorem i1656 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 101 := h.g7.c1656
theorem i1665 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274 := h.g7.c1665
theorem i1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 73 := h.g7.c1666
theorem i1675 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 80 := h.g7.c1675
theorem i1684 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 87 := h.g7.c1684
theorem i1686 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 84 ∨ v 36 := h.g7.c1686
theorem i1687 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 120 ∨ v 37 := h.g7.c1687
theorem i1689 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 122 ∨ v 39 := h.g7.c1689
theorem i1691 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ ¬ v 124 ∨ v 41 := h.g7.c1691
theorem i1693 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 94 := h.g7.c1693
theorem i1694 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 96 := h.g7.c1694
theorem i1695 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 91 ∨ v 36 := h.g7.c1695
theorem i1696 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 127 ∨ v 37 := h.g7.c1696
theorem i1697 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 128 ∨ v 38 := h.g7.c1697
theorem i1700 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 131 ∨ v 41 := h.g7.c1700
theorem i1702 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 101 := h.g7.c1702
theorem i1703 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ ¬ v 103 := h.g7.c1703
theorem i1711 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 275 ∨ v 276 ∨ v 277 ∨ v 278 ∨ v 279 := h.g7.c1711
theorem i1712 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 73 := h.g7.c1712
theorem i1721 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 80 := h.g7.c1721
theorem i1730 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 87 := h.g7.c1730
theorem i1732 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ ¬ v 84 ∨ v 43 := h.g7.c1732
theorem i1733 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ ¬ v 120 ∨ v 44 := h.g7.c1733
theorem i1734 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ ¬ v 121 ∨ v 45 := h.g7.c1734
theorem i1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 94 := h.g7.c1739
theorem i1740 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 97 := h.g7.c1740
theorem i1747 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 132 ∨ v 49 := h.g7.c1747
theorem i1748 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 101 := h.g7.c1748
theorem i1749 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ ¬ v 104 := h.g7.c1749
theorem i1757 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 280 ∨ v 281 ∨ v 282 ∨ v 283 ∨ v 284 := h.g7.c1757
theorem i1758 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 := h.g7.c1758
theorem i1759 (v : Nat → Prop) (h : Inputs v) : v 285 ∨ v 286 ∨ v 287 ∨ v 288 ∨ v 289 := h.g7.c1759
theorem i1760 (v : Nat → Prop) (h : Inputs v) : v 290 ∨ v 291 ∨ v 292 ∨ v 293 ∨ v 294 := h.g7.c1760
theorem i1761 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 74 := h.g7.c1761
theorem i1763 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 81 := h.g7.c1763
theorem i1765 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 88 := h.g7.c1765
theorem i1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 67 := h.g7.c1766
theorem i1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 95 := h.g7.c1767
theorem i1768 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 68 := h.g7.c1768
theorem i1769 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 102 := h.g7.c1769
theorem i1770 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 69 := h.g7.c1770
theorem i1771 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 74 := h.g7.c1771
theorem i1774 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 71 ∨ v 10 := h.g7.c1774
theorem i1776 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 73 ∨ v 26 := h.g7.c1776
theorem i1779 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 81 := h.g7.c1779
theorem i1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 88 := h.g7.c1787
theorem i1788 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 123 := h.g7.c1788
theorem i1790 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 85 ∨ v 10 := h.g7.c1790
theorem i1791 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 86 ∨ v 19 := h.g7.c1791
theorem i1792 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 87 ∨ v 26 := h.g7.c1792
theorem i1793 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 89 ∨ v 40 := h.g7.c1793
theorem i1794 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 90 ∨ v 47 := h.g7.c1794
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 95 := h.g7.c1795
theorem i1796 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 130 := h.g7.c1796
theorem i1798 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 92 ∨ v 10 := h.g7.c1798
theorem i1799 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 93 ∨ v 19 := h.g7.c1799
theorem i1800 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 94 ∨ v 26 := h.g7.c1800
theorem i1801 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 96 ∨ v 40 := h.g7.c1801
theorem i1802 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 97 ∨ v 47 := h.g7.c1802
theorem i1803 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 102 := h.g7.c1803
theorem i1804 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 137 := h.g8.c1804
theorem i1807 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 100 ∨ v 19 := h.g8.c1807
theorem i1808 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 101 ∨ v 26 := h.g8.c1808
theorem i1809 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 103 ∨ v 40 := h.g8.c1809
theorem i1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 104 ∨ v 47 := h.g8.c1810
theorem i1812 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 56 := h.g8.c1812
theorem i1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 81 := h.g8.c1820
theorem i1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 88 := h.g8.c1829
theorem i1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 84 ∨ v 1 := h.g8.c1831
theorem i1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 124 ∨ v 11 := h.g8.c1836
theorem i1838 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 95 := h.g8.c1838
theorem i1840 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 91 ∨ v 1 := h.g8.c1840
theorem i1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 102 := h.g8.c1847
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 98 ∨ v 1 := h.g8.c1849
theorem i1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 135 ∨ v 5 := h.g8.c1851
theorem i1856 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299 := h.g8.c1856
theorem i1858 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 71 := h.g8.c1858
theorem i1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 81 := h.g8.c1866
theorem i1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 88 := h.g8.c1875
theorem i1878 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 120 ∨ v 4 := h.g8.c1878
theorem i1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 123 ∨ v 10 := h.g8.c1881
theorem i1884 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 95 := h.g8.c1884
theorem i1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 127 ∨ v 4 := h.g8.c1887
theorem i1889 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 129 ∨ v 8 := h.g8.c1889
theorem i1892 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 132 ∨ v 14 := h.g8.c1892
theorem i1893 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 102 := h.g8.c1893
theorem i1902 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 := h.g8.c1902
theorem i1904 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 72 := h.g8.c1904
theorem i1912 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 81 := h.g8.c1912
theorem i1922 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 86 := h.g8.c1922
theorem i1938 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 132 ∨ v 21 := h.g8.c1938
theorem i1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 102 := h.g8.c1939
theorem i1948 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309 := h.g8.c1948
theorem i1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 74 := h.g8.c1949
theorem i1950 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 73 := h.g8.c1950
theorem i1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 81 := h.g8.c1958
theorem i1968 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ ¬ v 87 := h.g8.c1968
theorem i1979 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 127 ∨ v 23 := h.g8.c1979
theorem i1981 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ ¬ v 129 ∨ v 25 := h.g8.c1981
theorem i1985 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 102 := h.g8.c1985
theorem i1994 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 310 ∨ v 311 ∨ v 312 ∨ v 313 ∨ v 314 := h.g8.c1994
theorem i1995 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 74 := h.g8.c1995
theorem i1996 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 75 := h.g8.c1996
theorem i2004 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 81 := h.g8.c2004
theorem i2013 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 88 := h.g8.c2013
theorem i2018 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 122 ∨ v 39 := h.g8.c2018
theorem i2019 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 123 ∨ v 40 := h.g8.c2019
theorem i2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ ¬ v 131 ∨ v 41 := h.g8.c2029
theorem i2032 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 103 := h.g8.c2032
theorem i2040 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318 ∨ v 319 := h.g8.c2040
theorem i2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 74 := h.g8.c2041
theorem i2042 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 76 := h.g8.c2042
theorem i2050 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 81 := h.g8.c2050
theorem i2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 88 := h.g8.c2059
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 120 ∨ v 44 := h.g8.c2062
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 123 ∨ v 47 := h.g8.c2065
theorem i2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ ¬ v 125 ∨ v 49 := h.g8.c2067
theorem i2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 91 ∨ v 43 := h.g8.c2070
theorem i2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 127 ∨ v 44 := h.g8.c2071
theorem i2072 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 128 ∨ v 45 := h.g8.c2072
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ ¬ v 132 ∨ v 49 := h.g8.c2076
theorem i2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ ¬ v 104 := h.g8.c2078
theorem i2086 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324 := h.g8.c2086
theorem i2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 := h.g8.c2087
theorem i2088 (v : Nat → Prop) (h : Inputs v) : v 325 ∨ v 326 ∨ v 327 ∨ v 328 ∨ v 329 := h.g8.c2088
theorem i2089 (v : Nat → Prop) (h : Inputs v) : v 330 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334 := h.g8.c2089
theorem i2090 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 75 := h.g8.c2090
theorem i2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 82 := h.g8.c2092
theorem i2094 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 89 := h.g8.c2094
theorem i2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 67 := h.g8.c2095
theorem i2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 96 := h.g8.c2096
theorem i2097 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 68 := h.g8.c2097
theorem i2098 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 103 := h.g8.c2098
theorem i2099 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 69 := h.g8.c2099
theorem i2100 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 75 := h.g8.c2100
theorem i2105 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 73 ∨ v 27 := h.g8.c2105
theorem i2106 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 74 ∨ v 34 := h.g8.c2106
theorem i2108 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 82 := h.g8.c2108
theorem i2116 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 89 := h.g8.c2116
theorem i2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 124 := h.g8.c2117
theorem i2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 86 ∨ v 20 := h.g9.c2120
theorem i2121 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 87 ∨ v 27 := h.g9.c2121
theorem i2122 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 88 ∨ v 34 := h.g9.c2122
theorem i2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 90 ∨ v 48 := h.g9.c2123
theorem i2124 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 96 := h.g9.c2124
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 131 := h.g9.c2125
theorem i2127 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 92 ∨ v 12 := h.g9.c2127
theorem i2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 93 ∨ v 20 := h.g9.c2128
theorem i2129 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 94 ∨ v 27 := h.g9.c2129
theorem i2130 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 95 ∨ v 34 := h.g9.c2130
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 97 ∨ v 48 := h.g9.c2131
theorem i2132 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 103 := h.g9.c2132
theorem i2133 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 138 := h.g9.c2133
theorem i2134 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 59 ∨ v 11 := h.g9.c2134
theorem i2135 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 99 ∨ v 12 := h.g9.c2135
theorem i2136 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 100 ∨ v 20 := h.g9.c2136
theorem i2137 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 101 ∨ v 27 := h.g9.c2137
theorem i2138 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 102 ∨ v 34 := h.g9.c2138
theorem i2139 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 104 ∨ v 48 := h.g9.c2139
theorem i2141 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 56 := h.g9.c2141
theorem i2149 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 82 := h.g9.c2149
theorem i2158 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 89 := h.g9.c2158
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ ¬ v 122 ∨ v 7 := h.g9.c2163
theorem i2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 96 := h.g9.c2167
theorem i2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 128 ∨ v 5 := h.g9.c2171
theorem i2172 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ ¬ v 129 ∨ v 7 := h.g9.c2172
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 103 := h.g9.c2176
theorem i2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 98 ∨ v 1 := h.g9.c2178
theorem i2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 136 ∨ v 7 := h.g9.c2181
theorem i2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ ¬ v 138 ∨ v 11 := h.g9.c2183
theorem i2185 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339 := h.g9.c2185
theorem i2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 71 := h.g9.c2187
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 82 := h.g9.c2195
theorem i2204 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 89 := h.g9.c2204
theorem i2207 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 120 ∨ v 4 := h.g9.c2207
theorem i2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 96 := h.g9.c2213
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 132 ∨ v 14 := h.g9.c2221
theorem i2222 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 103 := h.g9.c2222
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 134 ∨ v 4 := h.g9.c2225
theorem i2231 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344 := h.g9.c2231
theorem i2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 75 := h.g9.c2278
theorem i2279 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ ¬ v 73 := h.g9.c2279
theorem i2287 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 82 := h.g9.c2287
theorem i2296 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 89 := h.g9.c2296
theorem i2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 87 := h.g9.c2297
theorem i2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 96 := h.g9.c2305
theorem i2306 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 94 := h.g9.c2306
theorem i2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 91 ∨ v 22 := h.g9.c2307
theorem i2309 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 128 ∨ v 24 := h.g9.c2309
theorem i2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 129 ∨ v 25 := h.g9.c2310
theorem i2312 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 131 ∨ v 27 := h.g9.c2312
theorem i2314 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 103 := h.g9.c2314
theorem i2315 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 101 := h.g9.c2315
theorem i2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 98 ∨ v 22 := h.g9.c2316
theorem i2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 134 ∨ v 23 := h.g9.c2317
theorem i2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 135 ∨ v 24 := h.g9.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 136 ∨ v 25 := h.g9.c2319
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 138 ∨ v 27 := h.g9.c2321
theorem i2323 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354 := h.g9.c2323
theorem i2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 75 := h.g9.c2324
theorem i2325 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 74 := h.g9.c2325
theorem i2333 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 82 := h.g9.c2333
theorem i2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 89 := h.g9.c2342
theorem i2343 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 88 := h.g9.c2343
theorem i2346 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ ¬ v 121 ∨ v 31 := h.g9.c2346
theorem i2351 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 96 := h.g9.c2351
theorem i2352 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ ¬ v 95 := h.g9.c2352
theorem i2360 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 103 := h.g9.c2360
theorem i2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 102 := h.g9.c2361
theorem i2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 98 ∨ v 29 := h.g9.c2362
theorem i2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ ¬ v 137 ∨ v 33 := h.g9.c2366
theorem i2369 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 := h.g9.c2369
theorem i2370 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 75 := h.g9.c2370
theorem i2379 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 82 := h.g9.c2379
theorem i2392 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ ¬ v 121 ∨ v 45 := h.g9.c2392
theorem i2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ ¬ v 97 := h.g9.c2398
theorem i2406 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 103 := h.g9.c2406
theorem i2415 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 := h.g9.c2415
theorem i2416 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 := h.g9.c2416
theorem i2417 (v : Nat → Prop) (h : Inputs v) : v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369 := h.g9.c2417
theorem i2418 (v : Nat → Prop) (h : Inputs v) : v 370 ∨ v 371 ∨ v 372 ∨ v 373 ∨ v 374 := h.g10.c2418
theorem i2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 76 := h.g10.c2419
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 83 := h.g10.c2421
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 90 := h.g10.c2423
theorem i2424 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 67 := h.g10.c2424
theorem i2425 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 97 := h.g10.c2425
theorem i2426 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 68 := h.g10.c2426
theorem i2427 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 104 := h.g10.c2427
theorem i2428 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 69 := h.g10.c2428
theorem i2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 74 ∨ v 35 := h.g10.c2435
theorem i2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 75 ∨ v 42 := h.g10.c2436
theorem i2437 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 83 := h.g10.c2437
theorem i2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 90 := h.g10.c2445
theorem i2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 125 := h.g10.c2446
theorem i2449 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ ¬ v 86 ∨ v 21 := h.g10.c2449
theorem i2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 97 := h.g10.c2453
theorem i2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 132 := h.g10.c2454
theorem i2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 93 ∨ v 21 := h.g10.c2457
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 94 ∨ v 28 := h.g10.c2458
theorem i2459 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 95 ∨ v 35 := h.g10.c2459
theorem i2460 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ ¬ v 96 ∨ v 42 := h.g10.c2460
theorem i2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 104 := h.g10.c2461
theorem i2462 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 139 := h.g10.c2462
theorem i2464 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 99 ∨ v 14 := h.g10.c2464
theorem i2465 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 100 ∨ v 21 := h.g10.c2465
theorem i2466 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 101 ∨ v 28 := h.g10.c2466
theorem i2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 102 ∨ v 35 := h.g10.c2467
theorem i2468 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ ¬ v 103 ∨ v 42 := h.g10.c2468
theorem i2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 56 := h.g10.c2470
theorem i2478 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 83 := h.g10.c2478
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 90 := h.g10.c2487
theorem i2488 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 57 := h.g10.c2488
theorem i2496 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 97 := h.g10.c2496
theorem i2501 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ ¬ v 129 ∨ v 7 := h.g10.c2501
theorem i2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 104 := h.g10.c2505
theorem i2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 98 ∨ v 1 := h.g10.c2507
theorem i2514 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379 := h.g10.c2514
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 76 := h.g10.c2515
theorem i2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ ¬ v 71 := h.g10.c2516
theorem i2524 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 83 := h.g10.c2524
theorem i2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 90 := h.g10.c2533
theorem i2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ v 97 := h.g10.c2542
theorem i2550 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 132 ∨ v 14 := h.g10.c2550
theorem i2556 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 136 ∨ v 8 := h.g10.c2556
theorem i2560 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384 := h.g10.c2560
theorem i2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 385 ∨ ¬ v 72 := h.g10.c2562
theorem i2570 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ v 83 := h.g10.c2570
theorem i2579 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 90 := h.g10.c2579
theorem i2580 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ ¬ v 86 := h.g10.c2580
theorem i2592 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 128 ∨ v 17 := h.g10.c2592
theorem i2595 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 131 ∨ v 20 := h.g10.c2595
theorem i2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ ¬ v 136 ∨ v 18 := h.g10.c2602
theorem i2605 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ ¬ v 139 ∨ v 21 := h.g10.c2605
theorem i2606 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 385 ∨ v 386 ∨ v 387 ∨ v 388 ∨ v 389 := h.g10.c2606
theorem i2607 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ v 76 := h.g10.c2607
theorem i2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ v 83 := h.g10.c2616
theorem i2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 90 := h.g10.c2625
theorem i2626 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 87 := h.g10.c2626
theorem i2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 123 ∨ v 26 := h.g10.c2631
theorem i2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 124 ∨ v 27 := h.g10.c2632
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ ¬ v 125 ∨ v 28 := h.g10.c2633
theorem i2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 97 := h.g10.c2634
theorem i2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 94 := h.g10.c2635
theorem i2636 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 91 ∨ v 22 := h.g10.c2636
theorem i2639 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 129 ∨ v 25 := h.g10.c2639
theorem i2641 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 131 ∨ v 27 := h.g10.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ ¬ v 132 ∨ v 28 := h.g10.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 104 := h.g10.c2643
theorem i2644 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 101 := h.g10.c2644
theorem i2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 134 ∨ v 23 := h.g10.c2646
theorem i2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 135 ∨ v 24 := h.g10.c2647
theorem i2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ ¬ v 136 ∨ v 25 := h.g10.c2648
theorem i2652 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 390 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394 := h.g10.c2652
theorem i2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 76 := h.g10.c2653
theorem i2654 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 74 := h.g10.c2654
theorem i2662 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 83 := h.g10.c2662
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 90 := h.g10.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 88 := h.g10.c2672
theorem i2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 125 ∨ v 35 := h.g10.c2679
theorem i2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 97 := h.g10.c2680
theorem i2681 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 95 := h.g11.c2681
theorem i2686 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 130 ∨ v 33 := h.g11.c2686
theorem i2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 132 ∨ v 35 := h.g11.c2688
theorem i2689 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 104 := h.g11.c2689
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 102 := h.g11.c2690
theorem i2691 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 98 ∨ v 29 := h.g11.c2691
theorem i2692 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 134 ∨ v 30 := h.g11.c2692
theorem i2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 137 ∨ v 33 := h.g11.c2695
theorem i2698 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398 ∨ v 399 := h.g11.c2698
theorem i2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 76 := h.g11.c2699
theorem i2700 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 75 := h.g11.c2700
theorem i2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 83 := h.g11.c2708
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 90 := h.g11.c2717
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 89 := h.g11.c2718
theorem i2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 96 := h.g11.c2727
theorem i2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ ¬ v 131 ∨ v 41 := h.g11.c2733
theorem i2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 103 := h.g11.c2736
theorem i2742 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 138 ∨ v 41 := h.g11.c2742
theorem i2744 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403 ∨ v 404 := h.g11.c2744
theorem i2759 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 84 := h.g11.c2759
theorem i2760 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 120 := h.g11.c2760
theorem i2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 121 := h.g11.c2761
theorem i2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 122 := h.g11.c2762
theorem i2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 123 := h.g11.c2763
theorem i2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 124 := h.g11.c2764
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 125 := h.g11.c2765
theorem i2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 91 := h.g11.c2766
theorem i2767 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 127 := h.g11.c2767
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 128 := h.g11.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 129 := h.g11.c2769
theorem i2770 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 130 := h.g11.c2770
theorem i2771 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 131 := h.g11.c2771
theorem i2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 132 := h.g11.c2772
theorem i2773 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 98 := h.g11.c2773
theorem i2774 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 134 := h.g11.c2774
theorem i2775 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 135 := h.g11.c2775
theorem i2776 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 136 := h.g11.c2776
theorem i2777 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 137 := h.g11.c2777
theorem i2778 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 138 := h.g11.c2778
theorem i2779 (v : Nat → Prop) (h : Inputs v) : ¬ v 69 ∨ ¬ v 139 := h.g11.c2779
theorem i2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 70 := h.g11.c2780
theorem i2781 (v : Nat → Prop) (h : Inputs v) : v 405 ∨ v 406 ∨ v 407 ∨ v 408 ∨ v 409 := h.g11.c2781
theorem i2782 (v : Nat → Prop) (h : Inputs v) : v 410 ∨ v 411 ∨ v 412 ∨ v 413 ∨ v 414 := h.g11.c2782
theorem i2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ v 70 := h.g11.c2783
theorem i2785 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 77 := h.g11.c2785
theorem i2787 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 84 := h.g11.c2787
theorem i2788 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 417 := h.g11.c2788
theorem i2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 91 := h.g11.c2789
theorem i2790 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 418 := h.g11.c2790
theorem i2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 98 := h.g11.c2791
theorem i2792 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 419 := h.g11.c2792
theorem i2793 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 70 := h.g11.c2793
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 77 := h.g11.c2801
theorem i2804 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 114 ∨ v 5 := h.g11.c2804
theorem i2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 115 ∨ v 7 := h.g11.c2805
theorem i2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 116 ∨ v 9 := h.g11.c2806
theorem i2807 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 117 ∨ v 11 := h.g11.c2807
theorem i2808 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 118 ∨ v 13 := h.g11.c2808
theorem i2809 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 84 := h.g11.c2809
theorem i2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 121 ∨ v 5 := h.g11.c2812
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 123 ∨ v 9 := h.g11.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 124 ∨ v 11 := h.g11.c2815
theorem i2816 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 125 ∨ v 13 := h.g11.c2816
theorem i2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 91 := h.g11.c2817
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 128 ∨ v 5 := h.g11.c2820
theorem i2822 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 130 ∨ v 9 := h.g11.c2822
theorem i2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 131 ∨ v 11 := h.g11.c2823
theorem i2825 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 98 := h.g11.c2825
theorem i2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 134 ∨ v 2 := h.g11.c2827
theorem i2829 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 136 ∨ v 7 := h.g11.c2829
theorem i2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 137 ∨ v 9 := h.g11.c2830
theorem i2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 138 ∨ v 11 := h.g11.c2831
theorem i2832 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 139 ∨ v 13 := h.g11.c2832
theorem i2833 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 70 := h.g11.c2833
theorem i2842 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 77 := h.g11.c2842
theorem i2851 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 84 := h.g11.c2851
theorem i2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ ¬ v 85 ∨ v 4 := h.g11.c2854
theorem i2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ v 91 := h.g11.c2860
theorem i2867 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ ¬ v 96 ∨ v 37 := h.g11.c2867
theorem i2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 98 := h.g11.c2869
theorem i2878 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 420 ∨ v 421 ∨ v 422 ∨ v 423 ∨ v 424 := h.g12.c2878
theorem i2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 425 ∨ v 70 := h.g12.c2879
theorem i2888 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ v 77 := h.g12.c2888
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 426 ∨ ¬ v 114 := h.g12.c2889
theorem i2897 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ v 84 := h.g12.c2897
theorem i2898 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ ¬ v 121 := h.g12.c2898
theorem i2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 427 ∨ ¬ v 86 ∨ v 17 := h.g12.c2901
theorem i2906 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ v 91 := h.g12.c2906
theorem i2907 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 128 := h.g12.c2907
theorem i2910 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 93 ∨ v 17 := h.g12.c2910
theorem i2911 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 94 ∨ v 24 := h.g12.c2911
theorem i2912 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 95 ∨ v 31 := h.g12.c2912
theorem i2913 (v : Nat → Prop) (h : Inputs v) : ¬ v 428 ∨ ¬ v 96 ∨ v 38 := h.g12.c2913
theorem i2915 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ v 98 := h.g12.c2915
theorem i2916 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ ¬ v 135 := h.g12.c2916
theorem i2921 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ ¬ v 102 ∨ v 31 := h.g12.c2921
theorem i2922 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ ¬ v 103 ∨ v 38 := h.g12.c2922
theorem i2923 (v : Nat → Prop) (h : Inputs v) : ¬ v 429 ∨ ¬ v 104 ∨ v 45 := h.g12.c2923
theorem i2924 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 425 ∨ v 426 ∨ v 427 ∨ v 428 ∨ v 429 := h.g12.c2924
theorem i2925 (v : Nat → Prop) (h : Inputs v) : ¬ v 430 ∨ v 70 := h.g12.c2925
theorem i2934 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ v 77 := h.g12.c2934
theorem i2935 (v : Nat → Prop) (h : Inputs v) : ¬ v 431 ∨ ¬ v 115 := h.g12.c2935
theorem i2943 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ v 84 := h.g12.c2943
theorem i2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ ¬ v 122 := h.g12.c2944
theorem i2948 (v : Nat → Prop) (h : Inputs v) : ¬ v 432 ∨ ¬ v 87 ∨ v 25 := h.g12.c2948
theorem i2952 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ v 91 := h.g12.c2952
theorem i2953 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 129 := h.g12.c2953
theorem i2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 94 ∨ v 25 := h.g12.c2957
theorem i2958 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 95 ∨ v 32 := h.g12.c2958
theorem i2959 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 96 ∨ v 39 := h.g12.c2959
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 433 ∨ ¬ v 97 ∨ v 46 := h.g12.c2960
theorem i2961 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ v 98 := h.g12.c2961
theorem i2962 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 136 := h.g12.c2962
theorem i2966 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 101 ∨ v 25 := h.g12.c2966
theorem i2967 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 102 ∨ v 32 := h.g12.c2967
theorem i2968 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 103 ∨ v 39 := h.g12.c2968
theorem i2969 (v : Nat → Prop) (h : Inputs v) : ¬ v 434 ∨ ¬ v 104 ∨ v 46 := h.g12.c2969
theorem i2970 (v : Nat → Prop) (h : Inputs v) : v 7 ∨ v 430 ∨ v 431 ∨ v 432 ∨ v 433 ∨ v 434 := h.g12.c2970
theorem i2971 (v : Nat → Prop) (h : Inputs v) : ¬ v 435 ∨ v 70 := h.g12.c2971
theorem i2980 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ v 77 := h.g12.c2980
theorem i2981 (v : Nat → Prop) (h : Inputs v) : ¬ v 436 ∨ ¬ v 116 := h.g12.c2981
theorem i2989 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ v 84 := h.g12.c2989
theorem i2990 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 123 := h.g12.c2990
theorem i2994 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 87 ∨ v 26 := h.g12.c2994
theorem i2995 (v : Nat → Prop) (h : Inputs v) : ¬ v 437 ∨ ¬ v 88 ∨ v 33 := h.g12.c2995
theorem i2998 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ v 91 := h.g12.c2998
theorem i2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 130 := h.g12.c2999
theorem i3002 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 93 ∨ v 19 := h.g12.c3002
theorem i3003 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 94 ∨ v 26 := h.g12.c3003
theorem i3004 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 95 ∨ v 33 := h.g12.c3004
theorem i3005 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 96 ∨ v 40 := h.g12.c3005
theorem i3006 (v : Nat → Prop) (h : Inputs v) : ¬ v 438 ∨ ¬ v 97 ∨ v 47 := h.g12.c3006
theorem i3007 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ v 98 := h.g12.c3007
theorem i3008 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 137 := h.g12.c3008
theorem i3013 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 102 ∨ v 33 := h.g12.c3013
theorem i3014 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 103 ∨ v 40 := h.g12.c3014
theorem i3015 (v : Nat → Prop) (h : Inputs v) : ¬ v 439 ∨ ¬ v 104 ∨ v 47 := h.g12.c3015
theorem i3016 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 435 ∨ v 436 ∨ v 437 ∨ v 438 ∨ v 439 := h.g12.c3016
theorem i3017 (v : Nat → Prop) (h : Inputs v) : ¬ v 440 ∨ v 70 := h.g12.c3017
theorem i3026 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ v 77 := h.g12.c3026
theorem i3027 (v : Nat → Prop) (h : Inputs v) : ¬ v 441 ∨ ¬ v 117 := h.g12.c3027
theorem i3035 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ v 84 := h.g12.c3035
theorem i3036 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ ¬ v 124 := h.g12.c3036
theorem i3039 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ ¬ v 86 ∨ v 20 := h.g12.c3039
theorem i3040 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ ¬ v 87 ∨ v 27 := h.g12.c3040
theorem i3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 442 ∨ ¬ v 89 ∨ v 41 := h.g12.c3042
theorem i3044 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ v 91 := h.g12.c3044
theorem i3045 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 131 := h.g12.c3045
theorem i3049 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 94 ∨ v 27 := h.g12.c3049
theorem i3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 95 ∨ v 34 := h.g12.c3050
theorem i3051 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 96 ∨ v 41 := h.g12.c3051
theorem i3052 (v : Nat → Prop) (h : Inputs v) : ¬ v 443 ∨ ¬ v 97 ∨ v 48 := h.g12.c3052
theorem i3053 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ v 98 := h.g12.c3053
theorem i3054 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 138 := h.g12.c3054
theorem i3058 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 101 ∨ v 27 := h.g12.c3058
theorem i3060 (v : Nat → Prop) (h : Inputs v) : ¬ v 444 ∨ ¬ v 103 ∨ v 41 := h.g12.c3060
theorem i3062 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 440 ∨ v 441 ∨ v 442 ∨ v 443 ∨ v 444 := h.g12.c3062
theorem i3063 (v : Nat → Prop) (h : Inputs v) : ¬ v 445 ∨ v 70 := h.g12.c3063
theorem i3072 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ v 77 := h.g12.c3072
theorem i3073 (v : Nat → Prop) (h : Inputs v) : ¬ v 446 ∨ ¬ v 118 := h.g12.c3073
theorem i3081 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ v 84 := h.g13.c3081
theorem i3082 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 125 := h.g13.c3082
theorem i3084 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 85 ∨ v 14 := h.g13.c3084
theorem i3085 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 86 ∨ v 21 := h.g13.c3085
theorem i3086 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 87 ∨ v 28 := h.g13.c3086
theorem i3087 (v : Nat → Prop) (h : Inputs v) : ¬ v 447 ∨ ¬ v 88 ∨ v 35 := h.g13.c3087
theorem i3090 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ v 91 := h.g13.c3090
theorem i3091 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ ¬ v 132 := h.g13.c3091
theorem i3094 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ ¬ v 93 ∨ v 21 := h.g13.c3094
theorem i3095 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ ¬ v 94 ∨ v 28 := h.g13.c3095
theorem i3096 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ ¬ v 95 ∨ v 35 := h.g13.c3096
theorem i3098 (v : Nat → Prop) (h : Inputs v) : ¬ v 448 ∨ ¬ v 97 ∨ v 49 := h.g13.c3098
theorem i3099 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ v 98 := h.g13.c3099
theorem i3100 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 139 := h.g13.c3100
theorem i3107 (v : Nat → Prop) (h : Inputs v) : ¬ v 449 ∨ ¬ v 104 ∨ v 49 := h.g13.c3107
theorem i3108 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 445 ∨ v 446 ∨ v 447 ∨ v 448 ∨ v 449 := h.g13.c3108
theorem i3109 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 := h.g13.c3109
theorem i3110 (v : Nat → Prop) (h : Inputs v) : v 450 ∨ v 451 ∨ v 452 ∨ v 453 ∨ v 454 := h.g13.c3110
theorem i3111 (v : Nat → Prop) (h : Inputs v) : v 455 ∨ v 456 ∨ v 457 ∨ v 458 ∨ v 459 := h.g13.c3111
theorem i3112 (v : Nat → Prop) (h : Inputs v) : ¬ v 455 ∨ v 106 := h.g13.c3112
theorem i3114 (v : Nat → Prop) (h : Inputs v) : ¬ v 456 ∨ v 113 := h.g13.c3114
theorem i3116 (v : Nat → Prop) (h : Inputs v) : ¬ v 457 ∨ v 120 := h.g13.c3116
theorem i3117 (v : Nat → Prop) (h : Inputs v) : ¬ v 457 ∨ v 417 := h.g13.c3117
theorem i3118 (v : Nat → Prop) (h : Inputs v) : ¬ v 458 ∨ v 127 := h.g13.c3118
theorem i3119 (v : Nat → Prop) (h : Inputs v) : ¬ v 458 ∨ v 418 := h.g13.c3119
theorem i3120 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ v 134 := h.g13.c3120
theorem i3121 (v : Nat → Prop) (h : Inputs v) : ¬ v 459 ∨ v 419 := h.g13.c3121
theorem i3122 (v : Nat → Prop) (h : Inputs v) : ¬ v 450 ∨ v 106 := h.g13.c3122
theorem i3130 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ v 113 := h.g13.c3130
theorem i3132 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 77 ∨ v 3 := h.g13.c3132
theorem i3133 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 114 ∨ v 6 := h.g13.c3133
theorem i3134 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 115 ∨ v 8 := h.g13.c3134
theorem i3135 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 116 ∨ v 10 := h.g13.c3135
theorem i3136 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 117 ∨ v 12 := h.g13.c3136
theorem i3137 (v : Nat → Prop) (h : Inputs v) : ¬ v 451 ∨ ¬ v 118 ∨ v 14 := h.g13.c3137
theorem i3138 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ v 120 := h.g13.c3138
theorem i3139 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 85 := h.g13.c3139
theorem i3142 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 122 ∨ v 8 := h.g13.c3142
theorem i3143 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 123 ∨ v 10 := h.g13.c3143
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 124 ∨ v 12 := h.g13.c3144
theorem i3145 (v : Nat → Prop) (h : Inputs v) : ¬ v 452 ∨ ¬ v 125 ∨ v 14 := h.g13.c3145
theorem i3146 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ v 127 := h.g13.c3146
theorem i3147 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 92 := h.g13.c3147
theorem i3149 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 128 ∨ v 6 := h.g13.c3149
theorem i3150 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 129 ∨ v 8 := h.g13.c3150
theorem i3151 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 130 ∨ v 10 := h.g13.c3151
theorem i3152 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 131 ∨ v 12 := h.g13.c3152
theorem i3153 (v : Nat → Prop) (h : Inputs v) : ¬ v 453 ∨ ¬ v 132 ∨ v 14 := h.g13.c3153
theorem i3154 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ v 134 := h.g13.c3154
theorem i3157 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 135 ∨ v 6 := h.g13.c3157
theorem i3158 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 136 ∨ v 8 := h.g13.c3158
theorem i3159 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 137 ∨ v 10 := h.g13.c3159
theorem i3160 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 138 ∨ v 12 := h.g13.c3160
theorem i3161 (v : Nat → Prop) (h : Inputs v) : ¬ v 454 ∨ ¬ v 139 ∨ v 14 := h.g13.c3161
theorem i3162 (v : Nat → Prop) (h : Inputs v) : ¬ v 460 ∨ v 106 := h.g13.c3162
theorem i3171 (v : Nat → Prop) (h : Inputs v) : ¬ v 461 ∨ v 113 := h.g13.c3171
theorem i3172 (v : Nat → Prop) (h : Inputs v) : ¬ v 461 ∨ ¬ v 77 := h.g13.c3172
theorem i3180 (v : Nat → Prop) (h : Inputs v) : ¬ v 462 ∨ v 120 := h.g13.c3180
theorem i3181 (v : Nat → Prop) (h : Inputs v) : ¬ v 462 ∨ ¬ v 84 := h.g13.c3181
theorem i3183 (v : Nat → Prop) (h : Inputs v) : ¬ v 462 ∨ ¬ v 85 ∨ v 3 := h.g13.c3183
theorem i3189 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ v 127 := h.g13.c3189
theorem i3194 (v : Nat → Prop) (h : Inputs v) : ¬ v 463 ∨ ¬ v 94 ∨ v 22 := h.g13.c3194
theorem i3198 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ v 134 := h.g13.c3198
theorem i3199 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 98 := h.g13.c3199
theorem i3205 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 103 ∨ v 36 := h.g13.c3205
theorem i3206 (v : Nat → Prop) (h : Inputs v) : ¬ v 464 ∨ ¬ v 104 ∨ v 43 := h.g13.c3206
theorem i3207 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 460 ∨ v 461 ∨ v 462 ∨ v 463 ∨ v 464 := h.g13.c3207
theorem i3208 (v : Nat → Prop) (h : Inputs v) : ¬ v 465 ∨ v 106 := h.g13.c3208
theorem i3217 (v : Nat → Prop) (h : Inputs v) : ¬ v 466 ∨ v 113 := h.g13.c3217
theorem i3218 (v : Nat → Prop) (h : Inputs v) : ¬ v 466 ∨ ¬ v 114 := h.g13.c3218
theorem i3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ v 120 := h.g13.c3226
theorem i3227 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ ¬ v 121 := h.g13.c3227
theorem i3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 467 ∨ ¬ v 86 ∨ v 17 := h.g13.c3230
theorem i3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ v 127 := h.g13.c3235
theorem i3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 128 := h.g13.c3236
theorem i3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 93 ∨ v 17 := h.g13.c3239
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 94 ∨ v 24 := h.g13.c3240
theorem i3242 (v : Nat → Prop) (h : Inputs v) : ¬ v 468 ∨ ¬ v 96 ∨ v 38 := h.g13.c3242
theorem i3244 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ v 134 := h.g13.c3244
theorem i3245 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 135 := h.g13.c3245
theorem i3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 100 ∨ v 17 := h.g14.c3248
theorem i3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 101 ∨ v 24 := h.g14.c3249
theorem i3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 102 ∨ v 31 := h.g14.c3250
theorem i3251 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 103 ∨ v 38 := h.g14.c3251
theorem i3252 (v : Nat → Prop) (h : Inputs v) : ¬ v 469 ∨ ¬ v 104 ∨ v 45 := h.g14.c3252
theorem i3253 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 465 ∨ v 466 ∨ v 467 ∨ v 468 ∨ v 469 := h.g14.c3253
theorem i3254 (v : Nat → Prop) (h : Inputs v) : ¬ v 470 ∨ v 106 := h.g14.c3254
theorem i3263 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ v 113 := h.g14.c3263
theorem i3264 (v : Nat → Prop) (h : Inputs v) : ¬ v 471 ∨ ¬ v 115 := h.g14.c3264
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ v 120 := h.g14.c3272
theorem i3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 122 := h.g14.c3273
theorem i3275 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 85 ∨ v 8 := h.g14.c3275
theorem i3277 (v : Nat → Prop) (h : Inputs v) : ¬ v 472 ∨ ¬ v 87 ∨ v 25 := h.g14.c3277
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ v 127 := h.g14.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 129 := h.g14.c3282
theorem i3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 94 ∨ v 25 := h.g14.c3286
theorem i3287 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 95 ∨ v 32 := h.g14.c3287
theorem i3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 96 ∨ v 39 := h.g14.c3288
theorem i3289 (v : Nat → Prop) (h : Inputs v) : ¬ v 473 ∨ ¬ v 97 ∨ v 46 := h.g14.c3289
theorem i3290 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ v 134 := h.g14.c3290
theorem i3291 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 136 := h.g14.c3291
theorem i3294 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 100 ∨ v 18 := h.g14.c3294
theorem i3297 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 103 ∨ v 39 := h.g14.c3297
theorem i3298 (v : Nat → Prop) (h : Inputs v) : ¬ v 474 ∨ ¬ v 104 ∨ v 46 := h.g14.c3298
theorem i3299 (v : Nat → Prop) (h : Inputs v) : v 8 ∨ v 470 ∨ v 471 ∨ v 472 ∨ v 473 ∨ v 474 := h.g14.c3299
theorem i3300 (v : Nat → Prop) (h : Inputs v) : ¬ v 475 ∨ v 106 := h.g14.c3300
theorem i3309 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ v 113 := h.g14.c3309
theorem i3310 (v : Nat → Prop) (h : Inputs v) : ¬ v 476 ∨ ¬ v 116 := h.g14.c3310
theorem i3318 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ v 120 := h.g14.c3318
theorem i3319 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 123 := h.g14.c3319
theorem i3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 477 ∨ ¬ v 88 ∨ v 33 := h.g14.c3324
theorem i3327 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ v 127 := h.g14.c3327
theorem i3328 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 130 := h.g14.c3328
theorem i3333 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 95 ∨ v 33 := h.g14.c3333
theorem i3334 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 96 ∨ v 40 := h.g14.c3334
theorem i3335 (v : Nat → Prop) (h : Inputs v) : ¬ v 478 ∨ ¬ v 97 ∨ v 47 := h.g14.c3335
theorem i3336 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ v 134 := h.g14.c3336
theorem i3337 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 137 := h.g14.c3337
theorem i3342 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 102 ∨ v 33 := h.g14.c3342
theorem i3343 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 103 ∨ v 40 := h.g14.c3343
theorem i3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 479 ∨ ¬ v 104 ∨ v 47 := h.g14.c3344
theorem i3345 (v : Nat → Prop) (h : Inputs v) : v 10 ∨ v 475 ∨ v 476 ∨ v 477 ∨ v 478 ∨ v 479 := h.g14.c3345
theorem i3346 (v : Nat → Prop) (h : Inputs v) : ¬ v 480 ∨ v 106 := h.g14.c3346
theorem i3355 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ v 113 := h.g14.c3355
theorem i3356 (v : Nat → Prop) (h : Inputs v) : ¬ v 481 ∨ ¬ v 117 := h.g14.c3356
theorem i3364 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ v 120 := h.g14.c3364
theorem i3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 124 := h.g14.c3365
theorem i3368 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 86 ∨ v 20 := h.g14.c3368
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 87 ∨ v 27 := h.g14.c3369
theorem i3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 88 ∨ v 34 := h.g14.c3370
theorem i3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 482 ∨ ¬ v 89 ∨ v 41 := h.g14.c3371
theorem i3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ v 127 := h.g14.c3373
theorem i3374 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 131 := h.g14.c3374
theorem i3378 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 94 ∨ v 27 := h.g14.c3378
theorem i3379 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 95 ∨ v 34 := h.g14.c3379
theorem i3380 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 96 ∨ v 41 := h.g14.c3380
theorem i3381 (v : Nat → Prop) (h : Inputs v) : ¬ v 483 ∨ ¬ v 97 ∨ v 48 := h.g14.c3381
theorem i3382 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ v 134 := h.g14.c3382
theorem i3383 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 138 := h.g14.c3383
theorem i3389 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 103 ∨ v 41 := h.g14.c3389
theorem i3390 (v : Nat → Prop) (h : Inputs v) : ¬ v 484 ∨ ¬ v 104 ∨ v 48 := h.g14.c3390
theorem i3391 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 480 ∨ v 481 ∨ v 482 ∨ v 483 ∨ v 484 := h.g14.c3391
theorem i3392 (v : Nat → Prop) (h : Inputs v) : ¬ v 485 ∨ v 106 := h.g14.c3392
theorem i3401 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ v 113 := h.g14.c3401
theorem i3402 (v : Nat → Prop) (h : Inputs v) : ¬ v 486 ∨ ¬ v 118 := h.g14.c3402
theorem i3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ v 120 := h.g14.c3410
theorem i3411 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 125 := h.g14.c3411
theorem i3413 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 85 ∨ v 14 := h.g14.c3413
theorem i3414 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 86 ∨ v 21 := h.g14.c3414
theorem i3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 87 ∨ v 28 := h.g14.c3415
theorem i3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 487 ∨ ¬ v 88 ∨ v 35 := h.g14.c3416
theorem i3419 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ v 127 := h.g14.c3419
theorem i3420 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 132 := h.g14.c3420
theorem i3423 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 93 ∨ v 21 := h.g14.c3423
theorem i3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 94 ∨ v 28 := h.g14.c3424
theorem i3425 (v : Nat → Prop) (h : Inputs v) : ¬ v 488 ∨ ¬ v 95 ∨ v 35 := h.g14.c3425
theorem i3428 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ v 134 := h.g14.c3428
theorem i3429 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ ¬ v 139 := h.g14.c3429
theorem i3436 (v : Nat → Prop) (h : Inputs v) : ¬ v 489 ∨ ¬ v 104 ∨ v 49 := h.g14.c3436
theorem i3437 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 485 ∨ v 486 ∨ v 487 ∨ v 488 ∨ v 489 := h.g14.c3437
theorem i3438 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 := h.g15.c3438
theorem i3439 (v : Nat → Prop) (h : Inputs v) : v 490 ∨ v 491 ∨ v 492 ∨ v 493 ∨ v 494 := h.g15.c3439
theorem i3440 (v : Nat → Prop) (h : Inputs v) : v 495 ∨ v 496 ∨ v 497 ∨ v 498 ∨ v 499 := h.g15.c3440
theorem i3441 (v : Nat → Prop) (h : Inputs v) : ¬ v 495 ∨ v 107 := h.g15.c3441
theorem i3443 (v : Nat → Prop) (h : Inputs v) : ¬ v 496 ∨ v 114 := h.g15.c3443
theorem i3445 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ v 121 := h.g15.c3445
theorem i3446 (v : Nat → Prop) (h : Inputs v) : ¬ v 497 ∨ v 417 := h.g15.c3446
theorem i3447 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ v 128 := h.g15.c3447
theorem i3448 (v : Nat → Prop) (h : Inputs v) : ¬ v 498 ∨ v 418 := h.g15.c3448
theorem i3449 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ v 135 := h.g15.c3449
theorem i3450 (v : Nat → Prop) (h : Inputs v) : ¬ v 499 ∨ v 419 := h.g15.c3450
theorem i3451 (v : Nat → Prop) (h : Inputs v) : ¬ v 490 ∨ v 107 := h.g15.c3451
theorem i3459 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ v 114 := h.g15.c3459
theorem i3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 77 ∨ v 15 := h.g15.c3461
theorem i3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 113 ∨ v 16 := h.g15.c3462
theorem i3463 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 115 ∨ v 18 := h.g15.c3463
theorem i3464 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 116 ∨ v 19 := h.g15.c3464
theorem i3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 117 ∨ v 20 := h.g15.c3465
theorem i3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 491 ∨ ¬ v 118 ∨ v 21 := h.g15.c3466
theorem i3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ v 121 := h.g15.c3467
theorem i3468 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 86 := h.g15.c3468
theorem i3469 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 84 ∨ v 15 := h.g15.c3469
theorem i3472 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 123 ∨ v 19 := h.g15.c3472
theorem i3473 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 124 ∨ v 20 := h.g15.c3473
theorem i3474 (v : Nat → Prop) (h : Inputs v) : ¬ v 492 ∨ ¬ v 125 ∨ v 21 := h.g15.c3474
theorem i3475 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ v 128 := h.g15.c3475
theorem i3476 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 93 := h.g15.c3476
theorem i3477 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 91 ∨ v 15 := h.g15.c3477
theorem i3478 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 127 ∨ v 16 := h.g15.c3478
theorem i3479 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 129 ∨ v 18 := h.g15.c3479
theorem i3480 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 130 ∨ v 19 := h.g15.c3480
theorem i3481 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 131 ∨ v 20 := h.g15.c3481
theorem i3482 (v : Nat → Prop) (h : Inputs v) : ¬ v 493 ∨ ¬ v 132 ∨ v 21 := h.g15.c3482
theorem i3483 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ v 135 := h.g15.c3483
theorem i3484 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 100 := h.g15.c3484
theorem i3485 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 98 ∨ v 15 := h.g15.c3485
theorem i3488 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 137 ∨ v 19 := h.g15.c3488
theorem i3489 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 138 ∨ v 20 := h.g15.c3489
theorem i3490 (v : Nat → Prop) (h : Inputs v) : ¬ v 494 ∨ ¬ v 139 ∨ v 21 := h.g15.c3490
theorem i3491 (v : Nat → Prop) (h : Inputs v) : ¬ v 500 ∨ v 107 := h.g15.c3491
theorem i3500 (v : Nat → Prop) (h : Inputs v) : ¬ v 501 ∨ v 114 := h.g15.c3500
theorem i3501 (v : Nat → Prop) (h : Inputs v) : ¬ v 501 ∨ ¬ v 77 := h.g15.c3501
theorem i3509 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ v 121 := h.g15.c3509
theorem i3510 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ ¬ v 84 := h.g15.c3510
theorem i3512 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ ¬ v 85 ∨ v 3 := h.g15.c3512
theorem i3513 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ ¬ v 86 ∨ v 15 := h.g15.c3513
theorem i3514 (v : Nat → Prop) (h : Inputs v) : ¬ v 502 ∨ ¬ v 87 ∨ v 22 := h.g15.c3514
theorem i3518 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ v 128 := h.g15.c3518
theorem i3519 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 91 := h.g15.c3519
theorem i3523 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 94 ∨ v 22 := h.g15.c3523
theorem i3524 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 95 ∨ v 29 := h.g15.c3524
theorem i3525 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 96 ∨ v 36 := h.g15.c3525
theorem i3526 (v : Nat → Prop) (h : Inputs v) : ¬ v 503 ∨ ¬ v 97 ∨ v 43 := h.g15.c3526
theorem i3527 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ v 135 := h.g15.c3527
theorem i3528 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 98 := h.g15.c3528
theorem i3531 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 100 ∨ v 15 := h.g15.c3531
theorem i3534 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 103 ∨ v 36 := h.g15.c3534
theorem i3535 (v : Nat → Prop) (h : Inputs v) : ¬ v 504 ∨ ¬ v 104 ∨ v 43 := h.g15.c3535
theorem i3536 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 500 ∨ v 501 ∨ v 502 ∨ v 503 ∨ v 504 := h.g15.c3536
theorem i3537 (v : Nat → Prop) (h : Inputs v) : ¬ v 505 ∨ v 107 := h.g15.c3537
theorem i3546 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ v 114 := h.g15.c3546
theorem i3547 (v : Nat → Prop) (h : Inputs v) : ¬ v 506 ∨ ¬ v 113 := h.g15.c3547
theorem i3555 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ v 121 := h.g15.c3555
theorem i3556 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 120 := h.g15.c3556
theorem i3559 (v : Nat → Prop) (h : Inputs v) : ¬ v 507 ∨ ¬ v 86 ∨ v 16 := h.g15.c3559
theorem i3564 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ v 128 := h.g15.c3564
theorem i3565 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 127 := h.g15.c3565
theorem i3568 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 93 ∨ v 16 := h.g15.c3568
theorem i3569 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 94 ∨ v 23 := h.g15.c3569
theorem i3570 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 95 ∨ v 30 := h.g15.c3570
theorem i3571 (v : Nat → Prop) (h : Inputs v) : ¬ v 508 ∨ ¬ v 96 ∨ v 37 := h.g15.c3571
theorem i3573 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ v 135 := h.g15.c3573
theorem i3574 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 134 := h.g15.c3574
theorem i3578 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 101 ∨ v 23 := h.g15.c3578
theorem i3580 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 103 ∨ v 37 := h.g15.c3580
theorem i3581 (v : Nat → Prop) (h : Inputs v) : ¬ v 509 ∨ ¬ v 104 ∨ v 44 := h.g15.c3581
theorem i3582 (v : Nat → Prop) (h : Inputs v) : v 16 ∨ v 505 ∨ v 506 ∨ v 507 ∨ v 508 ∨ v 509 := h.g15.c3582
theorem i3583 (v : Nat → Prop) (h : Inputs v) : ¬ v 510 ∨ v 107 := h.g15.c3583
theorem i3592 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ v 114 := h.g15.c3592
theorem i3593 (v : Nat → Prop) (h : Inputs v) : ¬ v 511 ∨ ¬ v 115 := h.g15.c3593
theorem i3601 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ v 121 := h.g16.c3601
theorem i3602 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 122 := h.g16.c3602
theorem i3606 (v : Nat → Prop) (h : Inputs v) : ¬ v 512 ∨ ¬ v 87 ∨ v 25 := h.g16.c3606
theorem i3610 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ v 128 := h.g16.c3610
theorem i3611 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 129 := h.g16.c3611
theorem i3615 (v : Nat → Prop) (h : Inputs v) : ¬ v 513 ∨ ¬ v 94 ∨ v 25 := h.g16.c3615
theorem i3619 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ v 135 := h.g16.c3619
theorem i3620 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 136 := h.g16.c3620
theorem i3623 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 100 ∨ v 18 := h.g16.c3623
theorem i3626 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 103 ∨ v 39 := h.g16.c3626
theorem i3627 (v : Nat → Prop) (h : Inputs v) : ¬ v 514 ∨ ¬ v 104 ∨ v 46 := h.g16.c3627
theorem i3628 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 510 ∨ v 511 ∨ v 512 ∨ v 513 ∨ v 514 := h.g16.c3628
theorem i3629 (v : Nat → Prop) (h : Inputs v) : ¬ v 515 ∨ v 107 := h.g16.c3629
theorem i3638 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ v 114 := h.g16.c3638
theorem i3639 (v : Nat → Prop) (h : Inputs v) : ¬ v 516 ∨ ¬ v 116 := h.g16.c3639
theorem i3647 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ v 121 := h.g16.c3647
theorem i3648 (v : Nat → Prop) (h : Inputs v) : ¬ v 517 ∨ ¬ v 123 := h.g16.c3648
theorem i3656 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ v 128 := h.g16.c3656
theorem i3662 (v : Nat → Prop) (h : Inputs v) : ¬ v 518 ∨ ¬ v 95 ∨ v 33 := h.g16.c3662
theorem i3665 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ v 135 := h.g16.c3665
theorem i3666 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 137 := h.g16.c3666
theorem i3671 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 102 ∨ v 33 := h.g16.c3671
theorem i3672 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 103 ∨ v 40 := h.g16.c3672
theorem i3673 (v : Nat → Prop) (h : Inputs v) : ¬ v 519 ∨ ¬ v 104 ∨ v 47 := h.g16.c3673
theorem i3674 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 515 ∨ v 516 ∨ v 517 ∨ v 518 ∨ v 519 := h.g16.c3674
theorem i3675 (v : Nat → Prop) (h : Inputs v) : ¬ v 520 ∨ v 107 := h.g16.c3675
theorem i3684 (v : Nat → Prop) (h : Inputs v) : ¬ v 521 ∨ v 114 := h.g16.c3684
theorem i3685 (v : Nat → Prop) (h : Inputs v) : ¬ v 521 ∨ ¬ v 117 := h.g16.c3685
theorem i3693 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ v 121 := h.g16.c3693
theorem i3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ ¬ v 124 := h.g16.c3694
theorem i3697 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ ¬ v 86 ∨ v 20 := h.g16.c3697
theorem i3698 (v : Nat → Prop) (h : Inputs v) : ¬ v 522 ∨ ¬ v 87 ∨ v 27 := h.g16.c3698
theorem i3702 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ v 128 := h.g16.c3702
theorem i3703 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ ¬ v 131 := h.g16.c3703
theorem i3707 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ ¬ v 94 ∨ v 27 := h.g16.c3707
theorem i3709 (v : Nat → Prop) (h : Inputs v) : ¬ v 523 ∨ ¬ v 96 ∨ v 41 := h.g16.c3709
theorem i3711 (v : Nat → Prop) (h : Inputs v) : ¬ v 524 ∨ v 135 := h.g16.c3711
theorem i3712 (v : Nat → Prop) (h : Inputs v) : ¬ v 524 ∨ ¬ v 138 := h.g16.c3712
theorem i3718 (v : Nat → Prop) (h : Inputs v) : ¬ v 524 ∨ ¬ v 103 ∨ v 41 := h.g16.c3718
theorem i3720 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 520 ∨ v 521 ∨ v 522 ∨ v 523 ∨ v 524 := h.g16.c3720
theorem i3721 (v : Nat → Prop) (h : Inputs v) : ¬ v 525 ∨ v 107 := h.g16.c3721
theorem i3730 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ v 114 := h.g16.c3730
theorem i3731 (v : Nat → Prop) (h : Inputs v) : ¬ v 526 ∨ ¬ v 118 := h.g16.c3731
theorem i3739 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ v 121 := h.g16.c3739
theorem i3740 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 125 := h.g16.c3740
theorem i3743 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 86 ∨ v 21 := h.g16.c3743
theorem i3745 (v : Nat → Prop) (h : Inputs v) : ¬ v 527 ∨ ¬ v 88 ∨ v 35 := h.g16.c3745
theorem i3748 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ v 128 := h.g16.c3748
theorem i3749 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 132 := h.g16.c3749
theorem i3752 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 93 ∨ v 21 := h.g16.c3752
theorem i3753 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 94 ∨ v 28 := h.g16.c3753
theorem i3754 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 95 ∨ v 35 := h.g16.c3754
theorem i3756 (v : Nat → Prop) (h : Inputs v) : ¬ v 528 ∨ ¬ v 97 ∨ v 49 := h.g16.c3756
theorem i3757 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ v 135 := h.g16.c3757
theorem i3758 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ ¬ v 139 := h.g16.c3758
theorem i3761 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ ¬ v 100 ∨ v 21 := h.g16.c3761
theorem i3765 (v : Nat → Prop) (h : Inputs v) : ¬ v 529 ∨ ¬ v 104 ∨ v 49 := h.g16.c3765
theorem i3766 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 525 ∨ v 526 ∨ v 527 ∨ v 528 ∨ v 529 := h.g16.c3766
theorem i3767 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 := h.g16.c3767
theorem i3768 (v : Nat → Prop) (h : Inputs v) : v 530 ∨ v 531 ∨ v 532 ∨ v 533 ∨ v 534 := h.g16.c3768
theorem i3769 (v : Nat → Prop) (h : Inputs v) : v 535 ∨ v 536 ∨ v 537 ∨ v 538 ∨ v 539 := h.g16.c3769
theorem i3770 (v : Nat → Prop) (h : Inputs v) : ¬ v 535 ∨ v 108 := h.g16.c3770
theorem i3772 (v : Nat → Prop) (h : Inputs v) : ¬ v 536 ∨ v 115 := h.g16.c3772
theorem i3774 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ v 122 := h.g16.c3774
theorem i3775 (v : Nat → Prop) (h : Inputs v) : ¬ v 537 ∨ v 417 := h.g16.c3775
theorem i3776 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ v 129 := h.g16.c3776
theorem i3777 (v : Nat → Prop) (h : Inputs v) : ¬ v 538 ∨ v 418 := h.g16.c3777
theorem i3778 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 136 := h.g16.c3778
theorem i3779 (v : Nat → Prop) (h : Inputs v) : ¬ v 539 ∨ v 419 := h.g16.c3779
theorem i3780 (v : Nat → Prop) (h : Inputs v) : ¬ v 530 ∨ v 108 := h.g16.c3780
theorem i3788 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ v 115 := h.g16.c3788
theorem i3790 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 77 ∨ v 22 := h.g16.c3790
theorem i3791 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 113 ∨ v 23 := h.g16.c3791
theorem i3792 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 114 ∨ v 24 := h.g16.c3792
theorem i3793 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 116 ∨ v 26 := h.g16.c3793
theorem i3794 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 117 ∨ v 27 := h.g16.c3794
theorem i3795 (v : Nat → Prop) (h : Inputs v) : ¬ v 531 ∨ ¬ v 118 ∨ v 28 := h.g16.c3795
theorem i3796 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ v 122 := h.g16.c3796
theorem i3797 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 87 := h.g16.c3797
theorem i3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 84 ∨ v 22 := h.g16.c3798
theorem i3799 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 120 ∨ v 23 := h.g17.c3799
theorem i3800 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 121 ∨ v 24 := h.g17.c3800
theorem i3802 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 124 ∨ v 27 := h.g17.c3802
theorem i3803 (v : Nat → Prop) (h : Inputs v) : ¬ v 532 ∨ ¬ v 125 ∨ v 28 := h.g17.c3803
theorem i3804 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ v 129 := h.g17.c3804
theorem i3805 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 94 := h.g17.c3805
theorem i3806 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 91 ∨ v 22 := h.g17.c3806
theorem i3807 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 127 ∨ v 23 := h.g17.c3807
theorem i3808 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 128 ∨ v 24 := h.g17.c3808
theorem i3810 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 131 ∨ v 27 := h.g17.c3810
theorem i3811 (v : Nat → Prop) (h : Inputs v) : ¬ v 533 ∨ ¬ v 132 ∨ v 28 := h.g17.c3811
theorem i3812 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ v 136 := h.g17.c3812
theorem i3813 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 101 := h.g17.c3813
theorem i3814 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 98 ∨ v 22 := h.g17.c3814
theorem i3815 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 134 ∨ v 23 := h.g17.c3815
theorem i3816 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 135 ∨ v 24 := h.g17.c3816
theorem i3817 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 137 ∨ v 26 := h.g17.c3817
theorem i3818 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 138 ∨ v 27 := h.g17.c3818
theorem i3819 (v : Nat → Prop) (h : Inputs v) : ¬ v 534 ∨ ¬ v 139 ∨ v 28 := h.g17.c3819
theorem i3820 (v : Nat → Prop) (h : Inputs v) : ¬ v 540 ∨ v 108 := h.g17.c3820
theorem i3829 (v : Nat → Prop) (h : Inputs v) : ¬ v 541 ∨ v 115 := h.g17.c3829
theorem i3830 (v : Nat → Prop) (h : Inputs v) : ¬ v 541 ∨ ¬ v 77 := h.g17.c3830
theorem i3838 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ v 122 := h.g17.c3838
theorem i3839 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 84 := h.g17.c3839
theorem i3840 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 57 ∨ v 1 := h.g17.c3840
theorem i3841 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 85 ∨ v 3 := h.g17.c3841
theorem i3842 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 86 ∨ v 15 := h.g17.c3842
theorem i3843 (v : Nat → Prop) (h : Inputs v) : ¬ v 542 ∨ ¬ v 87 ∨ v 22 := h.g17.c3843
theorem i3847 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ v 129 := h.g17.c3847
theorem i3848 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 91 := h.g17.c3848
theorem i3852 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 94 ∨ v 22 := h.g17.c3852
theorem i3853 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 95 ∨ v 29 := h.g17.c3853
theorem i3854 (v : Nat → Prop) (h : Inputs v) : ¬ v 543 ∨ ¬ v 96 ∨ v 36 := h.g17.c3854
theorem i3856 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ v 136 := h.g17.c3856
theorem i3857 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 98 := h.g17.c3857
theorem i3860 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 100 ∨ v 15 := h.g17.c3860
theorem i3861 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 101 ∨ v 22 := h.g17.c3861
theorem i3862 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 102 ∨ v 29 := h.g17.c3862
theorem i3863 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 103 ∨ v 36 := h.g17.c3863
theorem i3864 (v : Nat → Prop) (h : Inputs v) : ¬ v 544 ∨ ¬ v 104 ∨ v 43 := h.g17.c3864
theorem i3865 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 540 ∨ v 541 ∨ v 542 ∨ v 543 ∨ v 544 := h.g17.c3865
theorem i3866 (v : Nat → Prop) (h : Inputs v) : ¬ v 545 ∨ v 108 := h.g17.c3866
theorem i3875 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ v 115 := h.g17.c3875
theorem i3876 (v : Nat → Prop) (h : Inputs v) : ¬ v 546 ∨ ¬ v 113 := h.g17.c3876
theorem i3884 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ v 122 := h.g17.c3884
theorem i3885 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 120 := h.g17.c3885
theorem i3887 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 85 ∨ v 4 := h.g17.c3887
theorem i3888 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 86 ∨ v 16 := h.g17.c3888
theorem i3889 (v : Nat → Prop) (h : Inputs v) : ¬ v 547 ∨ ¬ v 87 ∨ v 23 := h.g17.c3889
theorem i3893 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ v 129 := h.g17.c3893
theorem i3894 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 127 := h.g17.c3894
theorem i3898 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 94 ∨ v 23 := h.g17.c3898
theorem i3900 (v : Nat → Prop) (h : Inputs v) : ¬ v 548 ∨ ¬ v 96 ∨ v 37 := h.g17.c3900
theorem i3902 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ v 136 := h.g17.c3902
theorem i3903 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 134 := h.g17.c3903
theorem i3906 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 100 ∨ v 16 := h.g17.c3906
theorem i3907 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 101 ∨ v 23 := h.g17.c3907
theorem i3909 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 103 ∨ v 37 := h.g17.c3909
theorem i3910 (v : Nat → Prop) (h : Inputs v) : ¬ v 549 ∨ ¬ v 104 ∨ v 44 := h.g17.c3910
theorem i3911 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 545 ∨ v 546 ∨ v 547 ∨ v 548 ∨ v 549 := h.g17.c3911
theorem i3912 (v : Nat → Prop) (h : Inputs v) : ¬ v 550 ∨ v 108 := h.g17.c3912
theorem i3921 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ v 115 := h.g17.c3921
theorem i3922 (v : Nat → Prop) (h : Inputs v) : ¬ v 551 ∨ ¬ v 114 := h.g17.c3922
theorem i3930 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ v 122 := h.g17.c3930
theorem i3934 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 86 ∨ v 17 := h.g17.c3934
theorem i3935 (v : Nat → Prop) (h : Inputs v) : ¬ v 552 ∨ ¬ v 87 ∨ v 24 := h.g17.c3935
theorem i3939 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ v 129 := h.g17.c3939
theorem i3940 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ ¬ v 128 := h.g17.c3940
theorem i3944 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ ¬ v 94 ∨ v 24 := h.g17.c3944
theorem i3947 (v : Nat → Prop) (h : Inputs v) : ¬ v 553 ∨ ¬ v 97 ∨ v 45 := h.g17.c3947
theorem i3948 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ v 136 := h.g17.c3948
theorem i3949 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 135 := h.g17.c3949
theorem i3952 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 100 ∨ v 17 := h.g17.c3952
theorem i3954 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 102 ∨ v 31 := h.g17.c3954
theorem i3955 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 103 ∨ v 38 := h.g17.c3955
theorem i3956 (v : Nat → Prop) (h : Inputs v) : ¬ v 554 ∨ ¬ v 104 ∨ v 45 := h.g17.c3956
theorem i3957 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 550 ∨ v 551 ∨ v 552 ∨ v 553 ∨ v 554 := h.g17.c3957
theorem i3958 (v : Nat → Prop) (h : Inputs v) : ¬ v 555 ∨ v 108 := h.g17.c3958
theorem i3968 (v : Nat → Prop) (h : Inputs v) : ¬ v 556 ∨ ¬ v 116 := h.g17.c3968
theorem i3976 (v : Nat → Prop) (h : Inputs v) : ¬ v 557 ∨ v 122 := h.g17.c3976
theorem i3977 (v : Nat → Prop) (h : Inputs v) : ¬ v 557 ∨ ¬ v 123 := h.g18.c3977
theorem i3985 (v : Nat → Prop) (h : Inputs v) : ¬ v 558 ∨ v 129 := h.g18.c3985
theorem i3991 (v : Nat → Prop) (h : Inputs v) : ¬ v 558 ∨ ¬ v 95 ∨ v 33 := h.g18.c3991
theorem i3994 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ v 136 := h.g18.c3994
theorem i3995 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ ¬ v 137 := h.g18.c3995
theorem i3999 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ ¬ v 101 ∨ v 26 := h.g18.c3999
theorem i4000 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ ¬ v 102 ∨ v 33 := h.g18.c4000
theorem i4002 (v : Nat → Prop) (h : Inputs v) : ¬ v 559 ∨ ¬ v 104 ∨ v 47 := h.g18.c4002
theorem i4003 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 555 ∨ v 556 ∨ v 557 ∨ v 558 ∨ v 559 := h.g18.c4003
theorem i4004 (v : Nat → Prop) (h : Inputs v) : ¬ v 560 ∨ v 108 := h.g18.c4004
theorem i4013 (v : Nat → Prop) (h : Inputs v) : ¬ v 561 ∨ v 115 := h.g18.c4013
theorem i4014 (v : Nat → Prop) (h : Inputs v) : ¬ v 561 ∨ ¬ v 117 := h.g18.c4014
theorem i4022 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ v 122 := h.g18.c4022
theorem i4023 (v : Nat → Prop) (h : Inputs v) : ¬ v 562 ∨ ¬ v 124 := h.g18.c4023
theorem i4031 (v : Nat → Prop) (h : Inputs v) : ¬ v 563 ∨ v 129 := h.g18.c4031
theorem i4032 (v : Nat → Prop) (h : Inputs v) : ¬ v 563 ∨ ¬ v 131 := h.g18.c4032
theorem i4036 (v : Nat → Prop) (h : Inputs v) : ¬ v 563 ∨ ¬ v 94 ∨ v 27 := h.g18.c4036
theorem i4038 (v : Nat → Prop) (h : Inputs v) : ¬ v 563 ∨ ¬ v 96 ∨ v 41 := h.g18.c4038
theorem i4040 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ v 136 := h.g18.c4040
theorem i4041 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ ¬ v 138 := h.g18.c4041
theorem i4045 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ ¬ v 101 ∨ v 27 := h.g18.c4045
theorem i4047 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ ¬ v 103 ∨ v 41 := h.g18.c4047
theorem i4048 (v : Nat → Prop) (h : Inputs v) : ¬ v 564 ∨ ¬ v 104 ∨ v 48 := h.g18.c4048
theorem i4049 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 560 ∨ v 561 ∨ v 562 ∨ v 563 ∨ v 564 := h.g18.c4049
theorem i4050 (v : Nat → Prop) (h : Inputs v) : ¬ v 565 ∨ v 108 := h.g18.c4050
theorem i4059 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ v 115 := h.g18.c4059
theorem i4060 (v : Nat → Prop) (h : Inputs v) : ¬ v 566 ∨ ¬ v 118 := h.g18.c4060
theorem i4068 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ v 122 := h.g18.c4068
theorem i4069 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 125 := h.g18.c4069
theorem i4070 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 57 ∨ v 13 := h.g18.c4070
theorem i4071 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 85 ∨ v 14 := h.g18.c4071
theorem i4072 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 86 ∨ v 21 := h.g18.c4072
theorem i4073 (v : Nat → Prop) (h : Inputs v) : ¬ v 567 ∨ ¬ v 87 ∨ v 28 := h.g18.c4073
theorem i4077 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ v 129 := h.g18.c4077
theorem i4078 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ ¬ v 132 := h.g18.c4078
theorem i4082 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ ¬ v 94 ∨ v 28 := h.g18.c4082
theorem i4085 (v : Nat → Prop) (h : Inputs v) : ¬ v 568 ∨ ¬ v 97 ∨ v 49 := h.g18.c4085
theorem i4086 (v : Nat → Prop) (h : Inputs v) : ¬ v 569 ∨ v 136 := h.g18.c4086
theorem i4087 (v : Nat → Prop) (h : Inputs v) : ¬ v 569 ∨ ¬ v 139 := h.g18.c4087
theorem i4094 (v : Nat → Prop) (h : Inputs v) : ¬ v 569 ∨ ¬ v 104 ∨ v 49 := h.g18.c4094
theorem i4095 (v : Nat → Prop) (h : Inputs v) : v 28 ∨ v 565 ∨ v 566 ∨ v 567 ∨ v 568 ∨ v 569 := h.g18.c4095
theorem i4096 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 := h.g18.c4096
theorem i4097 (v : Nat → Prop) (h : Inputs v) : v 570 ∨ v 571 ∨ v 572 ∨ v 573 ∨ v 574 := h.g18.c4097
theorem i4098 (v : Nat → Prop) (h : Inputs v) : v 575 ∨ v 576 ∨ v 577 ∨ v 578 ∨ v 579 := h.g18.c4098
theorem i4099 (v : Nat → Prop) (h : Inputs v) : ¬ v 575 ∨ v 109 := h.g18.c4099
theorem i4101 (v : Nat → Prop) (h : Inputs v) : ¬ v 576 ∨ v 116 := h.g18.c4101
theorem i4103 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ v 123 := h.g18.c4103
theorem i4104 (v : Nat → Prop) (h : Inputs v) : ¬ v 577 ∨ v 417 := h.g18.c4104
theorem i4105 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 130 := h.g18.c4105
theorem i4106 (v : Nat → Prop) (h : Inputs v) : ¬ v 578 ∨ v 418 := h.g18.c4106
theorem i4107 (v : Nat → Prop) (h : Inputs v) : ¬ v 579 ∨ v 137 := h.g18.c4107
theorem i4108 (v : Nat → Prop) (h : Inputs v) : ¬ v 579 ∨ v 419 := h.g18.c4108
theorem i4109 (v : Nat → Prop) (h : Inputs v) : ¬ v 570 ∨ v 109 := h.g18.c4109
theorem i4117 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ v 116 := h.g18.c4117
theorem i4119 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 77 ∨ v 29 := h.g18.c4119
theorem i4120 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 113 ∨ v 30 := h.g18.c4120
theorem i4121 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 114 ∨ v 31 := h.g18.c4121
theorem i4122 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 115 ∨ v 32 := h.g18.c4122
theorem i4123 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 117 ∨ v 34 := h.g18.c4123
theorem i4124 (v : Nat → Prop) (h : Inputs v) : ¬ v 571 ∨ ¬ v 118 ∨ v 35 := h.g18.c4124
theorem i4125 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ v 123 := h.g18.c4125
theorem i4126 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 88 := h.g18.c4126
theorem i4127 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 84 ∨ v 29 := h.g18.c4127
theorem i4128 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 120 ∨ v 30 := h.g18.c4128
theorem i4129 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 121 ∨ v 31 := h.g18.c4129
theorem i4130 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 122 ∨ v 32 := h.g18.c4130
theorem i4131 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 124 ∨ v 34 := h.g18.c4131
theorem i4132 (v : Nat → Prop) (h : Inputs v) : ¬ v 572 ∨ ¬ v 125 ∨ v 35 := h.g18.c4132
theorem i4133 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ v 130 := h.g18.c4133
theorem i4134 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 95 := h.g18.c4134
theorem i4135 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 91 ∨ v 29 := h.g18.c4135
theorem i4136 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 127 ∨ v 30 := h.g18.c4136
theorem i4137 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 128 ∨ v 31 := h.g18.c4137
theorem i4138 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 129 ∨ v 32 := h.g18.c4138
theorem i4139 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 131 ∨ v 34 := h.g18.c4139
theorem i4140 (v : Nat → Prop) (h : Inputs v) : ¬ v 573 ∨ ¬ v 132 ∨ v 35 := h.g18.c4140
theorem i4141 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ v 137 := h.g18.c4141
theorem i4142 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 102 := h.g18.c4142
theorem i4143 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 98 ∨ v 29 := h.g18.c4143
theorem i4144 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 134 ∨ v 30 := h.g18.c4144
theorem i4145 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 135 ∨ v 31 := h.g19.c4145
theorem i4147 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 138 ∨ v 34 := h.g19.c4147
theorem i4148 (v : Nat → Prop) (h : Inputs v) : ¬ v 574 ∨ ¬ v 139 ∨ v 35 := h.g19.c4148
theorem i4149 (v : Nat → Prop) (h : Inputs v) : ¬ v 580 ∨ v 109 := h.g19.c4149
theorem i4158 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ v 116 := h.g19.c4158
theorem i4159 (v : Nat → Prop) (h : Inputs v) : ¬ v 581 ∨ ¬ v 77 := h.g19.c4159
theorem i4167 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ v 123 := h.g19.c4167
theorem i4168 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 84 := h.g19.c4168
theorem i4169 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 57 ∨ v 1 := h.g19.c4169
theorem i4170 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 85 ∨ v 3 := h.g19.c4170
theorem i4171 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 86 ∨ v 15 := h.g19.c4171
theorem i4172 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 87 ∨ v 22 := h.g19.c4172
theorem i4173 (v : Nat → Prop) (h : Inputs v) : ¬ v 582 ∨ ¬ v 88 ∨ v 29 := h.g19.c4173
theorem i4176 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ v 130 := h.g19.c4176
theorem i4177 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ ¬ v 91 := h.g19.c4177
theorem i4183 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ ¬ v 96 ∨ v 36 := h.g19.c4183
theorem i4184 (v : Nat → Prop) (h : Inputs v) : ¬ v 583 ∨ ¬ v 97 ∨ v 43 := h.g19.c4184
theorem i4185 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ v 137 := h.g19.c4185
theorem i4186 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 98 := h.g19.c4186
theorem i4192 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 103 ∨ v 36 := h.g19.c4192
theorem i4193 (v : Nat → Prop) (h : Inputs v) : ¬ v 584 ∨ ¬ v 104 ∨ v 43 := h.g19.c4193
theorem i4194 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 580 ∨ v 581 ∨ v 582 ∨ v 583 ∨ v 584 := h.g19.c4194
theorem i4195 (v : Nat → Prop) (h : Inputs v) : ¬ v 585 ∨ v 109 := h.g19.c4195
theorem i4204 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ v 116 := h.g19.c4204
theorem i4205 (v : Nat → Prop) (h : Inputs v) : ¬ v 586 ∨ ¬ v 113 := h.g19.c4205
theorem i4213 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ v 123 := h.g19.c4213
theorem i4214 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ ¬ v 120 := h.g19.c4214
theorem i4216 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ ¬ v 85 ∨ v 4 := h.g19.c4216
theorem i4217 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ ¬ v 86 ∨ v 16 := h.g19.c4217
theorem i4218 (v : Nat → Prop) (h : Inputs v) : ¬ v 587 ∨ ¬ v 87 ∨ v 23 := h.g19.c4218
theorem i4222 (v : Nat → Prop) (h : Inputs v) : ¬ v 588 ∨ v 130 := h.g19.c4222
theorem i4223 (v : Nat → Prop) (h : Inputs v) : ¬ v 588 ∨ ¬ v 127 := h.g19.c4223
theorem i4231 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ v 137 := h.g19.c4231
theorem i4232 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 134 := h.g19.c4232
theorem i4238 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 103 ∨ v 37 := h.g19.c4238
theorem i4239 (v : Nat → Prop) (h : Inputs v) : ¬ v 589 ∨ ¬ v 104 ∨ v 44 := h.g19.c4239
theorem i4240 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 585 ∨ v 586 ∨ v 587 ∨ v 588 ∨ v 589 := h.g19.c4240
theorem i4241 (v : Nat → Prop) (h : Inputs v) : ¬ v 590 ∨ v 109 := h.g19.c4241
theorem i4250 (v : Nat → Prop) (h : Inputs v) : ¬ v 591 ∨ v 116 := h.g19.c4250
theorem i4251 (v : Nat → Prop) (h : Inputs v) : ¬ v 591 ∨ ¬ v 114 := h.g19.c4251
theorem i4259 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ v 123 := h.g19.c4259
theorem i4263 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ ¬ v 86 ∨ v 17 := h.g19.c4263
theorem i4264 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ ¬ v 87 ∨ v 24 := h.g19.c4264
theorem i4267 (v : Nat → Prop) (h : Inputs v) : ¬ v 592 ∨ ¬ v 90 ∨ v 45 := h.g19.c4267
theorem i4268 (v : Nat → Prop) (h : Inputs v) : ¬ v 593 ∨ v 130 := h.g19.c4268
theorem i4276 (v : Nat → Prop) (h : Inputs v) : ¬ v 593 ∨ ¬ v 97 ∨ v 45 := h.g19.c4276
theorem i4277 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ v 137 := h.g19.c4277
theorem i4278 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 135 := h.g19.c4278
theorem i4282 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 101 ∨ v 24 := h.g19.c4282
theorem i4284 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 103 ∨ v 38 := h.g19.c4284
theorem i4285 (v : Nat → Prop) (h : Inputs v) : ¬ v 594 ∨ ¬ v 104 ∨ v 45 := h.g19.c4285
theorem i4286 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 590 ∨ v 591 ∨ v 592 ∨ v 593 ∨ v 594 := h.g19.c4286
theorem i4287 (v : Nat → Prop) (h : Inputs v) : ¬ v 595 ∨ v 109 := h.g19.c4287
theorem i4296 (v : Nat → Prop) (h : Inputs v) : ¬ v 596 ∨ v 116 := h.g19.c4296
theorem i4297 (v : Nat → Prop) (h : Inputs v) : ¬ v 596 ∨ ¬ v 115 := h.g19.c4297
theorem i4305 (v : Nat → Prop) (h : Inputs v) : ¬ v 597 ∨ v 123 := h.g19.c4305
theorem i4306 (v : Nat → Prop) (h : Inputs v) : ¬ v 597 ∨ ¬ v 122 := h.g19.c4306
theorem i4310 (v : Nat → Prop) (h : Inputs v) : ¬ v 597 ∨ ¬ v 87 ∨ v 25 := h.g19.c4310
theorem i4314 (v : Nat → Prop) (h : Inputs v) : ¬ v 598 ∨ v 130 := h.g19.c4314
theorem i4315 (v : Nat → Prop) (h : Inputs v) : ¬ v 598 ∨ ¬ v 129 := h.g19.c4315
theorem i4319 (v : Nat → Prop) (h : Inputs v) : ¬ v 598 ∨ ¬ v 94 ∨ v 25 := h.g19.c4319
theorem i4323 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ v 137 := h.g19.c4323
theorem i4324 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ ¬ v 136 := h.g19.c4324
theorem i4330 (v : Nat → Prop) (h : Inputs v) : ¬ v 599 ∨ ¬ v 103 ∨ v 39 := h.g19.c4330
theorem i4332 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 595 ∨ v 596 ∨ v 597 ∨ v 598 ∨ v 599 := h.g19.c4332
theorem i4333 (v : Nat → Prop) (h : Inputs v) : ¬ v 600 ∨ v 109 := h.g19.c4333
theorem i4342 (v : Nat → Prop) (h : Inputs v) : ¬ v 601 ∨ v 116 := h.g19.c4342
theorem i4343 (v : Nat → Prop) (h : Inputs v) : ¬ v 601 ∨ ¬ v 117 := h.g19.c4343
theorem i4351 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ v 123 := h.g19.c4351
theorem i4352 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ ¬ v 124 := h.g19.c4352
theorem i4353 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ ¬ v 57 ∨ v 11 := h.g19.c4353
theorem i4354 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ ¬ v 85 ∨ v 12 := h.g19.c4354
theorem i4357 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ ¬ v 88 ∨ v 34 := h.g19.c4357
theorem i4358 (v : Nat → Prop) (h : Inputs v) : ¬ v 602 ∨ ¬ v 89 ∨ v 41 := h.g19.c4358
theorem i4360 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ v 130 := h.g19.c4360
theorem i4361 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ ¬ v 131 := h.g19.c4361
theorem i4366 (v : Nat → Prop) (h : Inputs v) : ¬ v 603 ∨ ¬ v 95 ∨ v 34 := h.g19.c4366
theorem i4369 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ v 137 := h.g19.c4369
theorem i4370 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 138 := h.g19.c4370
theorem i4376 (v : Nat → Prop) (h : Inputs v) : ¬ v 604 ∨ ¬ v 103 ∨ v 41 := h.g19.c4376
theorem i4378 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 600 ∨ v 601 ∨ v 602 ∨ v 603 ∨ v 604 := h.g20.c4378
theorem i4379 (v : Nat → Prop) (h : Inputs v) : ¬ v 605 ∨ v 109 := h.g20.c4379
theorem i4388 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ v 116 := h.g20.c4388
theorem i4389 (v : Nat → Prop) (h : Inputs v) : ¬ v 606 ∨ ¬ v 118 := h.g20.c4389
theorem i4397 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ v 123 := h.g20.c4397
theorem i4398 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ ¬ v 125 := h.g20.c4398
theorem i4400 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ ¬ v 85 ∨ v 14 := h.g20.c4400
theorem i4401 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ ¬ v 86 ∨ v 21 := h.g20.c4401
theorem i4402 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ ¬ v 87 ∨ v 28 := h.g20.c4402
theorem i4403 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ ¬ v 88 ∨ v 35 := h.g20.c4403
theorem i4405 (v : Nat → Prop) (h : Inputs v) : ¬ v 607 ∨ ¬ v 90 ∨ v 49 := h.g20.c4405
theorem i4406 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ v 130 := h.g20.c4406
theorem i4407 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ ¬ v 132 := h.g20.c4407
theorem i4412 (v : Nat → Prop) (h : Inputs v) : ¬ v 608 ∨ ¬ v 95 ∨ v 35 := h.g20.c4412
theorem i4415 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ v 137 := h.g20.c4415
theorem i4416 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ ¬ v 139 := h.g20.c4416
theorem i4423 (v : Nat → Prop) (h : Inputs v) : ¬ v 609 ∨ ¬ v 104 ∨ v 49 := h.g20.c4423
theorem i4424 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 605 ∨ v 606 ∨ v 607 ∨ v 608 ∨ v 609 := h.g20.c4424
theorem i4425 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 := h.g20.c4425
theorem i4426 (v : Nat → Prop) (h : Inputs v) : v 610 ∨ v 611 ∨ v 612 ∨ v 613 ∨ v 614 := h.g20.c4426
theorem i4427 (v : Nat → Prop) (h : Inputs v) : v 615 ∨ v 616 ∨ v 617 ∨ v 618 ∨ v 619 := h.g20.c4427
theorem i4428 (v : Nat → Prop) (h : Inputs v) : ¬ v 615 ∨ v 110 := h.g20.c4428
theorem i4430 (v : Nat → Prop) (h : Inputs v) : ¬ v 616 ∨ v 117 := h.g20.c4430
theorem i4432 (v : Nat → Prop) (h : Inputs v) : ¬ v 617 ∨ v 124 := h.g20.c4432
theorem i4433 (v : Nat → Prop) (h : Inputs v) : ¬ v 617 ∨ v 417 := h.g20.c4433
theorem i4434 (v : Nat → Prop) (h : Inputs v) : ¬ v 618 ∨ v 131 := h.g20.c4434
theorem i4435 (v : Nat → Prop) (h : Inputs v) : ¬ v 618 ∨ v 418 := h.g20.c4435
theorem i4436 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ v 138 := h.g20.c4436
theorem i4437 (v : Nat → Prop) (h : Inputs v) : ¬ v 619 ∨ v 419 := h.g20.c4437
theorem i4438 (v : Nat → Prop) (h : Inputs v) : ¬ v 610 ∨ v 110 := h.g20.c4438
theorem i4446 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ v 117 := h.g20.c4446
theorem i4448 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 77 ∨ v 36 := h.g20.c4448
theorem i4449 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 113 ∨ v 37 := h.g20.c4449
theorem i4450 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 114 ∨ v 38 := h.g20.c4450
theorem i4451 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 115 ∨ v 39 := h.g20.c4451
theorem i4452 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 116 ∨ v 40 := h.g20.c4452
theorem i4453 (v : Nat → Prop) (h : Inputs v) : ¬ v 611 ∨ ¬ v 118 ∨ v 42 := h.g20.c4453
theorem i4454 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ v 124 := h.g20.c4454
theorem i4455 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 89 := h.g20.c4455
theorem i4456 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 84 ∨ v 36 := h.g20.c4456
theorem i4457 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 120 ∨ v 37 := h.g20.c4457
theorem i4458 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 121 ∨ v 38 := h.g20.c4458
theorem i4459 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 122 ∨ v 39 := h.g20.c4459
theorem i4460 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 123 ∨ v 40 := h.g20.c4460
theorem i4461 (v : Nat → Prop) (h : Inputs v) : ¬ v 612 ∨ ¬ v 125 ∨ v 42 := h.g20.c4461
theorem i4462 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ v 131 := h.g20.c4462
theorem i4463 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 96 := h.g20.c4463
theorem i4464 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 91 ∨ v 36 := h.g20.c4464
theorem i4465 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 127 ∨ v 37 := h.g20.c4465
theorem i4466 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 128 ∨ v 38 := h.g20.c4466
theorem i4467 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 129 ∨ v 39 := h.g20.c4467
theorem i4468 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 130 ∨ v 40 := h.g20.c4468
theorem i4469 (v : Nat → Prop) (h : Inputs v) : ¬ v 613 ∨ ¬ v 132 ∨ v 42 := h.g20.c4469
theorem i4470 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ v 138 := h.g20.c4470
theorem i4471 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 103 := h.g20.c4471
theorem i4472 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 98 ∨ v 36 := h.g20.c4472
theorem i4473 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 134 ∨ v 37 := h.g20.c4473
theorem i4474 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 135 ∨ v 38 := h.g20.c4474
theorem i4475 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 136 ∨ v 39 := h.g20.c4475
theorem i4476 (v : Nat → Prop) (h : Inputs v) : ¬ v 614 ∨ ¬ v 137 ∨ v 40 := h.g20.c4476
theorem i4478 (v : Nat → Prop) (h : Inputs v) : ¬ v 620 ∨ v 110 := h.g20.c4478
theorem i4487 (v : Nat → Prop) (h : Inputs v) : ¬ v 621 ∨ v 117 := h.g20.c4487
theorem i4488 (v : Nat → Prop) (h : Inputs v) : ¬ v 621 ∨ ¬ v 77 := h.g20.c4488
theorem i4496 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ v 124 := h.g20.c4496
theorem i4497 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 84 := h.g20.c4497
theorem i4498 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 57 ∨ v 1 := h.g20.c4498
theorem i4499 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 85 ∨ v 3 := h.g20.c4499
theorem i4500 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 86 ∨ v 15 := h.g20.c4500
theorem i4501 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 87 ∨ v 22 := h.g20.c4501
theorem i4502 (v : Nat → Prop) (h : Inputs v) : ¬ v 622 ∨ ¬ v 88 ∨ v 29 := h.g20.c4502
theorem i4505 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ v 131 := h.g20.c4505
theorem i4506 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 91 := h.g20.c4506
theorem i4509 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 93 ∨ v 15 := h.g20.c4509
theorem i4510 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 94 ∨ v 22 := h.g20.c4510
theorem i4512 (v : Nat → Prop) (h : Inputs v) : ¬ v 623 ∨ ¬ v 96 ∨ v 36 := h.g20.c4512
theorem i4514 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ v 138 := h.g20.c4514
theorem i4515 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 98 := h.g20.c4515
theorem i4518 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 100 ∨ v 15 := h.g20.c4518
theorem i4519 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 101 ∨ v 22 := h.g20.c4519
theorem i4522 (v : Nat → Prop) (h : Inputs v) : ¬ v 624 ∨ ¬ v 104 ∨ v 43 := h.g20.c4522
theorem i4523 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 620 ∨ v 621 ∨ v 622 ∨ v 623 ∨ v 624 := h.g21.c4523
theorem i4524 (v : Nat → Prop) (h : Inputs v) : ¬ v 625 ∨ v 110 := h.g21.c4524
theorem i4533 (v : Nat → Prop) (h : Inputs v) : ¬ v 626 ∨ v 117 := h.g21.c4533
theorem i4534 (v : Nat → Prop) (h : Inputs v) : ¬ v 626 ∨ ¬ v 113 := h.g21.c4534
theorem i4542 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ v 124 := h.g21.c4542
theorem i4543 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 120 := h.g21.c4543
theorem i4545 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 85 ∨ v 4 := h.g21.c4545
theorem i4546 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 86 ∨ v 16 := h.g21.c4546
theorem i4547 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 87 ∨ v 23 := h.g21.c4547
theorem i4548 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 88 ∨ v 30 := h.g21.c4548
theorem i4549 (v : Nat → Prop) (h : Inputs v) : ¬ v 627 ∨ ¬ v 89 ∨ v 37 := h.g21.c4549
theorem i4551 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ v 131 := h.g21.c4551
theorem i4552 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 127 := h.g21.c4552
theorem i4555 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 93 ∨ v 16 := h.g21.c4555
theorem i4556 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 94 ∨ v 23 := h.g21.c4556
theorem i4558 (v : Nat → Prop) (h : Inputs v) : ¬ v 628 ∨ ¬ v 96 ∨ v 37 := h.g21.c4558
theorem i4560 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ v 138 := h.g21.c4560
theorem i4561 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 134 := h.g21.c4561
theorem i4564 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 100 ∨ v 16 := h.g21.c4564
theorem i4565 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 101 ∨ v 23 := h.g21.c4565
theorem i4568 (v : Nat → Prop) (h : Inputs v) : ¬ v 629 ∨ ¬ v 104 ∨ v 44 := h.g21.c4568
theorem i4569 (v : Nat → Prop) (h : Inputs v) : v 37 ∨ v 625 ∨ v 626 ∨ v 627 ∨ v 628 ∨ v 629 := h.g21.c4569
theorem i4570 (v : Nat → Prop) (h : Inputs v) : ¬ v 630 ∨ v 110 := h.g21.c4570
theorem i4579 (v : Nat → Prop) (h : Inputs v) : ¬ v 631 ∨ v 117 := h.g21.c4579
theorem i4580 (v : Nat → Prop) (h : Inputs v) : ¬ v 631 ∨ ¬ v 114 := h.g21.c4580
theorem i4588 (v : Nat → Prop) (h : Inputs v) : ¬ v 632 ∨ v 124 := h.g21.c4588
theorem i4589 (v : Nat → Prop) (h : Inputs v) : ¬ v 632 ∨ ¬ v 121 := h.g21.c4589
theorem i4591 (v : Nat → Prop) (h : Inputs v) : ¬ v 632 ∨ ¬ v 85 ∨ v 6 := h.g21.c4591
theorem i4592 (v : Nat → Prop) (h : Inputs v) : ¬ v 632 ∨ ¬ v 86 ∨ v 17 := h.g21.c4592
theorem i4593 (v : Nat → Prop) (h : Inputs v) : ¬ v 632 ∨ ¬ v 87 ∨ v 24 := h.g21.c4593
theorem i4597 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ v 131 := h.g21.c4597
theorem i4598 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 128 := h.g21.c4598
theorem i4601 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 93 ∨ v 17 := h.g21.c4601
theorem i4602 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 94 ∨ v 24 := h.g21.c4602
theorem i4604 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 96 ∨ v 38 := h.g21.c4604
theorem i4605 (v : Nat → Prop) (h : Inputs v) : ¬ v 633 ∨ ¬ v 97 ∨ v 45 := h.g21.c4605
theorem i4606 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ v 138 := h.g21.c4606
theorem i4607 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 135 := h.g21.c4607
theorem i4610 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 100 ∨ v 17 := h.g21.c4610
theorem i4611 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 101 ∨ v 24 := h.g21.c4611
theorem i4614 (v : Nat → Prop) (h : Inputs v) : ¬ v 634 ∨ ¬ v 104 ∨ v 45 := h.g21.c4614
theorem i4615 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 630 ∨ v 631 ∨ v 632 ∨ v 633 ∨ v 634 := h.g21.c4615
theorem i4616 (v : Nat → Prop) (h : Inputs v) : ¬ v 635 ∨ v 110 := h.g21.c4616
theorem i4625 (v : Nat → Prop) (h : Inputs v) : ¬ v 636 ∨ v 117 := h.g21.c4625
theorem i4626 (v : Nat → Prop) (h : Inputs v) : ¬ v 636 ∨ ¬ v 115 := h.g21.c4626
theorem i4634 (v : Nat → Prop) (h : Inputs v) : ¬ v 637 ∨ v 124 := h.g21.c4634
theorem i4635 (v : Nat → Prop) (h : Inputs v) : ¬ v 637 ∨ ¬ v 122 := h.g21.c4635
theorem i4637 (v : Nat → Prop) (h : Inputs v) : ¬ v 637 ∨ ¬ v 85 ∨ v 8 := h.g21.c4637
theorem i4639 (v : Nat → Prop) (h : Inputs v) : ¬ v 637 ∨ ¬ v 87 ∨ v 25 := h.g21.c4639
theorem i4643 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ v 131 := h.g21.c4643
theorem i4644 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 129 := h.g21.c4644
theorem i4648 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 94 ∨ v 25 := h.g21.c4648
theorem i4649 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 95 ∨ v 32 := h.g21.c4649
theorem i4650 (v : Nat → Prop) (h : Inputs v) : ¬ v 638 ∨ ¬ v 96 ∨ v 39 := h.g21.c4650
theorem i4652 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ v 138 := h.g21.c4652
theorem i4653 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ ¬ v 136 := h.g21.c4653
theorem i4657 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ ¬ v 101 ∨ v 25 := h.g21.c4657
theorem i4659 (v : Nat → Prop) (h : Inputs v) : ¬ v 639 ∨ ¬ v 103 ∨ v 39 := h.g21.c4659
theorem i4661 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 635 ∨ v 636 ∨ v 637 ∨ v 638 ∨ v 639 := h.g21.c4661
theorem i4662 (v : Nat → Prop) (h : Inputs v) : ¬ v 640 ∨ v 110 := h.g21.c4662
theorem i4671 (v : Nat → Prop) (h : Inputs v) : ¬ v 641 ∨ v 117 := h.g21.c4671
theorem i4672 (v : Nat → Prop) (h : Inputs v) : ¬ v 641 ∨ ¬ v 116 := h.g21.c4672
theorem i4680 (v : Nat → Prop) (h : Inputs v) : ¬ v 642 ∨ v 124 := h.g21.c4680
theorem i4681 (v : Nat → Prop) (h : Inputs v) : ¬ v 642 ∨ ¬ v 123 := h.g21.c4681
theorem i4686 (v : Nat → Prop) (h : Inputs v) : ¬ v 642 ∨ ¬ v 88 ∨ v 33 := h.g21.c4686
theorem i4689 (v : Nat → Prop) (h : Inputs v) : ¬ v 643 ∨ v 131 := h.g21.c4689
theorem i4690 (v : Nat → Prop) (h : Inputs v) : ¬ v 643 ∨ ¬ v 130 := h.g21.c4690
theorem i4695 (v : Nat → Prop) (h : Inputs v) : ¬ v 643 ∨ ¬ v 95 ∨ v 33 := h.g21.c4695
theorem i4698 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ v 138 := h.g21.c4698
theorem i4699 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ ¬ v 137 := h.g21.c4699
theorem i4704 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ ¬ v 102 ∨ v 33 := h.g21.c4704
theorem i4705 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ ¬ v 103 ∨ v 40 := h.g21.c4705
theorem i4706 (v : Nat → Prop) (h : Inputs v) : ¬ v 644 ∨ ¬ v 104 ∨ v 47 := h.g21.c4706
theorem i4707 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 640 ∨ v 641 ∨ v 642 ∨ v 643 ∨ v 644 := h.g21.c4707
theorem i4708 (v : Nat → Prop) (h : Inputs v) : ¬ v 645 ∨ v 110 := h.g21.c4708
theorem i4717 (v : Nat → Prop) (h : Inputs v) : ¬ v 646 ∨ v 117 := h.g21.c4717
theorem i4718 (v : Nat → Prop) (h : Inputs v) : ¬ v 646 ∨ ¬ v 118 := h.g21.c4718
theorem i4726 (v : Nat → Prop) (h : Inputs v) : ¬ v 647 ∨ v 124 := h.g21.c4726
theorem i4727 (v : Nat → Prop) (h : Inputs v) : ¬ v 647 ∨ ¬ v 125 := h.g21.c4727
theorem i4735 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ v 131 := h.g21.c4735
theorem i4736 (v : Nat → Prop) (h : Inputs v) : ¬ v 648 ∨ ¬ v 132 := h.g22.c4736
theorem i4744 (v : Nat → Prop) (h : Inputs v) : ¬ v 649 ∨ v 138 := h.g22.c4744
theorem i4752 (v : Nat → Prop) (h : Inputs v) : ¬ v 649 ∨ ¬ v 104 ∨ v 49 := h.g22.c4752
theorem i4753 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 645 ∨ v 646 ∨ v 647 ∨ v 648 ∨ v 649 := h.g22.c4753
theorem i4754 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 := h.g22.c4754
theorem i4755 (v : Nat → Prop) (h : Inputs v) : v 650 ∨ v 651 ∨ v 652 ∨ v 653 ∨ v 654 := h.g22.c4755
theorem i4756 (v : Nat → Prop) (h : Inputs v) : v 655 ∨ v 656 ∨ v 657 ∨ v 658 ∨ v 659 := h.g22.c4756
theorem i4757 (v : Nat → Prop) (h : Inputs v) : ¬ v 655 ∨ v 111 := h.g22.c4757
theorem i4759 (v : Nat → Prop) (h : Inputs v) : ¬ v 656 ∨ v 118 := h.g22.c4759
theorem i4761 (v : Nat → Prop) (h : Inputs v) : ¬ v 657 ∨ v 125 := h.g22.c4761
theorem i4762 (v : Nat → Prop) (h : Inputs v) : ¬ v 657 ∨ v 417 := h.g22.c4762
theorem i4763 (v : Nat → Prop) (h : Inputs v) : ¬ v 658 ∨ v 132 := h.g22.c4763
theorem i4764 (v : Nat → Prop) (h : Inputs v) : ¬ v 658 ∨ v 418 := h.g22.c4764
theorem i4765 (v : Nat → Prop) (h : Inputs v) : ¬ v 659 ∨ v 139 := h.g22.c4765
theorem i4766 (v : Nat → Prop) (h : Inputs v) : ¬ v 659 ∨ v 419 := h.g22.c4766
theorem i4767 (v : Nat → Prop) (h : Inputs v) : ¬ v 650 ∨ v 111 := h.g22.c4767
theorem i4775 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ v 118 := h.g22.c4775
theorem i4777 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ ¬ v 77 ∨ v 43 := h.g22.c4777
theorem i4778 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ ¬ v 113 ∨ v 44 := h.g22.c4778
theorem i4779 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ ¬ v 114 ∨ v 45 := h.g22.c4779
theorem i4780 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ ¬ v 115 ∨ v 46 := h.g22.c4780
theorem i4781 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ ¬ v 116 ∨ v 47 := h.g22.c4781
theorem i4782 (v : Nat → Prop) (h : Inputs v) : ¬ v 651 ∨ ¬ v 117 ∨ v 48 := h.g22.c4782
theorem i4783 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ v 125 := h.g22.c4783
theorem i4784 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 90 := h.g22.c4784
theorem i4785 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 84 ∨ v 43 := h.g22.c4785
theorem i4786 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 120 ∨ v 44 := h.g22.c4786
theorem i4787 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 121 ∨ v 45 := h.g22.c4787
theorem i4788 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 122 ∨ v 46 := h.g22.c4788
theorem i4789 (v : Nat → Prop) (h : Inputs v) : ¬ v 652 ∨ ¬ v 123 ∨ v 47 := h.g22.c4789
theorem i4791 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ v 132 := h.g22.c4791
theorem i4792 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 97 := h.g22.c4792
theorem i4793 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 91 ∨ v 43 := h.g22.c4793
theorem i4794 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 127 ∨ v 44 := h.g22.c4794
theorem i4795 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 128 ∨ v 45 := h.g22.c4795
theorem i4796 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 129 ∨ v 46 := h.g22.c4796
theorem i4797 (v : Nat → Prop) (h : Inputs v) : ¬ v 653 ∨ ¬ v 130 ∨ v 47 := h.g22.c4797
theorem i4799 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ v 139 := h.g22.c4799
theorem i4800 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 104 := h.g22.c4800
theorem i4801 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 98 ∨ v 43 := h.g22.c4801
theorem i4802 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 134 ∨ v 44 := h.g22.c4802
theorem i4803 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 135 ∨ v 45 := h.g22.c4803
theorem i4804 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 136 ∨ v 46 := h.g22.c4804
theorem i4805 (v : Nat → Prop) (h : Inputs v) : ¬ v 654 ∨ ¬ v 137 ∨ v 47 := h.g22.c4805
theorem i4807 (v : Nat → Prop) (h : Inputs v) : ¬ v 660 ∨ v 111 := h.g22.c4807
theorem i4816 (v : Nat → Prop) (h : Inputs v) : ¬ v 661 ∨ v 118 := h.g22.c4816
theorem i4817 (v : Nat → Prop) (h : Inputs v) : ¬ v 661 ∨ ¬ v 77 := h.g22.c4817
theorem i4825 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ v 125 := h.g22.c4825
theorem i4826 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 84 := h.g22.c4826
theorem i4827 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 57 ∨ v 1 := h.g22.c4827
theorem i4828 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 85 ∨ v 3 := h.g22.c4828
theorem i4829 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 86 ∨ v 15 := h.g22.c4829
theorem i4830 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 87 ∨ v 22 := h.g22.c4830
theorem i4831 (v : Nat → Prop) (h : Inputs v) : ¬ v 662 ∨ ¬ v 88 ∨ v 29 := h.g22.c4831
theorem i4834 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ v 132 := h.g22.c4834
theorem i4837 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 92 ∨ v 3 := h.g22.c4837
theorem i4838 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 93 ∨ v 15 := h.g22.c4838
theorem i4839 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 94 ∨ v 22 := h.g22.c4839
theorem i4840 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 95 ∨ v 29 := h.g22.c4840
theorem i4841 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 96 ∨ v 36 := h.g22.c4841
theorem i4842 (v : Nat → Prop) (h : Inputs v) : ¬ v 663 ∨ ¬ v 97 ∨ v 43 := h.g22.c4842
theorem i4843 (v : Nat → Prop) (h : Inputs v) : ¬ v 664 ∨ v 139 := h.g22.c4843
theorem i4844 (v : Nat → Prop) (h : Inputs v) : ¬ v 664 ∨ ¬ v 98 := h.g22.c4844
theorem i4847 (v : Nat → Prop) (h : Inputs v) : ¬ v 664 ∨ ¬ v 100 ∨ v 15 := h.g22.c4847
theorem i4852 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 660 ∨ v 661 ∨ v 662 ∨ v 663 ∨ v 664 := h.g22.c4852
theorem i4853 (v : Nat → Prop) (h : Inputs v) : ¬ v 665 ∨ v 111 := h.g22.c4853
theorem i4862 (v : Nat → Prop) (h : Inputs v) : ¬ v 666 ∨ v 118 := h.g22.c4862
theorem i4863 (v : Nat → Prop) (h : Inputs v) : ¬ v 666 ∨ ¬ v 113 := h.g22.c4863
theorem i4871 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ v 125 := h.g22.c4871
theorem i4872 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ ¬ v 120 := h.g22.c4872
theorem i4874 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ ¬ v 85 ∨ v 4 := h.g22.c4874
theorem i4875 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ ¬ v 86 ∨ v 16 := h.g22.c4875
theorem i4876 (v : Nat → Prop) (h : Inputs v) : ¬ v 667 ∨ ¬ v 87 ∨ v 23 := h.g22.c4876
theorem i4880 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ v 132 := h.g22.c4880
theorem i4881 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ ¬ v 127 := h.g22.c4881
theorem i4883 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ ¬ v 92 ∨ v 4 := h.g22.c4883
theorem i4884 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ ¬ v 93 ∨ v 16 := h.g22.c4884
theorem i4885 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ ¬ v 94 ∨ v 23 := h.g22.c4885
theorem i4886 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ ¬ v 95 ∨ v 30 := h.g22.c4886
theorem i4887 (v : Nat → Prop) (h : Inputs v) : ¬ v 668 ∨ ¬ v 96 ∨ v 37 := h.g22.c4887
theorem i4889 (v : Nat → Prop) (h : Inputs v) : ¬ v 669 ∨ v 139 := h.g23.c4889
theorem i4890 (v : Nat → Prop) (h : Inputs v) : ¬ v 669 ∨ ¬ v 134 := h.g23.c4890
theorem i4893 (v : Nat → Prop) (h : Inputs v) : ¬ v 669 ∨ ¬ v 100 ∨ v 16 := h.g23.c4893
theorem i4898 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 665 ∨ v 666 ∨ v 667 ∨ v 668 ∨ v 669 := h.g23.c4898
theorem i4899 (v : Nat → Prop) (h : Inputs v) : ¬ v 670 ∨ v 111 := h.g23.c4899
theorem i4908 (v : Nat → Prop) (h : Inputs v) : ¬ v 671 ∨ v 118 := h.g23.c4908
theorem i4909 (v : Nat → Prop) (h : Inputs v) : ¬ v 671 ∨ ¬ v 114 := h.g23.c4909
theorem i4917 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ v 125 := h.g23.c4917
theorem i4918 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 121 := h.g23.c4918
theorem i4920 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 85 ∨ v 6 := h.g23.c4920
theorem i4921 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 86 ∨ v 17 := h.g23.c4921
theorem i4922 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 87 ∨ v 24 := h.g23.c4922
theorem i4923 (v : Nat → Prop) (h : Inputs v) : ¬ v 672 ∨ ¬ v 88 ∨ v 31 := h.g23.c4923
theorem i4926 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ v 132 := h.g23.c4926
theorem i4930 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 93 ∨ v 17 := h.g23.c4930
theorem i4931 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 94 ∨ v 24 := h.g23.c4931
theorem i4932 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 95 ∨ v 31 := h.g23.c4932
theorem i4933 (v : Nat → Prop) (h : Inputs v) : ¬ v 673 ∨ ¬ v 96 ∨ v 38 := h.g23.c4933
theorem i4935 (v : Nat → Prop) (h : Inputs v) : ¬ v 674 ∨ v 139 := h.g23.c4935
theorem i4936 (v : Nat → Prop) (h : Inputs v) : ¬ v 674 ∨ ¬ v 135 := h.g23.c4936
theorem i4943 (v : Nat → Prop) (h : Inputs v) : ¬ v 674 ∨ ¬ v 104 ∨ v 45 := h.g23.c4943
theorem i4944 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 670 ∨ v 671 ∨ v 672 ∨ v 673 ∨ v 674 := h.g23.c4944
theorem i4945 (v : Nat → Prop) (h : Inputs v) : ¬ v 675 ∨ v 111 := h.g23.c4945
theorem i4954 (v : Nat → Prop) (h : Inputs v) : ¬ v 676 ∨ v 118 := h.g23.c4954
theorem i4955 (v : Nat → Prop) (h : Inputs v) : ¬ v 676 ∨ ¬ v 115 := h.g23.c4955
theorem i4963 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ v 125 := h.g23.c4963
theorem i4964 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 122 := h.g23.c4964
theorem i4967 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 86 ∨ v 18 := h.g23.c4967
theorem i4968 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 87 ∨ v 25 := h.g23.c4968
theorem i4971 (v : Nat → Prop) (h : Inputs v) : ¬ v 677 ∨ ¬ v 90 ∨ v 46 := h.g23.c4971
theorem i4972 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ v 132 := h.g23.c4972
theorem i4973 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 129 := h.g23.c4973
theorem i4977 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 94 ∨ v 25 := h.g23.c4977
theorem i4978 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 95 ∨ v 32 := h.g23.c4978
theorem i4979 (v : Nat → Prop) (h : Inputs v) : ¬ v 678 ∨ ¬ v 96 ∨ v 39 := h.g23.c4979
theorem i4981 (v : Nat → Prop) (h : Inputs v) : ¬ v 679 ∨ v 139 := h.g23.c4981
theorem i4982 (v : Nat → Prop) (h : Inputs v) : ¬ v 679 ∨ ¬ v 136 := h.g23.c4982
theorem i4988 (v : Nat → Prop) (h : Inputs v) : ¬ v 679 ∨ ¬ v 103 ∨ v 39 := h.g23.c4988
theorem i4990 (v : Nat → Prop) (h : Inputs v) : v 46 ∨ v 675 ∨ v 676 ∨ v 677 ∨ v 678 ∨ v 679 := h.g23.c4990
theorem i4991 (v : Nat → Prop) (h : Inputs v) : ¬ v 680 ∨ v 111 := h.g23.c4991
theorem i5000 (v : Nat → Prop) (h : Inputs v) : ¬ v 681 ∨ v 118 := h.g23.c5000
theorem i5001 (v : Nat → Prop) (h : Inputs v) : ¬ v 681 ∨ ¬ v 116 := h.g23.c5001
theorem i5009 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ v 125 := h.g23.c5009
theorem i5010 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 123 := h.g23.c5010
theorem i5013 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 86 ∨ v 19 := h.g23.c5013
theorem i5014 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 87 ∨ v 26 := h.g23.c5014
theorem i5015 (v : Nat → Prop) (h : Inputs v) : ¬ v 682 ∨ ¬ v 88 ∨ v 33 := h.g23.c5015
theorem i5018 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ v 132 := h.g23.c5018
theorem i5019 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ ¬ v 130 := h.g23.c5019
theorem i5023 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ ¬ v 94 ∨ v 26 := h.g23.c5023
theorem i5024 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ ¬ v 95 ∨ v 33 := h.g23.c5024
theorem i5025 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ ¬ v 96 ∨ v 40 := h.g23.c5025
theorem i5026 (v : Nat → Prop) (h : Inputs v) : ¬ v 683 ∨ ¬ v 97 ∨ v 47 := h.g23.c5026
theorem i5027 (v : Nat → Prop) (h : Inputs v) : ¬ v 684 ∨ v 139 := h.g23.c5027
theorem i5028 (v : Nat → Prop) (h : Inputs v) : ¬ v 684 ∨ ¬ v 137 := h.g23.c5028
theorem i5035 (v : Nat → Prop) (h : Inputs v) : ¬ v 684 ∨ ¬ v 104 ∨ v 47 := h.g23.c5035
theorem i5036 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 680 ∨ v 681 ∨ v 682 ∨ v 683 ∨ v 684 := h.g23.c5036
theorem i5037 (v : Nat → Prop) (h : Inputs v) : ¬ v 685 ∨ v 111 := h.g23.c5037
theorem i5046 (v : Nat → Prop) (h : Inputs v) : ¬ v 686 ∨ v 118 := h.g23.c5046
theorem i5047 (v : Nat → Prop) (h : Inputs v) : ¬ v 686 ∨ ¬ v 117 := h.g23.c5047
theorem i5055 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ v 125 := h.g23.c5055
theorem i5056 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 124 := h.g23.c5056
theorem i5058 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 85 ∨ v 12 := h.g23.c5058
theorem i5059 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 86 ∨ v 20 := h.g23.c5059
theorem i5060 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 87 ∨ v 27 := h.g23.c5060
theorem i5062 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 89 ∨ v 41 := h.g23.c5062
theorem i5063 (v : Nat → Prop) (h : Inputs v) : ¬ v 687 ∨ ¬ v 90 ∨ v 48 := h.g23.c5063
theorem i5064 (v : Nat → Prop) (h : Inputs v) : ¬ v 688 ∨ v 132 := h.g23.c5064
theorem i5071 (v : Nat → Prop) (h : Inputs v) : ¬ v 688 ∨ ¬ v 96 ∨ v 41 := h.g23.c5071
theorem i5073 (v : Nat → Prop) (h : Inputs v) : ¬ v 689 ∨ v 139 := h.g23.c5073
theorem i5074 (v : Nat → Prop) (h : Inputs v) : ¬ v 689 ∨ ¬ v 138 := h.g23.c5074
theorem i5080 (v : Nat → Prop) (h : Inputs v) : ¬ v 689 ∨ ¬ v 103 ∨ v 41 := h.g23.c5080
theorem i5081 (v : Nat → Prop) (h : Inputs v) : ¬ v 689 ∨ ¬ v 104 ∨ v 48 := h.g23.c5081
theorem i5082 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 685 ∨ v 686 ∨ v 687 ∨ v 688 ∨ v 689 := h.g23.c5082
theorem i5097 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 57 := h.g23.c5097
theorem i5098 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 85 := h.g23.c5098
theorem i5099 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 86 := h.g23.c5099
theorem i5100 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 87 := h.g23.c5100
theorem i5101 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 88 := h.g23.c5101
theorem i5102 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 89 := h.g23.c5102
theorem i5103 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 90 := h.g24.c5103
theorem i5105 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 92 := h.g24.c5105
theorem i5106 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 93 := h.g24.c5106
theorem i5107 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 94 := h.g24.c5107
theorem i5108 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 95 := h.g24.c5108
theorem i5109 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 96 := h.g24.c5109
theorem i5110 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 97 := h.g24.c5110
theorem i5111 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 59 := h.g24.c5111
theorem i5112 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 99 := h.g24.c5112
theorem i5113 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 100 := h.g24.c5113
theorem i5114 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 101 := h.g24.c5114
theorem i5115 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 102 := h.g24.c5115
theorem i5116 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 103 := h.g24.c5116
theorem i5117 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ ¬ v 104 := h.g24.c5117
theorem i5120 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 407 ∨ ¬ v 451 := h.g24.c5120
theorem i5122 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 408 ∨ ¬ v 451 := h.g24.c5122
theorem i5123 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 408 ∨ ¬ v 452 := h.g24.c5123
theorem i5125 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 409 ∨ ¬ v 451 := h.g24.c5125
theorem i5126 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 165 ∨ ¬ v 409 ∨ ¬ v 452 := h.g24.c5126
theorem i5139 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 165 := h.g24.c5139
theorem i5151 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 165 := h.g24.c5151
theorem i5153 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 167 := h.g24.c5153
theorem i5164 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 165 := h.g24.c5164
theorem i5166 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 167 := h.g24.c5166
theorem i5167 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 168 := h.g24.c5167
theorem i5180 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 452 ∨ ¬ v 491 := h.g24.c5180
theorem i5182 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 453 ∨ ¬ v 491 := h.g24.c5182
theorem i5183 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 453 ∨ ¬ v 492 := h.g24.c5183
theorem i5185 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 454 ∨ ¬ v 491 := h.g24.c5185
theorem i5187 (v : Nat → Prop) (h : Inputs v) : ¬ v 165 ∨ ¬ v 205 ∨ ¬ v 454 ∨ ¬ v 493 := h.g24.c5187
theorem i5199 (v : Nat → Prop) (h : Inputs v) : ¬ v 167 ∨ ¬ v 205 := h.g24.c5199
theorem i5211 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 205 := h.g24.c5211
theorem i5213 (v : Nat → Prop) (h : Inputs v) : ¬ v 168 ∨ ¬ v 207 := h.g24.c5213
theorem i5224 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 205 := h.g24.c5224
theorem i5226 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 207 := h.g24.c5226
theorem i5227 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 208 := h.g24.c5227
theorem i5259 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 245 := h.g24.c5259
theorem i5263 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 492 ∨ ¬ v 531 := h.g24.c5263
theorem i5265 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 493 ∨ ¬ v 531 := h.g24.c5265
theorem i5268 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 494 ∨ ¬ v 531 := h.g24.c5268
theorem i5270 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ ¬ v 247 ∨ ¬ v 494 ∨ ¬ v 533 := h.g24.c5270
theorem i5271 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 245 := h.g24.c5271
theorem i5273 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 247 := h.g24.c5273
theorem i5276 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 492 ∨ ¬ v 531 := h.g24.c5276
theorem i5278 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 493 ∨ ¬ v 531 := h.g24.c5278
theorem i5281 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 494 ∨ ¬ v 531 := h.g24.c5281
theorem i5282 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ ¬ v 248 ∨ ¬ v 494 ∨ ¬ v 532 := h.g24.c5282
theorem i5284 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 245 := h.g24.c5284
theorem i5286 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 247 := h.g24.c5286
theorem i5287 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ ¬ v 248 := h.g24.c5287
theorem i5319 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 285 := h.g24.c5319
theorem i5325 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 533 ∨ ¬ v 571 := h.g24.c5325
theorem i5326 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 533 ∨ ¬ v 572 := h.g24.c5326
theorem i5328 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 534 ∨ ¬ v 571 := h.g24.c5328
theorem i5329 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 534 ∨ ¬ v 572 := h.g24.c5329
theorem i5330 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ ¬ v 287 ∨ ¬ v 534 ∨ ¬ v 573 := h.g24.c5330
theorem i5331 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 285 := h.g24.c5331
theorem i5333 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 287 := h.g24.c5333
theorem i5336 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 288 ∨ ¬ v 532 ∨ ¬ v 571 := h.g24.c5336
theorem i5341 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 288 ∨ ¬ v 534 ∨ ¬ v 571 := h.g24.c5341
theorem i5342 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ ¬ v 288 ∨ ¬ v 534 ∨ ¬ v 572 := h.g24.c5342
theorem i5344 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 285 := h.g24.c5344
theorem i5346 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 287 := h.g24.c5346
theorem i5347 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ ¬ v 288 := h.g24.c5347
theorem i5379 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 325 := h.g24.c5379
theorem i5388 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ ¬ v 327 ∨ ¬ v 574 ∨ ¬ v 611 := h.g24.c5388
theorem i5391 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 325 := h.g24.c5391
theorem i5393 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 327 := h.g24.c5393
theorem i5396 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 328 ∨ ¬ v 572 ∨ ¬ v 611 := h.g24.c5396
theorem i5401 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 328 ∨ ¬ v 574 ∨ ¬ v 611 := h.g24.c5401
theorem i5402 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ ¬ v 328 ∨ ¬ v 574 ∨ ¬ v 612 := h.g24.c5402
theorem i5404 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 325 := h.g24.c5404
theorem i5406 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 327 := h.g24.c5406
theorem i5407 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 328 := h.g24.c5407
theorem i5410 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 572 ∨ ¬ v 611 := h.g24.c5410
theorem i5412 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 573 ∨ ¬ v 611 := h.g24.c5412
theorem i5413 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 573 ∨ ¬ v 612 := h.g24.c5413
theorem i5415 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ ¬ v 329 ∨ ¬ v 574 ∨ ¬ v 611 := h.g24.c5415
theorem i5439 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 365 := h.g24.c5439
theorem i5451 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 365 := h.g24.c5451
theorem i5453 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 367 := h.g25.c5453
theorem i5456 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 368 ∨ ¬ v 612 ∨ ¬ v 651 := h.g25.c5456
theorem i5461 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 368 ∨ ¬ v 614 ∨ ¬ v 651 := h.g25.c5461
theorem i5463 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ ¬ v 368 ∨ ¬ v 614 ∨ ¬ v 653 := h.g25.c5463
theorem i5464 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 365 := h.g25.c5464
theorem i5466 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 367 := h.g25.c5466
theorem i5467 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 368 := h.g25.c5467
theorem i5470 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 612 ∨ ¬ v 651 := h.g25.c5470
theorem i5472 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 613 ∨ ¬ v 651 := h.g25.c5472
theorem i5473 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 613 ∨ ¬ v 652 := h.g25.c5473
theorem i5476 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ ¬ v 369 ∨ ¬ v 614 ∨ ¬ v 652 := h.g25.c5476
end Cached8101.CP700Trace
