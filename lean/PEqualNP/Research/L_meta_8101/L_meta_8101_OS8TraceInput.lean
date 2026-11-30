import PEqualNP.Defs

namespace Cached8101.OS8Trace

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

theorem u15x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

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

theorem u16x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x14 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n15 : ¬ p15) : p14 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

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

theorem u17x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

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

theorem u18x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p11 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

theorem u19x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (False.elim (n18 rest))))))))))))))))))))))))))))))))))))))

theorem u19x19 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (n18 rest)))))))))))))))))))))))))))))))))))))

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x20 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (n19 rest)))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u21x21 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (n20 rest)))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x22 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (n21 rest)))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x23 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (n22 rest)))))))))))))))))))))))))))))))))))))))))))))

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

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x28 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (Or.elim rest n24 (fun rest => (Or.elim rest n25 (fun rest => (Or.elim rest n26 (fun rest => (n27 rest)))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u29x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (False.elim (n28 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u30x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (False.elim (n29 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u31x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27 ∨ p28 ∨ p29 ∨ p30) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) (n28 : ¬ p28) (n29 : ¬ p29) (n30 : ¬ p30) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (Or.elim rest (fun x => False.elim (n27 x)) (fun rest => (Or.elim rest (fun x => False.elim (n28 x)) (fun rest => (Or.elim rest (fun x => False.elim (n29 x)) (fun rest => (False.elim (n30 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c13 : ¬ v 5 ∨ v 1
  c17 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12
  c18 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13
  c19 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 14
  c20 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 15
  c21 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 16
  c22 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13
  c23 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 14
  c24 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 15
  c25 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 16
  c26 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 14
  c27 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 15
  c28 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 16
  c29 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 15
  c30 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 16
  c31 : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 16
  c32 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13
  c33 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14
  c34 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15
  c35 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 16
  c36 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14
  c37 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 15
  c38 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 16
  c39 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15
  c40 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 16
  c42 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14
  c43 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15
  c44 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 16
  c45 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15
  c46 : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 16
  c48 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15
  c49 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16
  c50 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16
  c51 : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16
  c52 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13
  c53 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14
  c54 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15
  c55 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 16
  c56 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14
  c57 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 15
  c58 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 16
  c59 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15
  c60 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 16
  c61 : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 16
  c62 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14
  c63 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15
  c64 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 16
  c65 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15
  c66 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 16
  c67 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 16
  c68 : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15
  c69 : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16
  c70 : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16
  c71 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16
  c72 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14
  c73 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15
  c74 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 16
  c75 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15
  c76 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 16
  c77 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 16
  c78 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15
  c79 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16
  c80 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16
  c81 : ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16
  c82 : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15
  c83 : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16
  c84 : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16
  c85 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16
  c86 : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16
  c91 : ¬ v 5 ∨ ¬ v 18 ∨ v 10
  c95 : ¬ v 1 ∨ ¬ v 2 ∨ v 10 ∨ v 22 ∨ v 23
  c96 : ¬ v 1 ∨ ¬ v 2 ∨ v 10 ∨ v 22 ∨ ¬ v 19
  c127 : ¬ v 5 ∨ ¬ v 26 ∨ v 11
  c131 : ¬ v 1 ∨ ¬ v 2 ∨ v 11 ∨ v 30 ∨ v 31
  c132 : ¬ v 1 ∨ ¬ v 2 ∨ v 11 ∨ v 30 ∨ ¬ v 27
  c163 : ¬ v 5 ∨ ¬ v 34 ∨ v 12
  c167 : ¬ v 1 ∨ ¬ v 2 ∨ v 12 ∨ v 38 ∨ v 39
  c168 : ¬ v 1 ∨ ¬ v 2 ∨ v 12 ∨ v 38 ∨ ¬ v 35
  c199 : ¬ v 5 ∨ ¬ v 42 ∨ v 13
  c203 : ¬ v 1 ∨ ¬ v 2 ∨ v 13 ∨ v 46 ∨ v 47

structure Input1 (v : Nat → Prop) : Prop where
  c204 : ¬ v 1 ∨ ¬ v 2 ∨ v 13 ∨ v 46 ∨ ¬ v 43
  c235 : ¬ v 5 ∨ ¬ v 50 ∨ v 14
  c239 : ¬ v 1 ∨ ¬ v 2 ∨ v 14 ∨ v 54 ∨ v 55
  c240 : ¬ v 1 ∨ ¬ v 2 ∨ v 14 ∨ v 54 ∨ ¬ v 51
  c271 : ¬ v 5 ∨ ¬ v 58 ∨ v 15
  c275 : ¬ v 1 ∨ ¬ v 2 ∨ v 15 ∨ v 62 ∨ v 63
  c276 : ¬ v 1 ∨ ¬ v 2 ∨ v 15 ∨ v 62 ∨ ¬ v 59
  c307 : ¬ v 5 ∨ ¬ v 66 ∨ v 16
  c311 : ¬ v 1 ∨ ¬ v 2 ∨ v 16 ∨ v 70 ∨ v 71
  c312 : ¬ v 1 ∨ ¬ v 2 ∨ v 16 ∨ v 70 ∨ ¬ v 67
  c343 : v 18 ∨ v 19 ∨ v 20 ∨ v 21
  c344 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 20
  c345 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 21
  c346 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21
  c347 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 21
  c348 : v 74 ∨ v 75 ∨ v 76 ∨ v 77
  c349 : ¬ v 74 ∨ ¬ v 75
  c350 : ¬ v 74 ∨ ¬ v 76
  c351 : ¬ v 74 ∨ ¬ v 77
  c352 : ¬ v 75 ∨ ¬ v 76
  c353 : ¬ v 75 ∨ ¬ v 77
  c354 : ¬ v 76 ∨ ¬ v 77
  c355 : ¬ v 74 ∨ v 18
  c356 : ¬ v 75 ∨ v 19
  c357 : ¬ v 76 ∨ v 20
  c358 : ¬ v 77 ∨ v 21
  c359 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 81
  c360 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 82
  c361 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 83
  c362 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 84
  c364 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 82
  c365 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 83
  c366 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 84
  c368 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 83
  c369 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 84
  c370 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 85
  c371 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 83 ∨ ¬ v 84
  c372 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 83 ∨ ¬ v 85
  c373 : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 84 ∨ ¬ v 85
  c374 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82
  c375 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 83
  c376 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 84
  c377 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 85
  c378 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 83
  c379 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 84
  c380 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 85
  c381 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 84
  c382 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 85
  c383 : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 84 ∨ ¬ v 85
  c384 : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 83
  c385 : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84
  c386 : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 85
  c387 : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84
  c388 : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 85
  c389 : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 85
  c390 : ¬ v 78 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84
  c391 : ¬ v 78 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 85
  c392 : ¬ v 78 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85
  c393 : ¬ v 78 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85
  c396 : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 84
  c401 : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 84
  c403 : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 84 ∨ ¬ v 85
  c405 : ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84
  c407 : ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84
  c409 : ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 85
  c410 : ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84
  c411 : ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 85
  c412 : ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85
  c413 : ¬ v 79 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85
  c414 : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 83
  c415 : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84
  c416 : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 85
  c417 : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84
  c418 : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 85
  c419 : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 85
  c420 : ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84
  c422 : ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85
  c423 : ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85
  c424 : ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84
  c426 : ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85

structure Input2 (v : Nat → Prop) : Prop where
  c427 : ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85
  c428 : ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85
  c429 : v 86 ∨ v 19 ∨ v 20 ∨ v 21
  c430 : v 86 ∨ v 18 ∨ v 20 ∨ v 21
  c431 : v 86 ∨ v 18 ∨ v 19 ∨ v 21
  c432 : v 86 ∨ v 18 ∨ v 19 ∨ v 20
  c433 : ¬ v 74 ∨ ¬ v 1 ∨ v 78
  c434 : ¬ v 75 ∨ ¬ v 2 ∨ v 78
  c440 : ¬ v 18 ∨ ¬ v 19 ∨ v 78 ∨ ¬ v 1 ∨ ¬ v 2
  c443 : ¬ v 18 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 1 ∨ v 89
  c447 : ¬ v 18 ∨ ¬ v 21 ∨ v 78 ∨ ¬ v 1 ∨ v 90
  c451 : ¬ v 19 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 2 ∨ v 89
  c455 : ¬ v 19 ∨ ¬ v 21 ∨ v 78 ∨ ¬ v 2 ∨ v 90
  c457 : ¬ v 20 ∨ ¬ v 21 ∨ v 78 ∨ v 89 ∨ v 90
  c462 : v 19 ∨ v 20 ∨ v 21 ∨ v 78 ∨ ¬ v 1
  c465 : v 18 ∨ v 19 ∨ v 21 ∨ v 78 ∨ v 89
  c467 : v 18 ∨ v 19 ∨ v 20 ∨ v 78 ∨ v 90
  c469 : ¬ v 74 ∨ ¬ v 26 ∨ v 80
  c470 : ¬ v 75 ∨ ¬ v 27 ∨ v 80
  c471 : ¬ v 76 ∨ ¬ v 28 ∨ v 80
  c472 : ¬ v 77 ∨ ¬ v 29 ∨ v 80
  c474 : ¬ v 18 ∨ ¬ v 19 ∨ v 80 ∨ v 30 ∨ ¬ v 27
  c475 : ¬ v 18 ∨ ¬ v 19 ∨ v 80 ∨ ¬ v 26 ∨ v 31
  c476 : ¬ v 18 ∨ ¬ v 19 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 27
  c477 : ¬ v 18 ∨ ¬ v 20 ∨ v 80 ∨ v 30 ∨ v 32
  c478 : ¬ v 18 ∨ ¬ v 20 ∨ v 80 ∨ v 30 ∨ ¬ v 28
  c481 : ¬ v 18 ∨ ¬ v 21 ∨ v 80 ∨ v 30 ∨ v 33
  c482 : ¬ v 18 ∨ ¬ v 21 ∨ v 80 ∨ v 30 ∨ ¬ v 29
  c485 : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ v 31 ∨ v 32
  c486 : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ v 31 ∨ ¬ v 28
  c487 : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 27 ∨ v 32
  c488 : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 27 ∨ ¬ v 28
  c489 : ¬ v 19 ∨ ¬ v 21 ∨ v 80 ∨ v 31 ∨ v 33
  c490 : ¬ v 19 ∨ ¬ v 21 ∨ v 80 ∨ v 31 ∨ ¬ v 29
  c494 : ¬ v 20 ∨ ¬ v 21 ∨ v 80 ∨ v 32 ∨ ¬ v 29
  c496 : ¬ v 20 ∨ ¬ v 21 ∨ v 80 ∨ ¬ v 28 ∨ ¬ v 29
  c497 : v 19 ∨ v 20 ∨ v 21 ∨ v 80 ∨ v 30
  c498 : v 19 ∨ v 20 ∨ v 21 ∨ v 80 ∨ ¬ v 26
  c499 : v 18 ∨ v 20 ∨ v 21 ∨ v 80 ∨ v 31
  c500 : v 18 ∨ v 20 ∨ v 21 ∨ v 80 ∨ ¬ v 27
  c501 : v 18 ∨ v 19 ∨ v 21 ∨ v 80 ∨ v 32
  c502 : v 18 ∨ v 19 ∨ v 21 ∨ v 80 ∨ ¬ v 28
  c504 : v 18 ∨ v 19 ∨ v 20 ∨ v 80 ∨ ¬ v 29
  c505 : ¬ v 74 ∨ ¬ v 34 ∨ v 81
  c506 : ¬ v 75 ∨ ¬ v 35 ∨ v 81
  c507 : ¬ v 76 ∨ ¬ v 36 ∨ v 81
  c508 : ¬ v 77 ∨ ¬ v 37 ∨ v 81
  c509 : ¬ v 18 ∨ ¬ v 19 ∨ v 81 ∨ v 38 ∨ v 39
  c510 : ¬ v 18 ∨ ¬ v 19 ∨ v 81 ∨ v 38 ∨ ¬ v 35
  c513 : ¬ v 18 ∨ ¬ v 20 ∨ v 81 ∨ v 38 ∨ v 40
  c514 : ¬ v 18 ∨ ¬ v 20 ∨ v 81 ∨ v 38 ∨ ¬ v 36
  c516 : ¬ v 18 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 34 ∨ ¬ v 36
  c517 : ¬ v 18 ∨ ¬ v 21 ∨ v 81 ∨ v 38 ∨ v 41
  c518 : ¬ v 18 ∨ ¬ v 21 ∨ v 81 ∨ v 38 ∨ ¬ v 37
  c521 : ¬ v 19 ∨ ¬ v 20 ∨ v 81 ∨ v 39 ∨ v 40
  c522 : ¬ v 19 ∨ ¬ v 20 ∨ v 81 ∨ v 39 ∨ ¬ v 36
  c523 : ¬ v 19 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 35 ∨ v 40
  c525 : ¬ v 19 ∨ ¬ v 21 ∨ v 81 ∨ v 39 ∨ v 41
  c526 : ¬ v 19 ∨ ¬ v 21 ∨ v 81 ∨ v 39 ∨ ¬ v 37
  c528 : ¬ v 19 ∨ ¬ v 21 ∨ v 81 ∨ ¬ v 35 ∨ ¬ v 37
  c529 : ¬ v 20 ∨ ¬ v 21 ∨ v 81 ∨ v 40 ∨ v 41
  c530 : ¬ v 20 ∨ ¬ v 21 ∨ v 81 ∨ v 40 ∨ ¬ v 37
  c533 : v 19 ∨ v 20 ∨ v 21 ∨ v 81 ∨ v 38
  c535 : v 18 ∨ v 20 ∨ v 21 ∨ v 81 ∨ v 39
  c536 : v 18 ∨ v 20 ∨ v 21 ∨ v 81 ∨ ¬ v 35
  c537 : v 18 ∨ v 19 ∨ v 21 ∨ v 81 ∨ v 40
  c538 : v 18 ∨ v 19 ∨ v 21 ∨ v 81 ∨ ¬ v 36
  c540 : v 18 ∨ v 19 ∨ v 20 ∨ v 81 ∨ ¬ v 37
  c541 : ¬ v 74 ∨ ¬ v 42 ∨ v 82
  c542 : ¬ v 75 ∨ ¬ v 43 ∨ v 82
  c543 : ¬ v 76 ∨ ¬ v 44 ∨ v 82
  c544 : ¬ v 77 ∨ ¬ v 45 ∨ v 82
  c545 : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ v 46 ∨ v 47
  c546 : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ v 46 ∨ ¬ v 43
  c547 : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ ¬ v 42 ∨ v 47
  c548 : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ ¬ v 42 ∨ ¬ v 43
  c549 : ¬ v 18 ∨ ¬ v 20 ∨ v 82 ∨ v 46 ∨ v 48
  c550 : ¬ v 18 ∨ ¬ v 20 ∨ v 82 ∨ v 46 ∨ ¬ v 44
  c551 : ¬ v 18 ∨ ¬ v 20 ∨ v 82 ∨ ¬ v 42 ∨ v 48
  c553 : ¬ v 18 ∨ ¬ v 21 ∨ v 82 ∨ v 46 ∨ v 49

structure Input3 (v : Nat → Prop) : Prop where
  c554 : ¬ v 18 ∨ ¬ v 21 ∨ v 82 ∨ v 46 ∨ ¬ v 45
  c556 : ¬ v 18 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 42 ∨ ¬ v 45
  c557 : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ v 47 ∨ v 48
  c558 : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ v 47 ∨ ¬ v 44
  c559 : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ ¬ v 43 ∨ v 48
  c560 : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ ¬ v 43 ∨ ¬ v 44
  c561 : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ v 47 ∨ v 49
  c562 : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ v 47 ∨ ¬ v 45
  c563 : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 43 ∨ v 49
  c564 : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 43 ∨ ¬ v 45
  c565 : ¬ v 20 ∨ ¬ v 21 ∨ v 82 ∨ v 48 ∨ v 49
  c567 : ¬ v 20 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 44 ∨ v 49
  c569 : v 19 ∨ v 20 ∨ v 21 ∨ v 82 ∨ v 46
  c570 : v 19 ∨ v 20 ∨ v 21 ∨ v 82 ∨ ¬ v 42
  c571 : v 18 ∨ v 20 ∨ v 21 ∨ v 82 ∨ v 47
  c572 : v 18 ∨ v 20 ∨ v 21 ∨ v 82 ∨ ¬ v 43
  c573 : v 18 ∨ v 19 ∨ v 21 ∨ v 82 ∨ v 48
  c574 : v 18 ∨ v 19 ∨ v 21 ∨ v 82 ∨ ¬ v 44
  c575 : v 18 ∨ v 19 ∨ v 20 ∨ v 82 ∨ v 49
  c576 : v 18 ∨ v 19 ∨ v 20 ∨ v 82 ∨ ¬ v 45
  c577 : ¬ v 74 ∨ ¬ v 50 ∨ v 83
  c578 : ¬ v 75 ∨ ¬ v 51 ∨ v 83
  c579 : ¬ v 76 ∨ ¬ v 52 ∨ v 83
  c580 : ¬ v 77 ∨ ¬ v 53 ∨ v 83
  c581 : ¬ v 18 ∨ ¬ v 19 ∨ v 83 ∨ v 54 ∨ v 55
  c582 : ¬ v 18 ∨ ¬ v 19 ∨ v 83 ∨ v 54 ∨ ¬ v 51
  c583 : ¬ v 18 ∨ ¬ v 19 ∨ v 83 ∨ ¬ v 50 ∨ v 55
  c585 : ¬ v 18 ∨ ¬ v 20 ∨ v 83 ∨ v 54 ∨ v 56
  c586 : ¬ v 18 ∨ ¬ v 20 ∨ v 83 ∨ v 54 ∨ ¬ v 52
  c589 : ¬ v 18 ∨ ¬ v 21 ∨ v 83 ∨ v 54 ∨ v 57
  c590 : ¬ v 18 ∨ ¬ v 21 ∨ v 83 ∨ v 54 ∨ ¬ v 53
  c593 : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ v 55 ∨ v 56
  c594 : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ v 55 ∨ ¬ v 52
  c595 : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ ¬ v 51 ∨ v 56
  c596 : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ ¬ v 51 ∨ ¬ v 52
  c597 : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ v 55 ∨ v 57
  c598 : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ v 55 ∨ ¬ v 53
  c599 : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ ¬ v 51 ∨ v 57
  c600 : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ ¬ v 51 ∨ ¬ v 53
  c601 : ¬ v 20 ∨ ¬ v 21 ∨ v 83 ∨ v 56 ∨ v 57
  c602 : ¬ v 20 ∨ ¬ v 21 ∨ v 83 ∨ v 56 ∨ ¬ v 53
  c603 : ¬ v 20 ∨ ¬ v 21 ∨ v 83 ∨ ¬ v 52 ∨ v 57
  c605 : v 19 ∨ v 20 ∨ v 21 ∨ v 83 ∨ v 54
  c606 : v 19 ∨ v 20 ∨ v 21 ∨ v 83 ∨ ¬ v 50
  c607 : v 18 ∨ v 20 ∨ v 21 ∨ v 83 ∨ v 55
  c608 : v 18 ∨ v 20 ∨ v 21 ∨ v 83 ∨ ¬ v 51
  c609 : v 18 ∨ v 19 ∨ v 21 ∨ v 83 ∨ v 56
  c610 : v 18 ∨ v 19 ∨ v 21 ∨ v 83 ∨ ¬ v 52
  c611 : v 18 ∨ v 19 ∨ v 20 ∨ v 83 ∨ v 57
  c613 : ¬ v 74 ∨ ¬ v 58 ∨ v 84
  c614 : ¬ v 75 ∨ ¬ v 59 ∨ v 84
  c615 : ¬ v 76 ∨ ¬ v 60 ∨ v 84
  c617 : ¬ v 18 ∨ ¬ v 19 ∨ v 84 ∨ v 62 ∨ v 63
  c618 : ¬ v 18 ∨ ¬ v 19 ∨ v 84 ∨ v 62 ∨ ¬ v 59
  c619 : ¬ v 18 ∨ ¬ v 19 ∨ v 84 ∨ ¬ v 58 ∨ v 63
  c621 : ¬ v 18 ∨ ¬ v 20 ∨ v 84 ∨ v 62 ∨ v 64
  c622 : ¬ v 18 ∨ ¬ v 20 ∨ v 84 ∨ v 62 ∨ ¬ v 60
  c625 : ¬ v 18 ∨ ¬ v 21 ∨ v 84 ∨ v 62 ∨ v 65
  c626 : ¬ v 18 ∨ ¬ v 21 ∨ v 84 ∨ v 62 ∨ ¬ v 61
  c628 : ¬ v 18 ∨ ¬ v 21 ∨ v 84 ∨ ¬ v 58 ∨ ¬ v 61
  c629 : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ v 63 ∨ v 64
  c630 : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ v 63 ∨ ¬ v 60
  c631 : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ ¬ v 59 ∨ v 64
  c632 : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ ¬ v 59 ∨ ¬ v 60
  c633 : ¬ v 19 ∨ ¬ v 21 ∨ v 84 ∨ v 63 ∨ v 65
  c634 : ¬ v 19 ∨ ¬ v 21 ∨ v 84 ∨ v 63 ∨ ¬ v 61
  c638 : ¬ v 20 ∨ ¬ v 21 ∨ v 84 ∨ v 64 ∨ ¬ v 61
  c641 : v 19 ∨ v 20 ∨ v 21 ∨ v 84 ∨ v 62
  c642 : v 19 ∨ v 20 ∨ v 21 ∨ v 84 ∨ ¬ v 58
  c643 : v 18 ∨ v 20 ∨ v 21 ∨ v 84 ∨ v 63
  c644 : v 18 ∨ v 20 ∨ v 21 ∨ v 84 ∨ ¬ v 59
  c645 : v 18 ∨ v 19 ∨ v 21 ∨ v 84 ∨ v 64
  c646 : v 18 ∨ v 19 ∨ v 21 ∨ v 84 ∨ ¬ v 60
  c647 : v 18 ∨ v 19 ∨ v 20 ∨ v 84 ∨ v 65
  c648 : v 18 ∨ v 19 ∨ v 20 ∨ v 84 ∨ ¬ v 61
  c649 : ¬ v 74 ∨ ¬ v 66 ∨ v 85
  c650 : ¬ v 75 ∨ ¬ v 67 ∨ v 85
  c651 : ¬ v 76 ∨ ¬ v 68 ∨ v 85
  c652 : ¬ v 77 ∨ ¬ v 69 ∨ v 85
  c653 : ¬ v 18 ∨ ¬ v 19 ∨ v 85 ∨ v 70 ∨ v 71

structure Input4 (v : Nat → Prop) : Prop where
  c654 : ¬ v 18 ∨ ¬ v 19 ∨ v 85 ∨ v 70 ∨ ¬ v 67
  c657 : ¬ v 18 ∨ ¬ v 20 ∨ v 85 ∨ v 70 ∨ v 72
  c658 : ¬ v 18 ∨ ¬ v 20 ∨ v 85 ∨ v 70 ∨ ¬ v 68
  c660 : ¬ v 18 ∨ ¬ v 20 ∨ v 85 ∨ ¬ v 66 ∨ ¬ v 68
  c661 : ¬ v 18 ∨ ¬ v 21 ∨ v 85 ∨ v 70 ∨ v 73
  c662 : ¬ v 18 ∨ ¬ v 21 ∨ v 85 ∨ v 70 ∨ ¬ v 69
  c664 : ¬ v 18 ∨ ¬ v 21 ∨ v 85 ∨ ¬ v 66 ∨ ¬ v 69
  c665 : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ v 71 ∨ v 72
  c666 : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ v 71 ∨ ¬ v 68
  c667 : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ ¬ v 67 ∨ v 72
  c668 : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ ¬ v 67 ∨ ¬ v 68
  c669 : ¬ v 19 ∨ ¬ v 21 ∨ v 85 ∨ v 71 ∨ v 73
  c670 : ¬ v 19 ∨ ¬ v 21 ∨ v 85 ∨ v 71 ∨ ¬ v 69
  c672 : ¬ v 19 ∨ ¬ v 21 ∨ v 85 ∨ ¬ v 67 ∨ ¬ v 69
  c674 : ¬ v 20 ∨ ¬ v 21 ∨ v 85 ∨ v 72 ∨ ¬ v 69
  c675 : ¬ v 20 ∨ ¬ v 21 ∨ v 85 ∨ ¬ v 68 ∨ v 73
  c677 : v 19 ∨ v 20 ∨ v 21 ∨ v 85 ∨ v 70
  c679 : v 18 ∨ v 20 ∨ v 21 ∨ v 85 ∨ v 71
  c681 : v 18 ∨ v 19 ∨ v 21 ∨ v 85 ∨ v 72
  c682 : v 18 ∨ v 19 ∨ v 21 ∨ v 85 ∨ ¬ v 68
  c683 : v 18 ∨ v 19 ∨ v 20 ∨ v 85 ∨ v 73
  c685 : v 26 ∨ v 27 ∨ v 28 ∨ v 29
  c686 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 28
  c687 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29
  c688 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 29
  c689 : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 29
  c690 : v 91 ∨ v 92 ∨ v 93 ∨ v 94
  c691 : ¬ v 91 ∨ ¬ v 92
  c692 : ¬ v 91 ∨ ¬ v 93
  c693 : ¬ v 91 ∨ ¬ v 94
  c694 : ¬ v 92 ∨ ¬ v 93
  c695 : ¬ v 92 ∨ ¬ v 94
  c696 : ¬ v 93 ∨ ¬ v 94
  c697 : ¬ v 91 ∨ v 26
  c698 : ¬ v 92 ∨ v 27
  c699 : ¬ v 93 ∨ v 28
  c700 : ¬ v 94 ∨ v 29
  c702 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 99
  c703 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 100
  c704 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 101
  c705 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 102
  c706 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99
  c707 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 100
  c708 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 101
  c709 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 102
  c710 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 100
  c711 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 101
  c712 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 102
  c713 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 101
  c714 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 102
  c715 : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 101 ∨ ¬ v 102
  c716 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99
  c717 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100
  c719 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 102
  c720 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100
  c721 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 101
  c722 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 102
  c723 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 101
  c724 : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 102
  c726 : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100
  c727 : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101
  c728 : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 102
  c729 : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101
  c730 : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 102
  c731 : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 101 ∨ ¬ v 102
  c732 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101
  c733 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102
  c734 : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102
  c735 : ¬ v 95 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102
  c737 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100
  c738 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 101
  c739 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 102
  c740 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100
  c741 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 101
  c743 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 101
  c744 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 102
  c745 : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 101 ∨ ¬ v 102
  c746 : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100
  c747 : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101
  c748 : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 102

structure Input5 (v : Nat → Prop) : Prop where
  c749 : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101
  c750 : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 102
  c751 : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 101 ∨ ¬ v 102
  c752 : ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101
  c753 : ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102
  c754 : ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102
  c755 : ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102
  c756 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100
  c757 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101
  c758 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 102
  c759 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101
  c760 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 102
  c761 : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 101 ∨ ¬ v 102
  c762 : ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101
  c763 : ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102
  c764 : ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102
  c765 : ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102
  c766 : ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101
  c767 : ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102
  c768 : ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102
  c769 : ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102
  c770 : ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102
  c771 : v 103 ∨ v 27 ∨ v 28 ∨ v 29
  c772 : v 103 ∨ v 26 ∨ v 28 ∨ v 29
  c773 : v 103 ∨ v 26 ∨ v 27 ∨ v 29
  c774 : v 103 ∨ v 26 ∨ v 27 ∨ v 28
  c775 : ¬ v 91 ∨ ¬ v 1 ∨ v 95
  c776 : ¬ v 92 ∨ ¬ v 2 ∨ v 95
  c782 : ¬ v 26 ∨ ¬ v 27 ∨ v 95 ∨ ¬ v 1 ∨ ¬ v 2
  c785 : ¬ v 26 ∨ ¬ v 28 ∨ v 95 ∨ ¬ v 1 ∨ v 89
  c787 : ¬ v 26 ∨ ¬ v 29 ∨ v 95 ∨ v 87 ∨ v 90
  c789 : ¬ v 26 ∨ ¬ v 29 ∨ v 95 ∨ ¬ v 1 ∨ v 90
  c791 : ¬ v 27 ∨ ¬ v 28 ∨ v 95 ∨ v 88 ∨ v 89
  c793 : ¬ v 27 ∨ ¬ v 28 ∨ v 95 ∨ ¬ v 2 ∨ v 89
  c795 : ¬ v 27 ∨ ¬ v 29 ∨ v 95 ∨ v 88 ∨ v 90
  c797 : ¬ v 27 ∨ ¬ v 29 ∨ v 95 ∨ ¬ v 2 ∨ v 90
  c799 : ¬ v 28 ∨ ¬ v 29 ∨ v 95 ∨ v 89 ∨ v 90
  c804 : v 27 ∨ v 28 ∨ v 29 ∨ v 95 ∨ ¬ v 1
  c806 : v 26 ∨ v 28 ∨ v 29 ∨ v 95 ∨ ¬ v 2
  c807 : v 26 ∨ v 27 ∨ v 29 ∨ v 95 ∨ v 89
  c809 : v 26 ∨ v 27 ∨ v 28 ∨ v 95 ∨ v 90
  c811 : ¬ v 91 ∨ ¬ v 18 ∨ v 96
  c812 : ¬ v 92 ∨ ¬ v 19 ∨ v 96
  c813 : ¬ v 93 ∨ ¬ v 20 ∨ v 96
  c814 : ¬ v 94 ∨ ¬ v 21 ∨ v 96
  c817 : ¬ v 26 ∨ ¬ v 27 ∨ v 96 ∨ ¬ v 18 ∨ v 23
  c818 : ¬ v 26 ∨ ¬ v 27 ∨ v 96 ∨ ¬ v 18 ∨ ¬ v 19
  c821 : ¬ v 26 ∨ ¬ v 28 ∨ v 96 ∨ ¬ v 18 ∨ v 24
  c825 : ¬ v 26 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 18 ∨ v 25
  c827 : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ v 23 ∨ v 24
  c828 : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ v 23 ∨ ¬ v 20
  c829 : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ ¬ v 19 ∨ v 24
  c830 : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ ¬ v 19 ∨ ¬ v 20
  c831 : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ v 23 ∨ v 25
  c832 : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ v 23 ∨ ¬ v 21
  c833 : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 19 ∨ v 25
  c834 : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 19 ∨ ¬ v 21
  c835 : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ v 24 ∨ v 25
  c836 : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ v 24 ∨ ¬ v 21
  c837 : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 20 ∨ v 25
  c838 : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 20 ∨ ¬ v 21
  c839 : v 27 ∨ v 28 ∨ v 29 ∨ v 96 ∨ v 22
  c840 : v 27 ∨ v 28 ∨ v 29 ∨ v 96 ∨ ¬ v 18
  c841 : v 26 ∨ v 28 ∨ v 29 ∨ v 96 ∨ v 23
  c842 : v 26 ∨ v 28 ∨ v 29 ∨ v 96 ∨ ¬ v 19
  c843 : v 26 ∨ v 27 ∨ v 29 ∨ v 96 ∨ v 24
  c844 : v 26 ∨ v 27 ∨ v 29 ∨ v 96 ∨ ¬ v 20
  c845 : v 26 ∨ v 27 ∨ v 28 ∨ v 96 ∨ v 25
  c846 : v 26 ∨ v 27 ∨ v 28 ∨ v 96 ∨ ¬ v 21
  c847 : ¬ v 91 ∨ ¬ v 34 ∨ v 98
  c848 : ¬ v 92 ∨ ¬ v 35 ∨ v 98
  c849 : ¬ v 93 ∨ ¬ v 36 ∨ v 98
  c850 : ¬ v 94 ∨ ¬ v 37 ∨ v 98
  c851 : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ v 38 ∨ v 39
  c852 : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ v 38 ∨ ¬ v 35
  c853 : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ ¬ v 34 ∨ v 39
  c854 : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ ¬ v 34 ∨ ¬ v 35
  c855 : ¬ v 26 ∨ ¬ v 28 ∨ v 98 ∨ v 38 ∨ v 40
  c856 : ¬ v 26 ∨ ¬ v 28 ∨ v 98 ∨ v 38 ∨ ¬ v 36
  c857 : ¬ v 26 ∨ ¬ v 28 ∨ v 98 ∨ ¬ v 34 ∨ v 40

structure Input6 (v : Nat → Prop) : Prop where
  c863 : ¬ v 27 ∨ ¬ v 28 ∨ v 98 ∨ v 39 ∨ v 40
  c864 : ¬ v 27 ∨ ¬ v 28 ∨ v 98 ∨ v 39 ∨ ¬ v 36
  c865 : ¬ v 27 ∨ ¬ v 28 ∨ v 98 ∨ ¬ v 35 ∨ v 40
  c867 : ¬ v 27 ∨ ¬ v 29 ∨ v 98 ∨ v 39 ∨ v 41
  c868 : ¬ v 27 ∨ ¬ v 29 ∨ v 98 ∨ v 39 ∨ ¬ v 37
  c870 : ¬ v 27 ∨ ¬ v 29 ∨ v 98 ∨ ¬ v 35 ∨ ¬ v 37
  c871 : ¬ v 28 ∨ ¬ v 29 ∨ v 98 ∨ v 40 ∨ v 41
  c872 : ¬ v 28 ∨ ¬ v 29 ∨ v 98 ∨ v 40 ∨ ¬ v 37
  c874 : ¬ v 28 ∨ ¬ v 29 ∨ v 98 ∨ ¬ v 36 ∨ ¬ v 37
  c875 : v 27 ∨ v 28 ∨ v 29 ∨ v 98 ∨ v 38
  c877 : v 26 ∨ v 28 ∨ v 29 ∨ v 98 ∨ v 39
  c878 : v 26 ∨ v 28 ∨ v 29 ∨ v 98 ∨ ¬ v 35
  c879 : v 26 ∨ v 27 ∨ v 29 ∨ v 98 ∨ v 40
  c880 : v 26 ∨ v 27 ∨ v 29 ∨ v 98 ∨ ¬ v 36
  c882 : v 26 ∨ v 27 ∨ v 28 ∨ v 98 ∨ ¬ v 37
  c884 : ¬ v 92 ∨ ¬ v 43 ∨ v 99
  c885 : ¬ v 93 ∨ ¬ v 44 ∨ v 99
  c886 : ¬ v 94 ∨ ¬ v 45 ∨ v 99
  c888 : ¬ v 26 ∨ ¬ v 27 ∨ v 99 ∨ v 46 ∨ ¬ v 43
  c891 : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ v 46 ∨ v 48
  c892 : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ v 46 ∨ ¬ v 44
  c893 : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 42 ∨ v 48
  c894 : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 42 ∨ ¬ v 44
  c895 : ¬ v 26 ∨ ¬ v 29 ∨ v 99 ∨ v 46 ∨ v 49
  c896 : ¬ v 26 ∨ ¬ v 29 ∨ v 99 ∨ v 46 ∨ ¬ v 45
  c897 : ¬ v 26 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 42 ∨ v 49
  c899 : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ v 47 ∨ v 48
  c900 : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ v 47 ∨ ¬ v 44
  c901 : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 43 ∨ v 48
  c902 : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 43 ∨ ¬ v 44
  c903 : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ v 47 ∨ v 49
  c904 : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ v 47 ∨ ¬ v 45
  c905 : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 43 ∨ v 49
  c906 : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 43 ∨ ¬ v 45
  c907 : ¬ v 28 ∨ ¬ v 29 ∨ v 99 ∨ v 48 ∨ v 49
  c908 : ¬ v 28 ∨ ¬ v 29 ∨ v 99 ∨ v 48 ∨ ¬ v 45
  c909 : ¬ v 28 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 44 ∨ v 49
  c911 : v 27 ∨ v 28 ∨ v 29 ∨ v 99 ∨ v 46
  c913 : v 26 ∨ v 28 ∨ v 29 ∨ v 99 ∨ v 47
  c914 : v 26 ∨ v 28 ∨ v 29 ∨ v 99 ∨ ¬ v 43
  c915 : v 26 ∨ v 27 ∨ v 29 ∨ v 99 ∨ v 48
  c916 : v 26 ∨ v 27 ∨ v 29 ∨ v 99 ∨ ¬ v 44
  c917 : v 26 ∨ v 27 ∨ v 28 ∨ v 99 ∨ v 49
  c918 : v 26 ∨ v 27 ∨ v 28 ∨ v 99 ∨ ¬ v 45
  c920 : ¬ v 92 ∨ ¬ v 51 ∨ v 100
  c921 : ¬ v 93 ∨ ¬ v 52 ∨ v 100
  c922 : ¬ v 94 ∨ ¬ v 53 ∨ v 100
  c924 : ¬ v 26 ∨ ¬ v 27 ∨ v 100 ∨ v 54 ∨ ¬ v 51
  c925 : ¬ v 26 ∨ ¬ v 27 ∨ v 100 ∨ ¬ v 50 ∨ v 55
  c927 : ¬ v 26 ∨ ¬ v 28 ∨ v 100 ∨ v 54 ∨ v 56
  c928 : ¬ v 26 ∨ ¬ v 28 ∨ v 100 ∨ v 54 ∨ ¬ v 52
  c929 : ¬ v 26 ∨ ¬ v 28 ∨ v 100 ∨ ¬ v 50 ∨ v 56
  c931 : ¬ v 26 ∨ ¬ v 29 ∨ v 100 ∨ v 54 ∨ v 57
  c932 : ¬ v 26 ∨ ¬ v 29 ∨ v 100 ∨ v 54 ∨ ¬ v 53
  c933 : ¬ v 26 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 50 ∨ v 57
  c935 : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ v 55 ∨ v 56
  c936 : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ v 55 ∨ ¬ v 52
  c937 : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ ¬ v 51 ∨ v 56
  c938 : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ ¬ v 51 ∨ ¬ v 52
  c939 : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ v 55 ∨ v 57
  c940 : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ v 55 ∨ ¬ v 53
  c941 : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 51 ∨ v 57
  c942 : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 51 ∨ ¬ v 53
  c943 : ¬ v 28 ∨ ¬ v 29 ∨ v 100 ∨ v 56 ∨ v 57
  c944 : ¬ v 28 ∨ ¬ v 29 ∨ v 100 ∨ v 56 ∨ ¬ v 53
  c945 : ¬ v 28 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 52 ∨ v 57
  c947 : v 27 ∨ v 28 ∨ v 29 ∨ v 100 ∨ v 54
  c949 : v 26 ∨ v 28 ∨ v 29 ∨ v 100 ∨ v 55
  c950 : v 26 ∨ v 28 ∨ v 29 ∨ v 100 ∨ ¬ v 51
  c951 : v 26 ∨ v 27 ∨ v 29 ∨ v 100 ∨ v 56
  c952 : v 26 ∨ v 27 ∨ v 29 ∨ v 100 ∨ ¬ v 52
  c953 : v 26 ∨ v 27 ∨ v 28 ∨ v 100 ∨ v 57
  c954 : v 26 ∨ v 27 ∨ v 28 ∨ v 100 ∨ ¬ v 53
  c955 : ¬ v 91 ∨ ¬ v 58 ∨ v 101
  c956 : ¬ v 92 ∨ ¬ v 59 ∨ v 101
  c957 : ¬ v 93 ∨ ¬ v 60 ∨ v 101
  c958 : ¬ v 94 ∨ ¬ v 61 ∨ v 101
  c960 : ¬ v 26 ∨ ¬ v 27 ∨ v 101 ∨ v 62 ∨ ¬ v 59
  c963 : ¬ v 26 ∨ ¬ v 28 ∨ v 101 ∨ v 62 ∨ v 64
  c964 : ¬ v 26 ∨ ¬ v 28 ∨ v 101 ∨ v 62 ∨ ¬ v 60

structure Input7 (v : Nat → Prop) : Prop where
  c965 : ¬ v 26 ∨ ¬ v 28 ∨ v 101 ∨ ¬ v 58 ∨ v 64
  c967 : ¬ v 26 ∨ ¬ v 29 ∨ v 101 ∨ v 62 ∨ v 65
  c968 : ¬ v 26 ∨ ¬ v 29 ∨ v 101 ∨ v 62 ∨ ¬ v 61
  c971 : ¬ v 27 ∨ ¬ v 28 ∨ v 101 ∨ v 63 ∨ v 64
  c972 : ¬ v 27 ∨ ¬ v 28 ∨ v 101 ∨ v 63 ∨ ¬ v 60
  c973 : ¬ v 27 ∨ ¬ v 28 ∨ v 101 ∨ ¬ v 59 ∨ v 64
  c975 : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ v 63 ∨ v 65
  c976 : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ v 63 ∨ ¬ v 61
  c977 : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 59 ∨ v 65
  c978 : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 59 ∨ ¬ v 61
  c979 : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ v 64 ∨ v 65
  c980 : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ v 64 ∨ ¬ v 61
  c981 : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 60 ∨ v 65
  c982 : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 60 ∨ ¬ v 61
  c983 : v 27 ∨ v 28 ∨ v 29 ∨ v 101 ∨ v 62
  c985 : v 26 ∨ v 28 ∨ v 29 ∨ v 101 ∨ v 63
  c986 : v 26 ∨ v 28 ∨ v 29 ∨ v 101 ∨ ¬ v 59
  c987 : v 26 ∨ v 27 ∨ v 29 ∨ v 101 ∨ v 64
  c988 : v 26 ∨ v 27 ∨ v 29 ∨ v 101 ∨ ¬ v 60
  c989 : v 26 ∨ v 27 ∨ v 28 ∨ v 101 ∨ v 65
  c990 : v 26 ∨ v 27 ∨ v 28 ∨ v 101 ∨ ¬ v 61
  c991 : ¬ v 91 ∨ ¬ v 66 ∨ v 102
  c992 : ¬ v 92 ∨ ¬ v 67 ∨ v 102
  c993 : ¬ v 93 ∨ ¬ v 68 ∨ v 102
  c994 : ¬ v 94 ∨ ¬ v 69 ∨ v 102
  c995 : ¬ v 26 ∨ ¬ v 27 ∨ v 102 ∨ v 70 ∨ v 71
  c996 : ¬ v 26 ∨ ¬ v 27 ∨ v 102 ∨ v 70 ∨ ¬ v 67
  c997 : ¬ v 26 ∨ ¬ v 27 ∨ v 102 ∨ ¬ v 66 ∨ v 71
  c999 : ¬ v 26 ∨ ¬ v 28 ∨ v 102 ∨ v 70 ∨ v 72
  c1000 : ¬ v 26 ∨ ¬ v 28 ∨ v 102 ∨ v 70 ∨ ¬ v 68
  c1003 : ¬ v 26 ∨ ¬ v 29 ∨ v 102 ∨ v 70 ∨ v 73
  c1004 : ¬ v 26 ∨ ¬ v 29 ∨ v 102 ∨ v 70 ∨ ¬ v 69
  c1006 : ¬ v 26 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 66 ∨ ¬ v 69
  c1007 : ¬ v 27 ∨ ¬ v 28 ∨ v 102 ∨ v 71 ∨ v 72
  c1008 : ¬ v 27 ∨ ¬ v 28 ∨ v 102 ∨ v 71 ∨ ¬ v 68
  c1009 : ¬ v 27 ∨ ¬ v 28 ∨ v 102 ∨ ¬ v 67 ∨ v 72
  c1011 : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ v 71 ∨ v 73
  c1012 : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ v 71 ∨ ¬ v 69
  c1013 : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 67 ∨ v 73
  c1014 : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 67 ∨ ¬ v 69
  c1015 : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ v 72 ∨ v 73
  c1016 : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ v 72 ∨ ¬ v 69
  c1017 : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 68 ∨ v 73
  c1018 : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 68 ∨ ¬ v 69
  c1019 : v 27 ∨ v 28 ∨ v 29 ∨ v 102 ∨ v 70
  c1021 : v 26 ∨ v 28 ∨ v 29 ∨ v 102 ∨ v 71
  c1023 : v 26 ∨ v 27 ∨ v 29 ∨ v 102 ∨ v 72
  c1024 : v 26 ∨ v 27 ∨ v 29 ∨ v 102 ∨ ¬ v 68
  c1025 : v 26 ∨ v 27 ∨ v 28 ∨ v 102 ∨ v 73
  c1026 : v 26 ∨ v 27 ∨ v 28 ∨ v 102 ∨ ¬ v 69
  c1027 : v 34 ∨ v 35 ∨ v 36 ∨ v 37
  c1028 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36
  c1029 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 37
  c1030 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 37
  c1031 : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 37
  c1032 : v 104 ∨ v 105 ∨ v 106 ∨ v 107
  c1034 : ¬ v 104 ∨ ¬ v 106
  c1036 : ¬ v 105 ∨ ¬ v 106
  c1037 : ¬ v 105 ∨ ¬ v 107
  c1038 : ¬ v 106 ∨ ¬ v 107
  c1039 : ¬ v 104 ∨ v 34
  c1040 : ¬ v 105 ∨ v 35
  c1041 : ¬ v 106 ∨ v 36
  c1042 : ¬ v 107 ∨ v 37
  c1044 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112
  c1045 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 113
  c1046 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 114
  c1047 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 115
  c1054 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 115
  c1056 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 113 ∨ ¬ v 115
  c1057 : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 114 ∨ ¬ v 115
  c1058 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112
  c1062 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113
  c1063 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 114
  c1064 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 115
  c1065 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 114
  c1066 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 115
  c1067 : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 114 ∨ ¬ v 115
  c1068 : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113
  c1069 : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114

structure Input8 (v : Nat → Prop) : Prop where
  c1070 : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 115
  c1072 : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115
  c1073 : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 114 ∨ ¬ v 115
  c1074 : ¬ v 108 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114
  c1075 : ¬ v 108 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115
  c1076 : ¬ v 108 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115
  c1077 : ¬ v 108 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115
  c1078 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112
  c1081 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 115
  c1082 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113
  c1083 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 114
  c1084 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 115
  c1085 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 114
  c1086 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 115
  c1087 : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 114 ∨ ¬ v 115
  c1088 : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113
  c1089 : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114
  c1090 : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 115
  c1091 : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 114
  c1092 : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115
  c1093 : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 114 ∨ ¬ v 115
  c1094 : ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114
  c1095 : ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115
  c1096 : ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115
  c1097 : ¬ v 109 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115
  c1098 : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113
  c1099 : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114
  c1100 : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 115
  c1101 : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 114
  c1102 : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115
  c1103 : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 114 ∨ ¬ v 115
  c1104 : ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114
  c1105 : ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115
  c1106 : ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115
  c1107 : ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115
  c1108 : ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114
  c1109 : ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115
  c1110 : ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115
  c1111 : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115
  c1112 : ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115
  c1113 : v 116 ∨ v 35 ∨ v 36 ∨ v 37
  c1114 : v 116 ∨ v 34 ∨ v 36 ∨ v 37
  c1115 : v 116 ∨ v 34 ∨ v 35 ∨ v 37
  c1116 : v 116 ∨ v 34 ∨ v 35 ∨ v 36
  c1117 : ¬ v 104 ∨ ¬ v 1 ∨ v 108
  c1118 : ¬ v 105 ∨ ¬ v 2 ∨ v 108
  c1127 : ¬ v 34 ∨ ¬ v 36 ∨ v 108 ∨ ¬ v 1 ∨ v 89
  c1129 : ¬ v 34 ∨ ¬ v 37 ∨ v 108 ∨ v 87 ∨ v 90
  c1131 : ¬ v 34 ∨ ¬ v 37 ∨ v 108 ∨ ¬ v 1 ∨ v 90
  c1135 : ¬ v 35 ∨ ¬ v 36 ∨ v 108 ∨ ¬ v 2 ∨ v 89
  c1139 : ¬ v 35 ∨ ¬ v 37 ∨ v 108 ∨ ¬ v 2 ∨ v 90
  c1141 : ¬ v 36 ∨ ¬ v 37 ∨ v 108 ∨ v 89 ∨ v 90
  c1146 : v 35 ∨ v 36 ∨ v 37 ∨ v 108 ∨ ¬ v 1
  c1148 : v 34 ∨ v 36 ∨ v 37 ∨ v 108 ∨ ¬ v 2
  c1149 : v 34 ∨ v 35 ∨ v 37 ∨ v 108 ∨ v 89
  c1151 : v 34 ∨ v 35 ∨ v 36 ∨ v 108 ∨ v 90
  c1154 : ¬ v 105 ∨ ¬ v 19 ∨ v 109
  c1155 : ¬ v 106 ∨ ¬ v 20 ∨ v 109
  c1156 : ¬ v 107 ∨ ¬ v 21 ∨ v 109
  c1162 : ¬ v 34 ∨ ¬ v 36 ∨ v 109 ∨ v 22 ∨ ¬ v 20
  c1163 : ¬ v 34 ∨ ¬ v 36 ∨ v 109 ∨ ¬ v 18 ∨ v 24
  c1167 : ¬ v 34 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 18 ∨ v 25
  c1169 : ¬ v 35 ∨ ¬ v 36 ∨ v 109 ∨ v 23 ∨ v 24
  c1170 : ¬ v 35 ∨ ¬ v 36 ∨ v 109 ∨ v 23 ∨ ¬ v 20
  c1171 : ¬ v 35 ∨ ¬ v 36 ∨ v 109 ∨ ¬ v 19 ∨ v 24
  c1173 : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ v 23 ∨ v 25
  c1174 : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ v 23 ∨ ¬ v 21
  c1175 : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 19 ∨ v 25
  c1176 : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 19 ∨ ¬ v 21
  c1177 : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ v 24 ∨ v 25
  c1178 : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ v 24 ∨ ¬ v 21
  c1179 : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 20 ∨ v 25
  c1180 : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 20 ∨ ¬ v 21
  c1183 : v 34 ∨ v 36 ∨ v 37 ∨ v 109 ∨ v 23
  c1184 : v 34 ∨ v 36 ∨ v 37 ∨ v 109 ∨ ¬ v 19
  c1185 : v 34 ∨ v 35 ∨ v 37 ∨ v 109 ∨ v 24
  c1186 : v 34 ∨ v 35 ∨ v 37 ∨ v 109 ∨ ¬ v 20
  c1187 : v 34 ∨ v 35 ∨ v 36 ∨ v 109 ∨ v 25
  c1188 : v 34 ∨ v 35 ∨ v 36 ∨ v 109 ∨ ¬ v 21
  c1190 : ¬ v 105 ∨ ¬ v 27 ∨ v 110

structure Input9 (v : Nat → Prop) : Prop where
  c1191 : ¬ v 106 ∨ ¬ v 28 ∨ v 110
  c1192 : ¬ v 107 ∨ ¬ v 29 ∨ v 110
  c1197 : ¬ v 34 ∨ ¬ v 36 ∨ v 110 ∨ v 30 ∨ v 32
  c1199 : ¬ v 34 ∨ ¬ v 36 ∨ v 110 ∨ ¬ v 26 ∨ v 32
  c1201 : ¬ v 34 ∨ ¬ v 37 ∨ v 110 ∨ v 30 ∨ v 33
  c1203 : ¬ v 34 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 26 ∨ v 33
  c1205 : ¬ v 35 ∨ ¬ v 36 ∨ v 110 ∨ v 31 ∨ v 32
  c1206 : ¬ v 35 ∨ ¬ v 36 ∨ v 110 ∨ v 31 ∨ ¬ v 28
  c1207 : ¬ v 35 ∨ ¬ v 36 ∨ v 110 ∨ ¬ v 27 ∨ v 32
  c1209 : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ v 31 ∨ v 33
  c1210 : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ v 31 ∨ ¬ v 29
  c1211 : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 27 ∨ v 33
  c1212 : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 27 ∨ ¬ v 29
  c1213 : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ v 32 ∨ v 33
  c1214 : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ v 32 ∨ ¬ v 29
  c1215 : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 28 ∨ v 33
  c1216 : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 28 ∨ ¬ v 29
  c1219 : v 34 ∨ v 36 ∨ v 37 ∨ v 110 ∨ v 31
  c1220 : v 34 ∨ v 36 ∨ v 37 ∨ v 110 ∨ ¬ v 27
  c1221 : v 34 ∨ v 35 ∨ v 37 ∨ v 110 ∨ v 32
  c1223 : v 34 ∨ v 35 ∨ v 36 ∨ v 110 ∨ v 33
  c1224 : v 34 ∨ v 35 ∨ v 36 ∨ v 110 ∨ ¬ v 29
  c1226 : ¬ v 105 ∨ ¬ v 43 ∨ v 112
  c1227 : ¬ v 106 ∨ ¬ v 44 ∨ v 112
  c1228 : ¬ v 107 ∨ ¬ v 45 ∨ v 112
  c1235 : ¬ v 34 ∨ ¬ v 36 ∨ v 112 ∨ ¬ v 42 ∨ v 48
  c1237 : ¬ v 34 ∨ ¬ v 37 ∨ v 112 ∨ v 46 ∨ v 49
  c1239 : ¬ v 34 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 42 ∨ v 49
  c1240 : ¬ v 34 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 42 ∨ ¬ v 45
  c1241 : ¬ v 35 ∨ ¬ v 36 ∨ v 112 ∨ v 47 ∨ v 48
  c1242 : ¬ v 35 ∨ ¬ v 36 ∨ v 112 ∨ v 47 ∨ ¬ v 44
  c1243 : ¬ v 35 ∨ ¬ v 36 ∨ v 112 ∨ ¬ v 43 ∨ v 48
  c1245 : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ v 47 ∨ v 49
  c1246 : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ v 47 ∨ ¬ v 45
  c1247 : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 43 ∨ v 49
  c1248 : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 43 ∨ ¬ v 45
  c1249 : ¬ v 36 ∨ ¬ v 37 ∨ v 112 ∨ v 48 ∨ v 49
  c1250 : ¬ v 36 ∨ ¬ v 37 ∨ v 112 ∨ v 48 ∨ ¬ v 45
  c1251 : ¬ v 36 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 44 ∨ v 49
  c1254 : v 35 ∨ v 36 ∨ v 37 ∨ v 112 ∨ ¬ v 42
  c1255 : v 34 ∨ v 36 ∨ v 37 ∨ v 112 ∨ v 47
  c1256 : v 34 ∨ v 36 ∨ v 37 ∨ v 112 ∨ ¬ v 43
  c1257 : v 34 ∨ v 35 ∨ v 37 ∨ v 112 ∨ v 48
  c1258 : v 34 ∨ v 35 ∨ v 37 ∨ v 112 ∨ ¬ v 44
  c1259 : v 34 ∨ v 35 ∨ v 36 ∨ v 112 ∨ v 49
  c1260 : v 34 ∨ v 35 ∨ v 36 ∨ v 112 ∨ ¬ v 45
  c1262 : ¬ v 105 ∨ ¬ v 51 ∨ v 113
  c1263 : ¬ v 106 ∨ ¬ v 52 ∨ v 113
  c1264 : ¬ v 107 ∨ ¬ v 53 ∨ v 113
  c1269 : ¬ v 34 ∨ ¬ v 36 ∨ v 113 ∨ v 54 ∨ v 56
  c1270 : ¬ v 34 ∨ ¬ v 36 ∨ v 113 ∨ v 54 ∨ ¬ v 52
  c1271 : ¬ v 34 ∨ ¬ v 36 ∨ v 113 ∨ ¬ v 50 ∨ v 56
  c1273 : ¬ v 34 ∨ ¬ v 37 ∨ v 113 ∨ v 54 ∨ v 57
  c1275 : ¬ v 34 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 50 ∨ v 57
  c1278 : ¬ v 35 ∨ ¬ v 36 ∨ v 113 ∨ v 55 ∨ ¬ v 52
  c1279 : ¬ v 35 ∨ ¬ v 36 ∨ v 113 ∨ ¬ v 51 ∨ v 56
  c1280 : ¬ v 35 ∨ ¬ v 36 ∨ v 113 ∨ ¬ v 51 ∨ ¬ v 52
  c1281 : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ v 55 ∨ v 57
  c1282 : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ v 55 ∨ ¬ v 53
  c1283 : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 51 ∨ v 57
  c1284 : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 51 ∨ ¬ v 53
  c1285 : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ v 56 ∨ v 57
  c1286 : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ v 56 ∨ ¬ v 53
  c1287 : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 52 ∨ v 57
  c1288 : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 52 ∨ ¬ v 53
  c1291 : v 34 ∨ v 36 ∨ v 37 ∨ v 113 ∨ v 55
  c1292 : v 34 ∨ v 36 ∨ v 37 ∨ v 113 ∨ ¬ v 51
  c1293 : v 34 ∨ v 35 ∨ v 37 ∨ v 113 ∨ v 56
  c1294 : v 34 ∨ v 35 ∨ v 37 ∨ v 113 ∨ ¬ v 52
  c1295 : v 34 ∨ v 35 ∨ v 36 ∨ v 113 ∨ v 57
  c1296 : v 34 ∨ v 35 ∨ v 36 ∨ v 113 ∨ ¬ v 53
  c1298 : ¬ v 105 ∨ ¬ v 59 ∨ v 114
  c1299 : ¬ v 106 ∨ ¬ v 60 ∨ v 114
  c1300 : ¬ v 107 ∨ ¬ v 61 ∨ v 114
  c1305 : ¬ v 34 ∨ ¬ v 36 ∨ v 114 ∨ v 62 ∨ v 64
  c1309 : ¬ v 34 ∨ ¬ v 37 ∨ v 114 ∨ v 62 ∨ v 65
  c1311 : ¬ v 34 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 58 ∨ v 65
  c1314 : ¬ v 35 ∨ ¬ v 36 ∨ v 114 ∨ v 63 ∨ ¬ v 60
  c1315 : ¬ v 35 ∨ ¬ v 36 ∨ v 114 ∨ ¬ v 59 ∨ v 64
  c1317 : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ v 63 ∨ v 65

structure Input10 (v : Nat → Prop) : Prop where
  c1318 : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ v 63 ∨ ¬ v 61
  c1319 : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 59 ∨ v 65
  c1320 : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 59 ∨ ¬ v 61
  c1321 : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ v 64 ∨ v 65
  c1322 : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ v 64 ∨ ¬ v 61
  c1323 : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 60 ∨ v 65
  c1324 : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 60 ∨ ¬ v 61
  c1327 : v 34 ∨ v 36 ∨ v 37 ∨ v 114 ∨ v 63
  c1329 : v 34 ∨ v 35 ∨ v 37 ∨ v 114 ∨ v 64
  c1330 : v 34 ∨ v 35 ∨ v 37 ∨ v 114 ∨ ¬ v 60
  c1331 : v 34 ∨ v 35 ∨ v 36 ∨ v 114 ∨ v 65
  c1332 : v 34 ∨ v 35 ∨ v 36 ∨ v 114 ∨ ¬ v 61
  c1334 : ¬ v 105 ∨ ¬ v 67 ∨ v 115
  c1335 : ¬ v 106 ∨ ¬ v 68 ∨ v 115
  c1336 : ¬ v 107 ∨ ¬ v 69 ∨ v 115
  c1342 : ¬ v 34 ∨ ¬ v 36 ∨ v 115 ∨ v 70 ∨ ¬ v 68
  c1343 : ¬ v 34 ∨ ¬ v 36 ∨ v 115 ∨ ¬ v 66 ∨ v 72
  c1345 : ¬ v 34 ∨ ¬ v 37 ∨ v 115 ∨ v 70 ∨ v 73
  c1347 : ¬ v 34 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 66 ∨ v 73
  c1350 : ¬ v 35 ∨ ¬ v 36 ∨ v 115 ∨ v 71 ∨ ¬ v 68
  c1351 : ¬ v 35 ∨ ¬ v 36 ∨ v 115 ∨ ¬ v 67 ∨ v 72
  c1353 : ¬ v 35 ∨ ¬ v 37 ∨ v 115 ∨ v 71 ∨ v 73
  c1354 : ¬ v 35 ∨ ¬ v 37 ∨ v 115 ∨ v 71 ∨ ¬ v 69
  c1355 : ¬ v 35 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 67 ∨ v 73
  c1357 : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ v 72 ∨ v 73
  c1358 : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ v 72 ∨ ¬ v 69
  c1359 : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 68 ∨ v 73
  c1360 : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 68 ∨ ¬ v 69
  c1363 : v 34 ∨ v 36 ∨ v 37 ∨ v 115 ∨ v 71
  c1365 : v 34 ∨ v 35 ∨ v 37 ∨ v 115 ∨ v 72
  c1366 : v 34 ∨ v 35 ∨ v 37 ∨ v 115 ∨ ¬ v 68
  c1367 : v 34 ∨ v 35 ∨ v 36 ∨ v 115 ∨ v 73
  c1368 : v 34 ∨ v 35 ∨ v 36 ∨ v 115 ∨ ¬ v 69
  c1369 : v 42 ∨ v 43 ∨ v 44 ∨ v 45
  c1370 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44
  c1371 : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45
  c1372 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45
  c1373 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45
  c1374 : v 117 ∨ v 118 ∨ v 119 ∨ v 120
  c1375 : ¬ v 117 ∨ ¬ v 118
  c1376 : ¬ v 117 ∨ ¬ v 119
  c1377 : ¬ v 117 ∨ ¬ v 120
  c1378 : ¬ v 118 ∨ ¬ v 119
  c1379 : ¬ v 118 ∨ ¬ v 120
  c1381 : ¬ v 117 ∨ v 42
  c1382 : ¬ v 118 ∨ v 43
  c1383 : ¬ v 119 ∨ v 44
  c1384 : ¬ v 120 ∨ v 45
  c1385 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125
  c1386 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126
  c1387 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 127
  c1388 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 128
  c1389 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126
  c1390 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 127
  c1391 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 128
  c1392 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 127
  c1393 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 128
  c1394 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 127 ∨ ¬ v 128
  c1395 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126
  c1396 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 127
  c1397 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 128
  c1398 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127
  c1399 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 128
  c1400 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 127 ∨ ¬ v 128
  c1401 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127
  c1402 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128
  c1403 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 127 ∨ ¬ v 128
  c1404 : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1405 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126
  c1407 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 128
  c1408 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127
  c1409 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 128
  c1410 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 127 ∨ ¬ v 128
  c1411 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127
  c1412 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128
  c1414 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1415 : ¬ v 121 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127
  c1416 : ¬ v 121 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128
  c1418 : ¬ v 121 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1419 : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128

structure Input11 (v : Nat → Prop) : Prop where
  c1420 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126
  c1421 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 127
  c1423 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127
  c1424 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 128
  c1425 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 127 ∨ ¬ v 128
  c1426 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127
  c1427 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128
  c1429 : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1430 : ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127
  c1431 : ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128
  c1433 : ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1434 : ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1435 : ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127
  c1436 : ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128
  c1438 : ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1439 : ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1440 : ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128
  c1441 : v 129 ∨ v 43 ∨ v 44 ∨ v 45
  c1442 : v 129 ∨ v 42 ∨ v 44 ∨ v 45
  c1443 : v 129 ∨ v 42 ∨ v 43 ∨ v 45
  c1444 : v 129 ∨ v 42 ∨ v 43 ∨ v 44
  c1445 : ¬ v 117 ∨ ¬ v 1 ∨ v 121
  c1446 : ¬ v 118 ∨ ¬ v 2 ∨ v 121
  c1452 : ¬ v 42 ∨ ¬ v 43 ∨ v 121 ∨ ¬ v 1 ∨ ¬ v 2
  c1455 : ¬ v 42 ∨ ¬ v 44 ∨ v 121 ∨ ¬ v 1 ∨ v 89
  c1463 : ¬ v 43 ∨ ¬ v 44 ∨ v 121 ∨ ¬ v 2 ∨ v 89
  c1474 : v 43 ∨ v 44 ∨ v 45 ∨ v 121 ∨ ¬ v 1
  c1476 : v 42 ∨ v 44 ∨ v 45 ∨ v 121 ∨ ¬ v 2
  c1477 : v 42 ∨ v 43 ∨ v 45 ∨ v 121 ∨ v 89
  c1481 : ¬ v 117 ∨ ¬ v 18 ∨ v 122
  c1482 : ¬ v 118 ∨ ¬ v 19 ∨ v 122
  c1483 : ¬ v 119 ∨ ¬ v 20 ∨ v 122
  c1485 : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ v 22 ∨ v 23
  c1486 : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ v 22 ∨ ¬ v 19
  c1487 : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ ¬ v 18 ∨ v 23
  c1488 : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ ¬ v 18 ∨ ¬ v 19
  c1489 : ¬ v 42 ∨ ¬ v 44 ∨ v 122 ∨ v 22 ∨ v 24
  c1490 : ¬ v 42 ∨ ¬ v 44 ∨ v 122 ∨ v 22 ∨ ¬ v 20
  c1491 : ¬ v 42 ∨ ¬ v 44 ∨ v 122 ∨ ¬ v 18 ∨ v 24
  c1493 : ¬ v 42 ∨ ¬ v 45 ∨ v 122 ∨ v 22 ∨ v 25
  c1494 : ¬ v 42 ∨ ¬ v 45 ∨ v 122 ∨ v 22 ∨ ¬ v 21
  c1497 : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ v 23 ∨ v 24
  c1498 : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ v 23 ∨ ¬ v 20
  c1499 : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ ¬ v 19 ∨ v 24
  c1500 : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ ¬ v 19 ∨ ¬ v 20
  c1501 : ¬ v 43 ∨ ¬ v 45 ∨ v 122 ∨ v 23 ∨ v 25
  c1502 : ¬ v 43 ∨ ¬ v 45 ∨ v 122 ∨ v 23 ∨ ¬ v 21
  c1505 : ¬ v 44 ∨ ¬ v 45 ∨ v 122 ∨ v 24 ∨ v 25
  c1506 : ¬ v 44 ∨ ¬ v 45 ∨ v 122 ∨ v 24 ∨ ¬ v 21
  c1509 : v 43 ∨ v 44 ∨ v 45 ∨ v 122 ∨ v 22
  c1510 : v 43 ∨ v 44 ∨ v 45 ∨ v 122 ∨ ¬ v 18
  c1511 : v 42 ∨ v 44 ∨ v 45 ∨ v 122 ∨ v 23
  c1512 : v 42 ∨ v 44 ∨ v 45 ∨ v 122 ∨ ¬ v 19
  c1513 : v 42 ∨ v 43 ∨ v 45 ∨ v 122 ∨ v 24
  c1514 : v 42 ∨ v 43 ∨ v 45 ∨ v 122 ∨ ¬ v 20
  c1517 : ¬ v 117 ∨ ¬ v 26 ∨ v 123
  c1518 : ¬ v 118 ∨ ¬ v 27 ∨ v 123
  c1519 : ¬ v 119 ∨ ¬ v 28 ∨ v 123
  c1520 : ¬ v 120 ∨ ¬ v 29 ∨ v 123
  c1521 : ¬ v 42 ∨ ¬ v 43 ∨ v 123 ∨ v 30 ∨ v 31
  c1522 : ¬ v 42 ∨ ¬ v 43 ∨ v 123 ∨ v 30 ∨ ¬ v 27
  c1523 : ¬ v 42 ∨ ¬ v 43 ∨ v 123 ∨ ¬ v 26 ∨ v 31
  c1525 : ¬ v 42 ∨ ¬ v 44 ∨ v 123 ∨ v 30 ∨ v 32
  c1526 : ¬ v 42 ∨ ¬ v 44 ∨ v 123 ∨ v 30 ∨ ¬ v 28
  c1528 : ¬ v 42 ∨ ¬ v 44 ∨ v 123 ∨ ¬ v 26 ∨ ¬ v 28
  c1529 : ¬ v 42 ∨ ¬ v 45 ∨ v 123 ∨ v 30 ∨ v 33
  c1530 : ¬ v 42 ∨ ¬ v 45 ∨ v 123 ∨ v 30 ∨ ¬ v 29
  c1533 : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ v 31 ∨ v 32
  c1534 : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ v 31 ∨ ¬ v 28
  c1535 : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ ¬ v 27 ∨ v 32
  c1536 : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ ¬ v 27 ∨ ¬ v 28
  c1537 : ¬ v 43 ∨ ¬ v 45 ∨ v 123 ∨ v 31 ∨ v 33
  c1538 : ¬ v 43 ∨ ¬ v 45 ∨ v 123 ∨ v 31 ∨ ¬ v 29
  c1540 : ¬ v 43 ∨ ¬ v 45 ∨ v 123 ∨ ¬ v 27 ∨ ¬ v 29
  c1542 : ¬ v 44 ∨ ¬ v 45 ∨ v 123 ∨ v 32 ∨ ¬ v 29
  c1545 : v 43 ∨ v 44 ∨ v 45 ∨ v 123 ∨ v 30
  c1546 : v 43 ∨ v 44 ∨ v 45 ∨ v 123 ∨ ¬ v 26
  c1547 : v 42 ∨ v 44 ∨ v 45 ∨ v 123 ∨ v 31
  c1548 : v 42 ∨ v 44 ∨ v 45 ∨ v 123 ∨ ¬ v 27
  c1549 : v 42 ∨ v 43 ∨ v 45 ∨ v 123 ∨ v 32

structure Input12 (v : Nat → Prop) : Prop where
  c1550 : v 42 ∨ v 43 ∨ v 45 ∨ v 123 ∨ ¬ v 28
  c1553 : ¬ v 117 ∨ ¬ v 34 ∨ v 124
  c1554 : ¬ v 118 ∨ ¬ v 35 ∨ v 124
  c1555 : ¬ v 119 ∨ ¬ v 36 ∨ v 124
  c1557 : ¬ v 42 ∨ ¬ v 43 ∨ v 124 ∨ v 38 ∨ v 39
  c1558 : ¬ v 42 ∨ ¬ v 43 ∨ v 124 ∨ v 38 ∨ ¬ v 35
  c1561 : ¬ v 42 ∨ ¬ v 44 ∨ v 124 ∨ v 38 ∨ v 40
  c1562 : ¬ v 42 ∨ ¬ v 44 ∨ v 124 ∨ v 38 ∨ ¬ v 36
  c1566 : ¬ v 42 ∨ ¬ v 45 ∨ v 124 ∨ v 38 ∨ ¬ v 37
  c1569 : ¬ v 43 ∨ ¬ v 44 ∨ v 124 ∨ v 39 ∨ v 40
  c1570 : ¬ v 43 ∨ ¬ v 44 ∨ v 124 ∨ v 39 ∨ ¬ v 36
  c1574 : ¬ v 43 ∨ ¬ v 45 ∨ v 124 ∨ v 39 ∨ ¬ v 37
  c1576 : ¬ v 43 ∨ ¬ v 45 ∨ v 124 ∨ ¬ v 35 ∨ ¬ v 37
  c1578 : ¬ v 44 ∨ ¬ v 45 ∨ v 124 ∨ v 40 ∨ ¬ v 37
  c1581 : v 43 ∨ v 44 ∨ v 45 ∨ v 124 ∨ v 38
  c1582 : v 43 ∨ v 44 ∨ v 45 ∨ v 124 ∨ ¬ v 34
  c1583 : v 42 ∨ v 44 ∨ v 45 ∨ v 124 ∨ v 39
  c1584 : v 42 ∨ v 44 ∨ v 45 ∨ v 124 ∨ ¬ v 35
  c1585 : v 42 ∨ v 43 ∨ v 45 ∨ v 124 ∨ v 40
  c1586 : v 42 ∨ v 43 ∨ v 45 ∨ v 124 ∨ ¬ v 36
  c1588 : v 42 ∨ v 43 ∨ v 44 ∨ v 124 ∨ ¬ v 37
  c1589 : ¬ v 117 ∨ ¬ v 50 ∨ v 126
  c1590 : ¬ v 118 ∨ ¬ v 51 ∨ v 126
  c1591 : ¬ v 119 ∨ ¬ v 52 ∨ v 126
  c1593 : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ v 54 ∨ v 55
  c1594 : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ v 54 ∨ ¬ v 51
  c1595 : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ ¬ v 50 ∨ v 55
  c1596 : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ ¬ v 50 ∨ ¬ v 51
  c1597 : ¬ v 42 ∨ ¬ v 44 ∨ v 126 ∨ v 54 ∨ v 56
  c1598 : ¬ v 42 ∨ ¬ v 44 ∨ v 126 ∨ v 54 ∨ ¬ v 52
  c1600 : ¬ v 42 ∨ ¬ v 44 ∨ v 126 ∨ ¬ v 50 ∨ ¬ v 52
  c1601 : ¬ v 42 ∨ ¬ v 45 ∨ v 126 ∨ v 54 ∨ v 57
  c1602 : ¬ v 42 ∨ ¬ v 45 ∨ v 126 ∨ v 54 ∨ ¬ v 53
  c1604 : ¬ v 42 ∨ ¬ v 45 ∨ v 126 ∨ ¬ v 50 ∨ ¬ v 53
  c1605 : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ v 55 ∨ v 56
  c1606 : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ v 55 ∨ ¬ v 52
  c1607 : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ ¬ v 51 ∨ v 56
  c1608 : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ ¬ v 51 ∨ ¬ v 52
  c1610 : ¬ v 43 ∨ ¬ v 45 ∨ v 126 ∨ v 55 ∨ ¬ v 53
  c1612 : ¬ v 43 ∨ ¬ v 45 ∨ v 126 ∨ ¬ v 51 ∨ ¬ v 53
  c1614 : ¬ v 44 ∨ ¬ v 45 ∨ v 126 ∨ v 56 ∨ ¬ v 53
  c1616 : ¬ v 44 ∨ ¬ v 45 ∨ v 126 ∨ ¬ v 52 ∨ ¬ v 53
  c1617 : v 43 ∨ v 44 ∨ v 45 ∨ v 126 ∨ v 54
  c1618 : v 43 ∨ v 44 ∨ v 45 ∨ v 126 ∨ ¬ v 50
  c1619 : v 42 ∨ v 44 ∨ v 45 ∨ v 126 ∨ v 55
  c1620 : v 42 ∨ v 44 ∨ v 45 ∨ v 126 ∨ ¬ v 51
  c1621 : v 42 ∨ v 43 ∨ v 45 ∨ v 126 ∨ v 56
  c1622 : v 42 ∨ v 43 ∨ v 45 ∨ v 126 ∨ ¬ v 52
  c1625 : ¬ v 117 ∨ ¬ v 58 ∨ v 127
  c1626 : ¬ v 118 ∨ ¬ v 59 ∨ v 127
  c1627 : ¬ v 119 ∨ ¬ v 60 ∨ v 127
  c1629 : ¬ v 42 ∨ ¬ v 43 ∨ v 127 ∨ v 62 ∨ v 63
  c1630 : ¬ v 42 ∨ ¬ v 43 ∨ v 127 ∨ v 62 ∨ ¬ v 59
  c1631 : ¬ v 42 ∨ ¬ v 43 ∨ v 127 ∨ ¬ v 58 ∨ v 63
  c1633 : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ v 62 ∨ v 64
  c1634 : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ v 62 ∨ ¬ v 60
  c1635 : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 58 ∨ v 64
  c1636 : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 58 ∨ ¬ v 60
  c1637 : ¬ v 42 ∨ ¬ v 45 ∨ v 127 ∨ v 62 ∨ v 65
  c1638 : ¬ v 42 ∨ ¬ v 45 ∨ v 127 ∨ v 62 ∨ ¬ v 61
  c1640 : ¬ v 42 ∨ ¬ v 45 ∨ v 127 ∨ ¬ v 58 ∨ ¬ v 61
  c1641 : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ v 63 ∨ v 64
  c1642 : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ v 63 ∨ ¬ v 60
  c1643 : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 59 ∨ v 64
  c1644 : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 59 ∨ ¬ v 60
  c1646 : ¬ v 43 ∨ ¬ v 45 ∨ v 127 ∨ v 63 ∨ ¬ v 61
  c1648 : ¬ v 43 ∨ ¬ v 45 ∨ v 127 ∨ ¬ v 59 ∨ ¬ v 61
  c1650 : ¬ v 44 ∨ ¬ v 45 ∨ v 127 ∨ v 64 ∨ ¬ v 61
  c1652 : ¬ v 44 ∨ ¬ v 45 ∨ v 127 ∨ ¬ v 60 ∨ ¬ v 61
  c1653 : v 43 ∨ v 44 ∨ v 45 ∨ v 127 ∨ v 62
  c1654 : v 43 ∨ v 44 ∨ v 45 ∨ v 127 ∨ ¬ v 58
  c1655 : v 42 ∨ v 44 ∨ v 45 ∨ v 127 ∨ v 63
  c1656 : v 42 ∨ v 44 ∨ v 45 ∨ v 127 ∨ ¬ v 59
  c1657 : v 42 ∨ v 43 ∨ v 45 ∨ v 127 ∨ v 64
  c1658 : v 42 ∨ v 43 ∨ v 45 ∨ v 127 ∨ ¬ v 60
  c1661 : ¬ v 117 ∨ ¬ v 66 ∨ v 128
  c1662 : ¬ v 118 ∨ ¬ v 67 ∨ v 128
  c1663 : ¬ v 119 ∨ ¬ v 68 ∨ v 128
  c1665 : ¬ v 42 ∨ ¬ v 43 ∨ v 128 ∨ v 70 ∨ v 71
  c1666 : ¬ v 42 ∨ ¬ v 43 ∨ v 128 ∨ v 70 ∨ ¬ v 67

structure Input13 (v : Nat → Prop) : Prop where
  c1667 : ¬ v 42 ∨ ¬ v 43 ∨ v 128 ∨ ¬ v 66 ∨ v 71
  c1669 : ¬ v 42 ∨ ¬ v 44 ∨ v 128 ∨ v 70 ∨ v 72
  c1670 : ¬ v 42 ∨ ¬ v 44 ∨ v 128 ∨ v 70 ∨ ¬ v 68
  c1673 : ¬ v 42 ∨ ¬ v 45 ∨ v 128 ∨ v 70 ∨ v 73
  c1674 : ¬ v 42 ∨ ¬ v 45 ∨ v 128 ∨ v 70 ∨ ¬ v 69
  c1677 : ¬ v 43 ∨ ¬ v 44 ∨ v 128 ∨ v 71 ∨ v 72
  c1678 : ¬ v 43 ∨ ¬ v 44 ∨ v 128 ∨ v 71 ∨ ¬ v 68
  c1679 : ¬ v 43 ∨ ¬ v 44 ∨ v 128 ∨ ¬ v 67 ∨ v 72
  c1681 : ¬ v 43 ∨ ¬ v 45 ∨ v 128 ∨ v 71 ∨ v 73
  c1682 : ¬ v 43 ∨ ¬ v 45 ∨ v 128 ∨ v 71 ∨ ¬ v 69
  c1684 : ¬ v 43 ∨ ¬ v 45 ∨ v 128 ∨ ¬ v 67 ∨ ¬ v 69
  c1686 : ¬ v 44 ∨ ¬ v 45 ∨ v 128 ∨ v 72 ∨ ¬ v 69
  c1689 : v 43 ∨ v 44 ∨ v 45 ∨ v 128 ∨ v 70
  c1690 : v 43 ∨ v 44 ∨ v 45 ∨ v 128 ∨ ¬ v 66
  c1691 : v 42 ∨ v 44 ∨ v 45 ∨ v 128 ∨ v 71
  c1692 : v 42 ∨ v 44 ∨ v 45 ∨ v 128 ∨ ¬ v 67
  c1693 : v 42 ∨ v 43 ∨ v 45 ∨ v 128 ∨ v 72
  c1694 : v 42 ∨ v 43 ∨ v 45 ∨ v 128 ∨ ¬ v 68
  c1697 : v 50 ∨ v 51 ∨ v 52 ∨ v 53
  c1698 : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 52
  c1699 : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53
  c1700 : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53
  c1701 : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 53
  c1702 : v 130 ∨ v 131 ∨ v 132 ∨ v 133
  c1703 : ¬ v 130 ∨ ¬ v 131
  c1704 : ¬ v 130 ∨ ¬ v 132
  c1705 : ¬ v 130 ∨ ¬ v 133
  c1706 : ¬ v 131 ∨ ¬ v 132
  c1707 : ¬ v 131 ∨ ¬ v 133
  c1708 : ¬ v 132 ∨ ¬ v 133
  c1709 : ¬ v 130 ∨ v 50
  c1710 : ¬ v 131 ∨ v 51
  c1711 : ¬ v 132 ∨ v 52
  c1712 : ¬ v 133 ∨ v 53
  c1713 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138
  c1714 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139
  c1715 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 140
  c1716 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 141
  c1717 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139
  c1718 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 140
  c1719 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 141
  c1720 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 140
  c1721 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 141
  c1722 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 140 ∨ ¬ v 141
  c1723 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139
  c1724 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140
  c1725 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 141
  c1726 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140
  c1728 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 140 ∨ ¬ v 141
  c1729 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140
  c1730 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 141
  c1731 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141
  c1732 : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1733 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139
  c1734 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140
  c1735 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 141
  c1736 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140
  c1737 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 141
  c1738 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 140 ∨ ¬ v 141
  c1739 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140
  c1740 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 141
  c1741 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141
  c1742 : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1743 : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140
  c1744 : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 141
  c1745 : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141
  c1746 : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1747 : ¬ v 134 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1748 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139
  c1749 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140
  c1750 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 141
  c1753 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 140 ∨ ¬ v 141
  c1754 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140
  c1756 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141
  c1757 : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1758 : ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140
  c1760 : ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141
  c1761 : ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1762 : ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1763 : ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140

structure Input14 (v : Nat → Prop) : Prop where
  c1765 : ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141
  c1766 : ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1767 : ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1768 : ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141
  c1769 : v 142 ∨ v 51 ∨ v 52 ∨ v 53
  c1770 : v 142 ∨ v 50 ∨ v 52 ∨ v 53
  c1771 : v 142 ∨ v 50 ∨ v 51 ∨ v 53
  c1772 : v 142 ∨ v 50 ∨ v 51 ∨ v 52
  c1773 : ¬ v 130 ∨ ¬ v 1 ∨ v 134
  c1774 : ¬ v 131 ∨ ¬ v 2 ∨ v 134
  c1780 : ¬ v 50 ∨ ¬ v 51 ∨ v 134 ∨ ¬ v 1 ∨ ¬ v 2
  c1781 : ¬ v 50 ∨ ¬ v 52 ∨ v 134 ∨ v 87 ∨ v 89
  c1783 : ¬ v 50 ∨ ¬ v 52 ∨ v 134 ∨ ¬ v 1 ∨ v 89
  c1787 : ¬ v 50 ∨ ¬ v 53 ∨ v 134 ∨ ¬ v 1 ∨ v 90
  c1789 : ¬ v 51 ∨ ¬ v 52 ∨ v 134 ∨ v 88 ∨ v 89
  c1791 : ¬ v 51 ∨ ¬ v 52 ∨ v 134 ∨ ¬ v 2 ∨ v 89
  c1795 : ¬ v 51 ∨ ¬ v 53 ∨ v 134 ∨ ¬ v 2 ∨ v 90
  c1797 : ¬ v 52 ∨ ¬ v 53 ∨ v 134 ∨ v 89 ∨ v 90
  c1802 : v 51 ∨ v 52 ∨ v 53 ∨ v 134 ∨ ¬ v 1
  c1804 : v 50 ∨ v 52 ∨ v 53 ∨ v 134 ∨ ¬ v 2
  c1805 : v 50 ∨ v 51 ∨ v 53 ∨ v 134 ∨ v 89
  c1807 : v 50 ∨ v 51 ∨ v 52 ∨ v 134 ∨ v 90
  c1809 : ¬ v 130 ∨ ¬ v 18 ∨ v 135
  c1810 : ¬ v 131 ∨ ¬ v 19 ∨ v 135
  c1811 : ¬ v 132 ∨ ¬ v 20 ∨ v 135
  c1812 : ¬ v 133 ∨ ¬ v 21 ∨ v 135
  c1813 : ¬ v 50 ∨ ¬ v 51 ∨ v 135 ∨ v 22 ∨ v 23
  c1814 : ¬ v 50 ∨ ¬ v 51 ∨ v 135 ∨ v 22 ∨ ¬ v 19
  c1815 : ¬ v 50 ∨ ¬ v 51 ∨ v 135 ∨ ¬ v 18 ∨ v 23
  c1817 : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ v 22 ∨ v 24
  c1818 : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ v 22 ∨ ¬ v 20
  c1819 : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 18 ∨ v 24
  c1820 : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 18 ∨ ¬ v 20
  c1821 : ¬ v 50 ∨ ¬ v 53 ∨ v 135 ∨ v 22 ∨ v 25
  c1822 : ¬ v 50 ∨ ¬ v 53 ∨ v 135 ∨ v 22 ∨ ¬ v 21
  c1823 : ¬ v 50 ∨ ¬ v 53 ∨ v 135 ∨ ¬ v 18 ∨ v 25
  c1825 : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ v 23 ∨ v 24
  c1826 : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ v 23 ∨ ¬ v 20
  c1827 : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 19 ∨ v 24
  c1828 : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 19 ∨ ¬ v 20
  c1829 : ¬ v 51 ∨ ¬ v 53 ∨ v 135 ∨ v 23 ∨ v 25
  c1830 : ¬ v 51 ∨ ¬ v 53 ∨ v 135 ∨ v 23 ∨ ¬ v 21
  c1831 : ¬ v 51 ∨ ¬ v 53 ∨ v 135 ∨ ¬ v 19 ∨ v 25
  c1833 : ¬ v 52 ∨ ¬ v 53 ∨ v 135 ∨ v 24 ∨ v 25
  c1834 : ¬ v 52 ∨ ¬ v 53 ∨ v 135 ∨ v 24 ∨ ¬ v 21
  c1837 : v 51 ∨ v 52 ∨ v 53 ∨ v 135 ∨ v 22
  c1839 : v 50 ∨ v 52 ∨ v 53 ∨ v 135 ∨ v 23
  c1840 : v 50 ∨ v 52 ∨ v 53 ∨ v 135 ∨ ¬ v 19
  c1841 : v 50 ∨ v 51 ∨ v 53 ∨ v 135 ∨ v 24
  c1842 : v 50 ∨ v 51 ∨ v 53 ∨ v 135 ∨ ¬ v 20
  c1843 : v 50 ∨ v 51 ∨ v 52 ∨ v 135 ∨ v 25
  c1844 : v 50 ∨ v 51 ∨ v 52 ∨ v 135 ∨ ¬ v 21
  c1845 : ¬ v 130 ∨ ¬ v 26 ∨ v 136
  c1846 : ¬ v 131 ∨ ¬ v 27 ∨ v 136
  c1847 : ¬ v 132 ∨ ¬ v 28 ∨ v 136
  c1848 : ¬ v 133 ∨ ¬ v 29 ∨ v 136
  c1849 : ¬ v 50 ∨ ¬ v 51 ∨ v 136 ∨ v 30 ∨ v 31
  c1850 : ¬ v 50 ∨ ¬ v 51 ∨ v 136 ∨ v 30 ∨ ¬ v 27
  c1851 : ¬ v 50 ∨ ¬ v 51 ∨ v 136 ∨ ¬ v 26 ∨ v 31
  c1853 : ¬ v 50 ∨ ¬ v 52 ∨ v 136 ∨ v 30 ∨ v 32
  c1854 : ¬ v 50 ∨ ¬ v 52 ∨ v 136 ∨ v 30 ∨ ¬ v 28
  c1855 : ¬ v 50 ∨ ¬ v 52 ∨ v 136 ∨ ¬ v 26 ∨ v 32
  c1857 : ¬ v 50 ∨ ¬ v 53 ∨ v 136 ∨ v 30 ∨ v 33
  c1858 : ¬ v 50 ∨ ¬ v 53 ∨ v 136 ∨ v 30 ∨ ¬ v 29
  c1859 : ¬ v 50 ∨ ¬ v 53 ∨ v 136 ∨ ¬ v 26 ∨ v 33
  c1861 : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ v 31 ∨ v 32
  c1862 : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ v 31 ∨ ¬ v 28
  c1863 : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ ¬ v 27 ∨ v 32
  c1864 : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ ¬ v 27 ∨ ¬ v 28
  c1865 : ¬ v 51 ∨ ¬ v 53 ∨ v 136 ∨ v 31 ∨ v 33
  c1866 : ¬ v 51 ∨ ¬ v 53 ∨ v 136 ∨ v 31 ∨ ¬ v 29
  c1867 : ¬ v 51 ∨ ¬ v 53 ∨ v 136 ∨ ¬ v 27 ∨ v 33
  c1869 : ¬ v 52 ∨ ¬ v 53 ∨ v 136 ∨ v 32 ∨ v 33
  c1870 : ¬ v 52 ∨ ¬ v 53 ∨ v 136 ∨ v 32 ∨ ¬ v 29
  c1871 : ¬ v 52 ∨ ¬ v 53 ∨ v 136 ∨ ¬ v 28 ∨ v 33
  c1873 : v 51 ∨ v 52 ∨ v 53 ∨ v 136 ∨ v 30
  c1875 : v 50 ∨ v 52 ∨ v 53 ∨ v 136 ∨ v 31
  c1876 : v 50 ∨ v 52 ∨ v 53 ∨ v 136 ∨ ¬ v 27
  c1877 : v 50 ∨ v 51 ∨ v 53 ∨ v 136 ∨ v 32
  c1878 : v 50 ∨ v 51 ∨ v 53 ∨ v 136 ∨ ¬ v 28

structure Input15 (v : Nat → Prop) : Prop where
  c1879 : v 50 ∨ v 51 ∨ v 52 ∨ v 136 ∨ v 33
  c1880 : v 50 ∨ v 51 ∨ v 52 ∨ v 136 ∨ ¬ v 29
  c1881 : ¬ v 130 ∨ ¬ v 34 ∨ v 137
  c1882 : ¬ v 131 ∨ ¬ v 35 ∨ v 137
  c1883 : ¬ v 132 ∨ ¬ v 36 ∨ v 137
  c1884 : ¬ v 133 ∨ ¬ v 37 ∨ v 137
  c1885 : ¬ v 50 ∨ ¬ v 51 ∨ v 137 ∨ v 38 ∨ v 39
  c1886 : ¬ v 50 ∨ ¬ v 51 ∨ v 137 ∨ v 38 ∨ ¬ v 35
  c1887 : ¬ v 50 ∨ ¬ v 51 ∨ v 137 ∨ ¬ v 34 ∨ v 39
  c1889 : ¬ v 50 ∨ ¬ v 52 ∨ v 137 ∨ v 38 ∨ v 40
  c1890 : ¬ v 50 ∨ ¬ v 52 ∨ v 137 ∨ v 38 ∨ ¬ v 36
  c1893 : ¬ v 50 ∨ ¬ v 53 ∨ v 137 ∨ v 38 ∨ v 41
  c1894 : ¬ v 50 ∨ ¬ v 53 ∨ v 137 ∨ v 38 ∨ ¬ v 37
  c1897 : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ v 39 ∨ v 40
  c1898 : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ v 39 ∨ ¬ v 36
  c1899 : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ ¬ v 35 ∨ v 40
  c1900 : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ ¬ v 35 ∨ ¬ v 36
  c1901 : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ v 39 ∨ v 41
  c1902 : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ v 39 ∨ ¬ v 37
  c1903 : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 35 ∨ v 41
  c1904 : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 35 ∨ ¬ v 37
  c1905 : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ v 40 ∨ v 41
  c1906 : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ v 40 ∨ ¬ v 37
  c1907 : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 36 ∨ v 41
  c1908 : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 36 ∨ ¬ v 37
  c1909 : v 51 ∨ v 52 ∨ v 53 ∨ v 137 ∨ v 38
  c1911 : v 50 ∨ v 52 ∨ v 53 ∨ v 137 ∨ v 39
  c1912 : v 50 ∨ v 52 ∨ v 53 ∨ v 137 ∨ ¬ v 35
  c1913 : v 50 ∨ v 51 ∨ v 53 ∨ v 137 ∨ v 40
  c1914 : v 50 ∨ v 51 ∨ v 53 ∨ v 137 ∨ ¬ v 36
  c1915 : v 50 ∨ v 51 ∨ v 52 ∨ v 137 ∨ v 41
  c1916 : v 50 ∨ v 51 ∨ v 52 ∨ v 137 ∨ ¬ v 37
  c1917 : ¬ v 130 ∨ ¬ v 42 ∨ v 138
  c1918 : ¬ v 131 ∨ ¬ v 43 ∨ v 138
  c1919 : ¬ v 132 ∨ ¬ v 44 ∨ v 138
  c1920 : ¬ v 133 ∨ ¬ v 45 ∨ v 138
  c1923 : ¬ v 50 ∨ ¬ v 51 ∨ v 138 ∨ ¬ v 42 ∨ v 47
  c1924 : ¬ v 50 ∨ ¬ v 51 ∨ v 138 ∨ ¬ v 42 ∨ ¬ v 43
  c1925 : ¬ v 50 ∨ ¬ v 52 ∨ v 138 ∨ v 46 ∨ v 48
  c1927 : ¬ v 50 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 42 ∨ v 48
  c1928 : ¬ v 50 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 42 ∨ ¬ v 44
  c1929 : ¬ v 50 ∨ ¬ v 53 ∨ v 138 ∨ v 46 ∨ v 49
  c1931 : ¬ v 50 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 42 ∨ v 49
  c1932 : ¬ v 50 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 42 ∨ ¬ v 45
  c1933 : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ v 47 ∨ v 48
  c1934 : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ v 47 ∨ ¬ v 44
  c1935 : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 43 ∨ v 48
  c1936 : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 43 ∨ ¬ v 44
  c1937 : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ v 47 ∨ v 49
  c1938 : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ v 47 ∨ ¬ v 45
  c1939 : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 43 ∨ v 49
  c1940 : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 43 ∨ ¬ v 45
  c1941 : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ v 48 ∨ v 49
  c1942 : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ v 48 ∨ ¬ v 45
  c1943 : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 44 ∨ v 49
  c1944 : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 44 ∨ ¬ v 45
  c1946 : v 51 ∨ v 52 ∨ v 53 ∨ v 138 ∨ ¬ v 42
  c1947 : v 50 ∨ v 52 ∨ v 53 ∨ v 138 ∨ v 47
  c1948 : v 50 ∨ v 52 ∨ v 53 ∨ v 138 ∨ ¬ v 43
  c1949 : v 50 ∨ v 51 ∨ v 53 ∨ v 138 ∨ v 48
  c1950 : v 50 ∨ v 51 ∨ v 53 ∨ v 138 ∨ ¬ v 44
  c1951 : v 50 ∨ v 51 ∨ v 52 ∨ v 138 ∨ v 49
  c1952 : v 50 ∨ v 51 ∨ v 52 ∨ v 138 ∨ ¬ v 45
  c1953 : ¬ v 130 ∨ ¬ v 58 ∨ v 140
  c1954 : ¬ v 131 ∨ ¬ v 59 ∨ v 140
  c1955 : ¬ v 132 ∨ ¬ v 60 ∨ v 140
  c1956 : ¬ v 133 ∨ ¬ v 61 ∨ v 140
  c1957 : ¬ v 50 ∨ ¬ v 51 ∨ v 140 ∨ v 62 ∨ v 63
  c1958 : ¬ v 50 ∨ ¬ v 51 ∨ v 140 ∨ v 62 ∨ ¬ v 59
  c1959 : ¬ v 50 ∨ ¬ v 51 ∨ v 140 ∨ ¬ v 58 ∨ v 63
  c1961 : ¬ v 50 ∨ ¬ v 52 ∨ v 140 ∨ v 62 ∨ v 64
  c1962 : ¬ v 50 ∨ ¬ v 52 ∨ v 140 ∨ v 62 ∨ ¬ v 60
  c1963 : ¬ v 50 ∨ ¬ v 52 ∨ v 140 ∨ ¬ v 58 ∨ v 64
  c1965 : ¬ v 50 ∨ ¬ v 53 ∨ v 140 ∨ v 62 ∨ v 65
  c1966 : ¬ v 50 ∨ ¬ v 53 ∨ v 140 ∨ v 62 ∨ ¬ v 61
  c1969 : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ v 63 ∨ v 64
  c1970 : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ v 63 ∨ ¬ v 60
  c1971 : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ ¬ v 59 ∨ v 64
  c1972 : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ ¬ v 59 ∨ ¬ v 60
  c1974 : ¬ v 51 ∨ ¬ v 53 ∨ v 140 ∨ v 63 ∨ ¬ v 61

structure Input16 (v : Nat → Prop) : Prop where
  c1976 : ¬ v 51 ∨ ¬ v 53 ∨ v 140 ∨ ¬ v 59 ∨ ¬ v 61
  c1978 : ¬ v 52 ∨ ¬ v 53 ∨ v 140 ∨ v 64 ∨ ¬ v 61
  c1980 : ¬ v 52 ∨ ¬ v 53 ∨ v 140 ∨ ¬ v 60 ∨ ¬ v 61
  c1981 : v 51 ∨ v 52 ∨ v 53 ∨ v 140 ∨ v 62
  c1982 : v 51 ∨ v 52 ∨ v 53 ∨ v 140 ∨ ¬ v 58
  c1983 : v 50 ∨ v 52 ∨ v 53 ∨ v 140 ∨ v 63
  c1984 : v 50 ∨ v 52 ∨ v 53 ∨ v 140 ∨ ¬ v 59
  c1985 : v 50 ∨ v 51 ∨ v 53 ∨ v 140 ∨ v 64
  c1986 : v 50 ∨ v 51 ∨ v 53 ∨ v 140 ∨ ¬ v 60
  c1988 : v 50 ∨ v 51 ∨ v 52 ∨ v 140 ∨ ¬ v 61
  c1990 : ¬ v 131 ∨ ¬ v 67 ∨ v 141
  c1991 : ¬ v 132 ∨ ¬ v 68 ∨ v 141
  c1992 : ¬ v 133 ∨ ¬ v 69 ∨ v 141
  c1993 : ¬ v 50 ∨ ¬ v 51 ∨ v 141 ∨ v 70 ∨ v 71
  c1994 : ¬ v 50 ∨ ¬ v 51 ∨ v 141 ∨ v 70 ∨ ¬ v 67
  c1997 : ¬ v 50 ∨ ¬ v 52 ∨ v 141 ∨ v 70 ∨ v 72
  c1998 : ¬ v 50 ∨ ¬ v 52 ∨ v 141 ∨ v 70 ∨ ¬ v 68
  c1999 : ¬ v 50 ∨ ¬ v 52 ∨ v 141 ∨ ¬ v 66 ∨ v 72
  c2002 : ¬ v 50 ∨ ¬ v 53 ∨ v 141 ∨ v 70 ∨ ¬ v 69
  c2005 : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ v 71 ∨ v 72
  c2006 : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ v 71 ∨ ¬ v 68
  c2007 : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ ¬ v 67 ∨ v 72
  c2008 : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ ¬ v 67 ∨ ¬ v 68
  c2009 : ¬ v 51 ∨ ¬ v 53 ∨ v 141 ∨ v 71 ∨ v 73
  c2010 : ¬ v 51 ∨ ¬ v 53 ∨ v 141 ∨ v 71 ∨ ¬ v 69
  c2012 : ¬ v 51 ∨ ¬ v 53 ∨ v 141 ∨ ¬ v 67 ∨ ¬ v 69
  c2014 : ¬ v 52 ∨ ¬ v 53 ∨ v 141 ∨ v 72 ∨ ¬ v 69
  c2016 : ¬ v 52 ∨ ¬ v 53 ∨ v 141 ∨ ¬ v 68 ∨ ¬ v 69
  c2017 : v 51 ∨ v 52 ∨ v 53 ∨ v 141 ∨ v 70
  c2019 : v 50 ∨ v 52 ∨ v 53 ∨ v 141 ∨ v 71
  c2020 : v 50 ∨ v 52 ∨ v 53 ∨ v 141 ∨ ¬ v 67
  c2021 : v 50 ∨ v 51 ∨ v 53 ∨ v 141 ∨ v 72
  c2022 : v 50 ∨ v 51 ∨ v 53 ∨ v 141 ∨ ¬ v 68
  c2023 : v 50 ∨ v 51 ∨ v 52 ∨ v 141 ∨ v 73
  c2024 : v 50 ∨ v 51 ∨ v 52 ∨ v 141 ∨ ¬ v 69
  c2025 : v 58 ∨ v 59 ∨ v 60 ∨ v 61
  c2026 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60
  c2027 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61
  c2028 : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61
  c2029 : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61
  c2030 : v 143 ∨ v 144 ∨ v 145 ∨ v 146
  c2034 : ¬ v 144 ∨ ¬ v 145
  c2035 : ¬ v 144 ∨ ¬ v 146
  c2036 : ¬ v 145 ∨ ¬ v 146
  c2037 : ¬ v 143 ∨ v 58
  c2038 : ¬ v 144 ∨ v 59
  c2039 : ¬ v 145 ∨ v 60
  c2040 : ¬ v 146 ∨ v 61
  c2041 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151
  c2042 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152
  c2043 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 153
  c2044 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 154
  c2047 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 154
  c2048 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 153
  c2049 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 154
  c2050 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 153 ∨ ¬ v 154
  c2051 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152
  c2053 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 154
  c2054 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153
  c2055 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 154
  c2056 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 153 ∨ ¬ v 154
  c2057 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153
  c2058 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154
  c2059 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154
  c2060 : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2061 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152
  c2062 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153
  c2063 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 154
  c2064 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153
  c2065 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 154
  c2066 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 153 ∨ ¬ v 154
  c2067 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153
  c2068 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154
  c2069 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154
  c2070 : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2071 : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153
  c2072 : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154
  c2073 : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154
  c2074 : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2075 : ¬ v 147 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154

structure Input17 (v : Nat → Prop) : Prop where
  c2076 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152
  c2077 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153
  c2078 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 154
  c2079 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153
  c2080 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 154
  c2081 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 153 ∨ ¬ v 154
  c2082 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153
  c2083 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154
  c2084 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154
  c2085 : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2086 : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153
  c2087 : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154
  c2088 : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154
  c2089 : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2090 : ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2091 : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153
  c2092 : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154
  c2093 : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154
  c2094 : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2095 : ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2096 : ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154
  c2097 : v 155 ∨ v 59 ∨ v 60 ∨ v 61
  c2098 : v 155 ∨ v 58 ∨ v 60 ∨ v 61
  c2099 : v 155 ∨ v 58 ∨ v 59 ∨ v 61
  c2100 : v 155 ∨ v 58 ∨ v 59 ∨ v 60
  c2101 : ¬ v 143 ∨ ¬ v 1 ∨ v 147
  c2102 : ¬ v 144 ∨ ¬ v 2 ∨ v 147
  c2108 : ¬ v 58 ∨ ¬ v 59 ∨ v 147 ∨ ¬ v 1 ∨ ¬ v 2
  c2109 : ¬ v 58 ∨ ¬ v 60 ∨ v 147 ∨ v 87 ∨ v 89
  c2111 : ¬ v 58 ∨ ¬ v 60 ∨ v 147 ∨ ¬ v 1 ∨ v 89
  c2113 : ¬ v 58 ∨ ¬ v 61 ∨ v 147 ∨ v 87 ∨ v 90
  c2115 : ¬ v 58 ∨ ¬ v 61 ∨ v 147 ∨ ¬ v 1 ∨ v 90
  c2117 : ¬ v 59 ∨ ¬ v 60 ∨ v 147 ∨ v 88 ∨ v 89
  c2119 : ¬ v 59 ∨ ¬ v 60 ∨ v 147 ∨ ¬ v 2 ∨ v 89
  c2123 : ¬ v 59 ∨ ¬ v 61 ∨ v 147 ∨ ¬ v 2 ∨ v 90
  c2125 : ¬ v 60 ∨ ¬ v 61 ∨ v 147 ∨ v 89 ∨ v 90
  c2130 : v 59 ∨ v 60 ∨ v 61 ∨ v 147 ∨ ¬ v 1
  c2132 : v 58 ∨ v 60 ∨ v 61 ∨ v 147 ∨ ¬ v 2
  c2133 : v 58 ∨ v 59 ∨ v 61 ∨ v 147 ∨ v 89
  c2135 : v 58 ∨ v 59 ∨ v 60 ∨ v 147 ∨ v 90
  c2138 : ¬ v 144 ∨ ¬ v 19 ∨ v 148
  c2139 : ¬ v 145 ∨ ¬ v 20 ∨ v 148
  c2140 : ¬ v 146 ∨ ¬ v 21 ∨ v 148
  c2145 : ¬ v 58 ∨ ¬ v 60 ∨ v 148 ∨ v 22 ∨ v 24
  c2147 : ¬ v 58 ∨ ¬ v 60 ∨ v 148 ∨ ¬ v 18 ∨ v 24
  c2149 : ¬ v 58 ∨ ¬ v 61 ∨ v 148 ∨ v 22 ∨ v 25
  c2151 : ¬ v 58 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 18 ∨ v 25
  c2153 : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ v 23 ∨ v 24
  c2154 : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ v 23 ∨ ¬ v 20
  c2155 : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ ¬ v 19 ∨ v 24
  c2156 : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ ¬ v 19 ∨ ¬ v 20
  c2157 : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ v 23 ∨ v 25
  c2158 : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ v 23 ∨ ¬ v 21
  c2159 : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 19 ∨ v 25
  c2160 : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 19 ∨ ¬ v 21
  c2161 : ¬ v 60 ∨ ¬ v 61 ∨ v 148 ∨ v 24 ∨ v 25
  c2162 : ¬ v 60 ∨ ¬ v 61 ∨ v 148 ∨ v 24 ∨ ¬ v 21
  c2163 : ¬ v 60 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 20 ∨ v 25
  c2167 : v 58 ∨ v 60 ∨ v 61 ∨ v 148 ∨ v 23
  c2168 : v 58 ∨ v 60 ∨ v 61 ∨ v 148 ∨ ¬ v 19
  c2169 : v 58 ∨ v 59 ∨ v 61 ∨ v 148 ∨ v 24
  c2170 : v 58 ∨ v 59 ∨ v 61 ∨ v 148 ∨ ¬ v 20
  c2171 : v 58 ∨ v 59 ∨ v 60 ∨ v 148 ∨ v 25
  c2172 : v 58 ∨ v 59 ∨ v 60 ∨ v 148 ∨ ¬ v 21
  c2174 : ¬ v 144 ∨ ¬ v 27 ∨ v 149
  c2175 : ¬ v 145 ∨ ¬ v 28 ∨ v 149
  c2176 : ¬ v 146 ∨ ¬ v 29 ∨ v 149
  c2177 : ¬ v 58 ∨ ¬ v 59 ∨ v 149 ∨ v 30 ∨ v 31
  c2179 : ¬ v 58 ∨ ¬ v 59 ∨ v 149 ∨ ¬ v 26 ∨ v 31
  c2181 : ¬ v 58 ∨ ¬ v 60 ∨ v 149 ∨ v 30 ∨ v 32
  c2183 : ¬ v 58 ∨ ¬ v 60 ∨ v 149 ∨ ¬ v 26 ∨ v 32
  c2187 : ¬ v 58 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 26 ∨ v 33
  c2189 : ¬ v 59 ∨ ¬ v 60 ∨ v 149 ∨ v 31 ∨ v 32
  c2190 : ¬ v 59 ∨ ¬ v 60 ∨ v 149 ∨ v 31 ∨ ¬ v 28
  c2191 : ¬ v 59 ∨ ¬ v 60 ∨ v 149 ∨ ¬ v 27 ∨ v 32
  c2193 : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ v 31 ∨ v 33
  c2194 : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ v 31 ∨ ¬ v 29
  c2195 : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 27 ∨ v 33
  c2196 : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 27 ∨ ¬ v 29
  c2197 : ¬ v 60 ∨ ¬ v 61 ∨ v 149 ∨ v 32 ∨ v 33

structure Input18 (v : Nat → Prop) : Prop where
  c2198 : ¬ v 60 ∨ ¬ v 61 ∨ v 149 ∨ v 32 ∨ ¬ v 29
  c2199 : ¬ v 60 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 28 ∨ v 33
  c2203 : v 58 ∨ v 60 ∨ v 61 ∨ v 149 ∨ v 31
  c2204 : v 58 ∨ v 60 ∨ v 61 ∨ v 149 ∨ ¬ v 27
  c2205 : v 58 ∨ v 59 ∨ v 61 ∨ v 149 ∨ v 32
  c2206 : v 58 ∨ v 59 ∨ v 61 ∨ v 149 ∨ ¬ v 28
  c2207 : v 58 ∨ v 59 ∨ v 60 ∨ v 149 ∨ v 33
  c2208 : v 58 ∨ v 59 ∨ v 60 ∨ v 149 ∨ ¬ v 29
  c2210 : ¬ v 144 ∨ ¬ v 35 ∨ v 150
  c2211 : ¬ v 145 ∨ ¬ v 36 ∨ v 150
  c2212 : ¬ v 146 ∨ ¬ v 37 ∨ v 150
  c2217 : ¬ v 58 ∨ ¬ v 60 ∨ v 150 ∨ v 38 ∨ v 40
  c2219 : ¬ v 58 ∨ ¬ v 60 ∨ v 150 ∨ ¬ v 34 ∨ v 40
  c2221 : ¬ v 58 ∨ ¬ v 61 ∨ v 150 ∨ v 38 ∨ v 41
  c2223 : ¬ v 58 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 34 ∨ v 41
  c2225 : ¬ v 59 ∨ ¬ v 60 ∨ v 150 ∨ v 39 ∨ v 40
  c2226 : ¬ v 59 ∨ ¬ v 60 ∨ v 150 ∨ v 39 ∨ ¬ v 36
  c2227 : ¬ v 59 ∨ ¬ v 60 ∨ v 150 ∨ ¬ v 35 ∨ v 40
  c2229 : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ v 39 ∨ v 41
  c2230 : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ v 39 ∨ ¬ v 37
  c2231 : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 35 ∨ v 41
  c2232 : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 35 ∨ ¬ v 37
  c2233 : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ v 40 ∨ v 41
  c2234 : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ v 40 ∨ ¬ v 37
  c2235 : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 36 ∨ v 41
  c2236 : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 36 ∨ ¬ v 37
  c2239 : v 58 ∨ v 60 ∨ v 61 ∨ v 150 ∨ v 39
  c2241 : v 58 ∨ v 59 ∨ v 61 ∨ v 150 ∨ v 40
  c2242 : v 58 ∨ v 59 ∨ v 61 ∨ v 150 ∨ ¬ v 36
  c2243 : v 58 ∨ v 59 ∨ v 60 ∨ v 150 ∨ v 41
  c2244 : v 58 ∨ v 59 ∨ v 60 ∨ v 150 ∨ ¬ v 37
  c2246 : ¬ v 144 ∨ ¬ v 43 ∨ v 151
  c2247 : ¬ v 145 ∨ ¬ v 44 ∨ v 151
  c2248 : ¬ v 146 ∨ ¬ v 45 ∨ v 151
  c2249 : ¬ v 58 ∨ ¬ v 59 ∨ v 151 ∨ v 46 ∨ v 47
  c2251 : ¬ v 58 ∨ ¬ v 59 ∨ v 151 ∨ ¬ v 42 ∨ v 47
  c2252 : ¬ v 58 ∨ ¬ v 59 ∨ v 151 ∨ ¬ v 42 ∨ ¬ v 43
  c2254 : ¬ v 58 ∨ ¬ v 60 ∨ v 151 ∨ v 46 ∨ ¬ v 44
  c2255 : ¬ v 58 ∨ ¬ v 60 ∨ v 151 ∨ ¬ v 42 ∨ v 48
  c2257 : ¬ v 58 ∨ ¬ v 61 ∨ v 151 ∨ v 46 ∨ v 49
  c2259 : ¬ v 58 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 42 ∨ v 49
  c2260 : ¬ v 58 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 42 ∨ ¬ v 45
  c2261 : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ v 47 ∨ v 48
  c2262 : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ v 47 ∨ ¬ v 44
  c2263 : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ ¬ v 43 ∨ v 48
  c2264 : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ ¬ v 43 ∨ ¬ v 44
  c2265 : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ v 47 ∨ v 49
  c2266 : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ v 47 ∨ ¬ v 45
  c2267 : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 43 ∨ v 49
  c2268 : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 43 ∨ ¬ v 45
  c2269 : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ v 48 ∨ v 49
  c2270 : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ v 48 ∨ ¬ v 45
  c2271 : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 44 ∨ v 49
  c2272 : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 44 ∨ ¬ v 45
  c2275 : v 58 ∨ v 60 ∨ v 61 ∨ v 151 ∨ v 47
  c2276 : v 58 ∨ v 60 ∨ v 61 ∨ v 151 ∨ ¬ v 43
  c2277 : v 58 ∨ v 59 ∨ v 61 ∨ v 151 ∨ v 48
  c2278 : v 58 ∨ v 59 ∨ v 61 ∨ v 151 ∨ ¬ v 44
  c2279 : v 58 ∨ v 59 ∨ v 60 ∨ v 151 ∨ v 49
  c2280 : v 58 ∨ v 59 ∨ v 60 ∨ v 151 ∨ ¬ v 45
  c2282 : ¬ v 144 ∨ ¬ v 51 ∨ v 152
  c2283 : ¬ v 145 ∨ ¬ v 52 ∨ v 152
  c2284 : ¬ v 146 ∨ ¬ v 53 ∨ v 152
  c2289 : ¬ v 58 ∨ ¬ v 60 ∨ v 152 ∨ v 54 ∨ v 56
  c2290 : ¬ v 58 ∨ ¬ v 60 ∨ v 152 ∨ v 54 ∨ ¬ v 52
  c2293 : ¬ v 58 ∨ ¬ v 61 ∨ v 152 ∨ v 54 ∨ v 57
  c2294 : ¬ v 58 ∨ ¬ v 61 ∨ v 152 ∨ v 54 ∨ ¬ v 53
  c2295 : ¬ v 58 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 50 ∨ v 57
  c2297 : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ v 55 ∨ v 56
  c2298 : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ v 55 ∨ ¬ v 52
  c2299 : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ ¬ v 51 ∨ v 56
  c2300 : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ ¬ v 51 ∨ ¬ v 52
  c2301 : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ v 55 ∨ v 57
  c2302 : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ v 55 ∨ ¬ v 53
  c2303 : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 51 ∨ v 57
  c2304 : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 51 ∨ ¬ v 53
  c2305 : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ v 56 ∨ v 57
  c2306 : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ v 56 ∨ ¬ v 53
  c2307 : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 52 ∨ v 57
  c2308 : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 52 ∨ ¬ v 53

structure Input19 (v : Nat → Prop) : Prop where
  c2311 : v 58 ∨ v 60 ∨ v 61 ∨ v 152 ∨ v 55
  c2312 : v 58 ∨ v 60 ∨ v 61 ∨ v 152 ∨ ¬ v 51
  c2313 : v 58 ∨ v 59 ∨ v 61 ∨ v 152 ∨ v 56
  c2314 : v 58 ∨ v 59 ∨ v 61 ∨ v 152 ∨ ¬ v 52
  c2315 : v 58 ∨ v 59 ∨ v 60 ∨ v 152 ∨ v 57
  c2316 : v 58 ∨ v 59 ∨ v 60 ∨ v 152 ∨ ¬ v 53
  c2318 : ¬ v 144 ∨ ¬ v 67 ∨ v 154
  c2319 : ¬ v 145 ∨ ¬ v 68 ∨ v 154
  c2320 : ¬ v 146 ∨ ¬ v 69 ∨ v 154
  c2321 : ¬ v 58 ∨ ¬ v 59 ∨ v 154 ∨ v 70 ∨ v 71
  c2333 : ¬ v 59 ∨ ¬ v 60 ∨ v 154 ∨ v 71 ∨ v 72
  c2334 : ¬ v 59 ∨ ¬ v 60 ∨ v 154 ∨ v 71 ∨ ¬ v 68
  c2335 : ¬ v 59 ∨ ¬ v 60 ∨ v 154 ∨ ¬ v 67 ∨ v 72
  c2338 : ¬ v 59 ∨ ¬ v 61 ∨ v 154 ∨ v 71 ∨ ¬ v 69
  c2340 : ¬ v 59 ∨ ¬ v 61 ∨ v 154 ∨ ¬ v 67 ∨ ¬ v 69
  c2342 : ¬ v 60 ∨ ¬ v 61 ∨ v 154 ∨ v 72 ∨ ¬ v 69
  c2344 : ¬ v 60 ∨ ¬ v 61 ∨ v 154 ∨ ¬ v 68 ∨ ¬ v 69
  c2345 : v 59 ∨ v 60 ∨ v 61 ∨ v 154 ∨ v 70
  c2347 : v 58 ∨ v 60 ∨ v 61 ∨ v 154 ∨ v 71
  c2349 : v 58 ∨ v 59 ∨ v 61 ∨ v 154 ∨ v 72
  c2350 : v 58 ∨ v 59 ∨ v 61 ∨ v 154 ∨ ¬ v 68
  c2351 : v 58 ∨ v 59 ∨ v 60 ∨ v 154 ∨ v 73
  c2352 : v 58 ∨ v 59 ∨ v 60 ∨ v 154 ∨ ¬ v 69
  c2353 : v 66 ∨ v 67 ∨ v 68 ∨ v 69
  c2354 : ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 68
  c2355 : ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 69
  c2356 : ¬ v 66 ∨ ¬ v 68 ∨ ¬ v 69
  c2357 : ¬ v 67 ∨ ¬ v 68 ∨ ¬ v 69
  c2358 : v 156 ∨ v 157 ∨ v 158 ∨ v 159
  c2361 : ¬ v 156 ∨ ¬ v 159
  c2362 : ¬ v 157 ∨ ¬ v 158
  c2363 : ¬ v 157 ∨ ¬ v 159
  c2364 : ¬ v 158 ∨ ¬ v 159
  c2365 : ¬ v 156 ∨ v 66
  c2366 : ¬ v 157 ∨ v 67
  c2367 : ¬ v 158 ∨ v 68
  c2368 : ¬ v 159 ∨ v 69
  c2369 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164
  c2370 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165
  c2376 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 165 ∨ ¬ v 166
  c2378 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 166 ∨ ¬ v 167
  c2379 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165
  c2380 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166
  c2382 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166
  c2384 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 166 ∨ ¬ v 167
  c2385 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166
  c2387 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167
  c2388 : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2389 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165
  c2390 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166
  c2392 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166
  c2394 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 166 ∨ ¬ v 167
  c2395 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166
  c2397 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167
  c2398 : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2399 : ¬ v 160 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166
  c2401 : ¬ v 160 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167
  c2402 : ¬ v 160 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2403 : ¬ v 160 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2404 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165
  c2405 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166
  c2407 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166
  c2408 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 167
  c2409 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 166 ∨ ¬ v 167
  c2410 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166
  c2411 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 167
  c2412 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167
  c2413 : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2414 : ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166
  c2416 : ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167
  c2417 : ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2418 : ¬ v 161 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2419 : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166
  c2420 : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 167
  c2421 : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167
  c2422 : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2423 : ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2424 : ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167
  c2425 : v 168 ∨ v 67 ∨ v 68 ∨ v 69
  c2426 : v 168 ∨ v 66 ∨ v 68 ∨ v 69

structure Input20 (v : Nat → Prop) : Prop where
  c2427 : v 168 ∨ v 66 ∨ v 67 ∨ v 69
  c2428 : v 168 ∨ v 66 ∨ v 67 ∨ v 68
  c2429 : ¬ v 156 ∨ ¬ v 1 ∨ v 160
  c2430 : ¬ v 157 ∨ ¬ v 2 ∨ v 160
  c2436 : ¬ v 66 ∨ ¬ v 67 ∨ v 160 ∨ ¬ v 1 ∨ ¬ v 2
  c2439 : ¬ v 66 ∨ ¬ v 68 ∨ v 160 ∨ ¬ v 1 ∨ v 89
  c2443 : ¬ v 66 ∨ ¬ v 69 ∨ v 160 ∨ ¬ v 1 ∨ v 90
  c2447 : ¬ v 67 ∨ ¬ v 68 ∨ v 160 ∨ ¬ v 2 ∨ v 89
  c2449 : ¬ v 67 ∨ ¬ v 69 ∨ v 160 ∨ v 88 ∨ v 90
  c2451 : ¬ v 67 ∨ ¬ v 69 ∨ v 160 ∨ ¬ v 2 ∨ v 90
  c2453 : ¬ v 68 ∨ ¬ v 69 ∨ v 160 ∨ v 89 ∨ v 90
  c2460 : v 66 ∨ v 68 ∨ v 69 ∨ v 160 ∨ ¬ v 2
  c2461 : v 66 ∨ v 67 ∨ v 69 ∨ v 160 ∨ v 89
  c2463 : v 66 ∨ v 67 ∨ v 68 ∨ v 160 ∨ v 90
  c2466 : ¬ v 157 ∨ ¬ v 19 ∨ v 161
  c2467 : ¬ v 158 ∨ ¬ v 20 ∨ v 161
  c2468 : ¬ v 159 ∨ ¬ v 21 ∨ v 161
  c2475 : ¬ v 66 ∨ ¬ v 68 ∨ v 161 ∨ ¬ v 18 ∨ v 24
  c2477 : ¬ v 66 ∨ ¬ v 69 ∨ v 161 ∨ v 22 ∨ v 25
  c2479 : ¬ v 66 ∨ ¬ v 69 ∨ v 161 ∨ ¬ v 18 ∨ v 25
  c2481 : ¬ v 67 ∨ ¬ v 68 ∨ v 161 ∨ v 23 ∨ v 24
  c2483 : ¬ v 67 ∨ ¬ v 68 ∨ v 161 ∨ ¬ v 19 ∨ v 24
  c2485 : ¬ v 67 ∨ ¬ v 69 ∨ v 161 ∨ v 23 ∨ v 25
  c2487 : ¬ v 67 ∨ ¬ v 69 ∨ v 161 ∨ ¬ v 19 ∨ v 25
  c2489 : ¬ v 68 ∨ ¬ v 69 ∨ v 161 ∨ v 24 ∨ v 25
  c2490 : ¬ v 68 ∨ ¬ v 69 ∨ v 161 ∨ v 24 ∨ ¬ v 21
  c2491 : ¬ v 68 ∨ ¬ v 69 ∨ v 161 ∨ ¬ v 20 ∨ v 25
  c2495 : v 66 ∨ v 68 ∨ v 69 ∨ v 161 ∨ v 23
  c2497 : v 66 ∨ v 67 ∨ v 69 ∨ v 161 ∨ v 24
  c2498 : v 66 ∨ v 67 ∨ v 69 ∨ v 161 ∨ ¬ v 20
  c2499 : v 66 ∨ v 67 ∨ v 68 ∨ v 161 ∨ v 25
  c2500 : v 66 ∨ v 67 ∨ v 68 ∨ v 161 ∨ ¬ v 21
  c2502 : ¬ v 157 ∨ ¬ v 27 ∨ v 162
  c2503 : ¬ v 158 ∨ ¬ v 28 ∨ v 162
  c2504 : ¬ v 159 ∨ ¬ v 29 ∨ v 162
  c2509 : ¬ v 66 ∨ ¬ v 68 ∨ v 162 ∨ v 30 ∨ v 32
  c2511 : ¬ v 66 ∨ ¬ v 68 ∨ v 162 ∨ ¬ v 26 ∨ v 32
  c2515 : ¬ v 66 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 26 ∨ v 33
  c2517 : ¬ v 67 ∨ ¬ v 68 ∨ v 162 ∨ v 31 ∨ v 32
  c2518 : ¬ v 67 ∨ ¬ v 68 ∨ v 162 ∨ v 31 ∨ ¬ v 28
  c2519 : ¬ v 67 ∨ ¬ v 68 ∨ v 162 ∨ ¬ v 27 ∨ v 32
  c2521 : ¬ v 67 ∨ ¬ v 69 ∨ v 162 ∨ v 31 ∨ v 33
  c2522 : ¬ v 67 ∨ ¬ v 69 ∨ v 162 ∨ v 31 ∨ ¬ v 29
  c2523 : ¬ v 67 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 27 ∨ v 33
  c2525 : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ v 32 ∨ v 33
  c2526 : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ v 32 ∨ ¬ v 29
  c2527 : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 28 ∨ v 33
  c2528 : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 28 ∨ ¬ v 29
  c2532 : v 66 ∨ v 68 ∨ v 69 ∨ v 162 ∨ ¬ v 27
  c2533 : v 66 ∨ v 67 ∨ v 69 ∨ v 162 ∨ v 32
  c2534 : v 66 ∨ v 67 ∨ v 69 ∨ v 162 ∨ ¬ v 28
  c2535 : v 66 ∨ v 67 ∨ v 68 ∨ v 162 ∨ v 33
  c2536 : v 66 ∨ v 67 ∨ v 68 ∨ v 162 ∨ ¬ v 29
  c2538 : ¬ v 157 ∨ ¬ v 35 ∨ v 163
  c2539 : ¬ v 158 ∨ ¬ v 36 ∨ v 163
  c2540 : ¬ v 159 ∨ ¬ v 37 ∨ v 163
  c2549 : ¬ v 66 ∨ ¬ v 69 ∨ v 163 ∨ v 38 ∨ v 41
  c2554 : ¬ v 67 ∨ ¬ v 68 ∨ v 163 ∨ v 39 ∨ ¬ v 36
  c2555 : ¬ v 67 ∨ ¬ v 68 ∨ v 163 ∨ ¬ v 35 ∨ v 40
  c2557 : ¬ v 67 ∨ ¬ v 69 ∨ v 163 ∨ v 39 ∨ v 41
  c2558 : ¬ v 67 ∨ ¬ v 69 ∨ v 163 ∨ v 39 ∨ ¬ v 37
  c2561 : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ v 40 ∨ v 41
  c2562 : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ v 40 ∨ ¬ v 37
  c2563 : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ ¬ v 36 ∨ v 41
  c2564 : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ ¬ v 36 ∨ ¬ v 37
  c2567 : v 66 ∨ v 68 ∨ v 69 ∨ v 163 ∨ v 39
  c2569 : v 66 ∨ v 67 ∨ v 69 ∨ v 163 ∨ v 40
  c2570 : v 66 ∨ v 67 ∨ v 69 ∨ v 163 ∨ ¬ v 36
  c2571 : v 66 ∨ v 67 ∨ v 68 ∨ v 163 ∨ v 41
  c2572 : v 66 ∨ v 67 ∨ v 68 ∨ v 163 ∨ ¬ v 37
  c2574 : ¬ v 157 ∨ ¬ v 43 ∨ v 164
  c2575 : ¬ v 158 ∨ ¬ v 44 ∨ v 164
  c2576 : ¬ v 159 ∨ ¬ v 45 ∨ v 164
  c2583 : ¬ v 66 ∨ ¬ v 68 ∨ v 164 ∨ ¬ v 42 ∨ v 48
  c2587 : ¬ v 66 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 42 ∨ v 49
  c2588 : ¬ v 66 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 42 ∨ ¬ v 45
  c2589 : ¬ v 67 ∨ ¬ v 68 ∨ v 164 ∨ v 47 ∨ v 48
  c2590 : ¬ v 67 ∨ ¬ v 68 ∨ v 164 ∨ v 47 ∨ ¬ v 44
  c2591 : ¬ v 67 ∨ ¬ v 68 ∨ v 164 ∨ ¬ v 43 ∨ v 48
  c2593 : ¬ v 67 ∨ ¬ v 69 ∨ v 164 ∨ v 47 ∨ v 49

structure Input21 (v : Nat → Prop) : Prop where
  c2595 : ¬ v 67 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 43 ∨ v 49
  c2596 : ¬ v 67 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 43 ∨ ¬ v 45
  c2597 : ¬ v 68 ∨ ¬ v 69 ∨ v 164 ∨ v 48 ∨ v 49
  c2598 : ¬ v 68 ∨ ¬ v 69 ∨ v 164 ∨ v 48 ∨ ¬ v 45
  c2599 : ¬ v 68 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 44 ∨ v 49
  c2602 : v 67 ∨ v 68 ∨ v 69 ∨ v 164 ∨ ¬ v 42
  c2603 : v 66 ∨ v 68 ∨ v 69 ∨ v 164 ∨ v 47
  c2605 : v 66 ∨ v 67 ∨ v 69 ∨ v 164 ∨ v 48
  c2606 : v 66 ∨ v 67 ∨ v 69 ∨ v 164 ∨ ¬ v 44
  c2607 : v 66 ∨ v 67 ∨ v 68 ∨ v 164 ∨ v 49
  c2608 : v 66 ∨ v 67 ∨ v 68 ∨ v 164 ∨ ¬ v 45
  c2610 : ¬ v 157 ∨ ¬ v 51 ∨ v 165
  c2611 : ¬ v 158 ∨ ¬ v 52 ∨ v 165
  c2612 : ¬ v 159 ∨ ¬ v 53 ∨ v 165
  c2616 : ¬ v 66 ∨ ¬ v 67 ∨ v 165 ∨ ¬ v 50 ∨ ¬ v 51
  c2621 : ¬ v 66 ∨ ¬ v 69 ∨ v 165 ∨ v 54 ∨ v 57
  c2623 : ¬ v 66 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 50 ∨ v 57
  c2627 : ¬ v 67 ∨ ¬ v 68 ∨ v 165 ∨ ¬ v 51 ∨ v 56
  c2631 : ¬ v 67 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 51 ∨ v 57
  c2632 : ¬ v 67 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 51 ∨ ¬ v 53
  c2633 : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ v 56 ∨ v 57
  c2634 : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ v 56 ∨ ¬ v 53
  c2635 : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 52 ∨ v 57
  c2636 : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 52 ∨ ¬ v 53
  c2639 : v 66 ∨ v 68 ∨ v 69 ∨ v 165 ∨ v 55
  c2640 : v 66 ∨ v 68 ∨ v 69 ∨ v 165 ∨ ¬ v 51
  c2641 : v 66 ∨ v 67 ∨ v 69 ∨ v 165 ∨ v 56
  c2642 : v 66 ∨ v 67 ∨ v 69 ∨ v 165 ∨ ¬ v 52
  c2643 : v 66 ∨ v 67 ∨ v 68 ∨ v 165 ∨ v 57
  c2644 : v 66 ∨ v 67 ∨ v 68 ∨ v 165 ∨ ¬ v 53
  c2646 : ¬ v 157 ∨ ¬ v 59 ∨ v 166
  c2647 : ¬ v 158 ∨ ¬ v 60 ∨ v 166
  c2648 : ¬ v 159 ∨ ¬ v 61 ∨ v 166
  c2657 : ¬ v 66 ∨ ¬ v 69 ∨ v 166 ∨ v 62 ∨ v 65
  c2663 : ¬ v 67 ∨ ¬ v 68 ∨ v 166 ∨ ¬ v 59 ∨ v 64
  c2667 : ¬ v 67 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 59 ∨ v 65
  c2668 : ¬ v 67 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 59 ∨ ¬ v 61
  c2670 : ¬ v 68 ∨ ¬ v 69 ∨ v 166 ∨ v 64 ∨ ¬ v 61
  c2671 : ¬ v 68 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 60 ∨ v 65
  c2672 : ¬ v 68 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 60 ∨ ¬ v 61
  c2676 : v 66 ∨ v 68 ∨ v 69 ∨ v 166 ∨ ¬ v 59
  c2677 : v 66 ∨ v 67 ∨ v 69 ∨ v 166 ∨ v 64
  c2678 : v 66 ∨ v 67 ∨ v 69 ∨ v 166 ∨ ¬ v 60
  c2679 : v 66 ∨ v 67 ∨ v 68 ∨ v 166 ∨ v 65
  c2680 : v 66 ∨ v 67 ∨ v 68 ∨ v 166 ∨ ¬ v 61
  c2688 : ¬ v 86 ∨ ¬ v 103
  c2689 : ¬ v 86 ∨ ¬ v 116
  c2690 : ¬ v 86 ∨ ¬ v 129
  c2691 : ¬ v 86 ∨ ¬ v 142
  c2692 : ¬ v 86 ∨ ¬ v 155
  c2693 : ¬ v 86 ∨ ¬ v 168
  c2694 : ¬ v 103 ∨ ¬ v 116
  c2695 : ¬ v 103 ∨ ¬ v 129
  c2696 : ¬ v 103 ∨ ¬ v 142
  c2697 : ¬ v 103 ∨ ¬ v 155
  c2698 : ¬ v 103 ∨ ¬ v 168
  c2699 : ¬ v 116 ∨ ¬ v 129
  c2700 : ¬ v 116 ∨ ¬ v 142
  c2701 : ¬ v 116 ∨ ¬ v 155
  c2702 : ¬ v 116 ∨ ¬ v 168
  c2703 : ¬ v 129 ∨ ¬ v 142
  c2704 : ¬ v 129 ∨ ¬ v 155
  c2705 : ¬ v 129 ∨ ¬ v 168
  c2706 : ¬ v 142 ∨ ¬ v 155
  c2707 : ¬ v 142 ∨ ¬ v 168
  c2708 : ¬ v 155 ∨ ¬ v 168
  c2709 : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 104
  c2710 : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 117
  c2711 : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 130
  c2713 : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 156
  c2718 : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 117 ∨ ¬ v 130
  c2728 : ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 117 ∨ ¬ v 130
  c2740 : ¬ v 5 ∨ ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 143
  c2741 : ¬ v 5 ∨ ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 156
  c2743 : ¬ v 5 ∨ ¬ v 130 ∨ ¬ v 143 ∨ ¬ v 156
  c2780 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54
  c2782 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70
  c2783 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54
  c2786 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62
  c2789 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54

structure Input22 (v : Nat → Prop) : Prop where
  c2792 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62
  c2796 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 70
  c2798 : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2799 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54
  c2800 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62
  c2801 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 70
  c2802 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62
  c2804 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 ∨ ¬ v 70
  c2805 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62
  c2806 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 70
  c2807 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 70
  c2808 : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2809 : ¬ v 87 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62
  c2812 : ¬ v 87 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2813 : ¬ v 87 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2815 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62
  c2818 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 70
  c2819 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 ∨ ¬ v 70
  c2820 : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62
  c2824 : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62
  c2826 : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 70
  c2828 : ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2829 : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62
  c2830 : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 70
  c2831 : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 70
  c2832 : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2833 : ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2834 : ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70
  c2889 : ¬ v 75 ∨ ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 157
  c2900 : ¬ v 105 ∨ ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 144
  c2904 : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 157
  c2942 : ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 71
  c2944 : ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 71
  c2949 : ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71
  c2953 : ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71
  c2954 : ¬ v 23 ∨ ¬ v 47 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71
  c2955 : ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 55 ∨ ¬ v 63
  c2957 : ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 63 ∨ ¬ v 71
  c2960 : ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71
  c2996 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 119
  c2997 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 132
  c2998 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 145
  c2999 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 158
  c3000 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 119 ∨ ¬ v 132
  c3001 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 119 ∨ ¬ v 145
  c3003 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 132 ∨ ¬ v 145
  c3005 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 145 ∨ ¬ v 158
  c3012 : ¬ v 76 ∨ ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145
  c3015 : ¬ v 76 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158
  c3016 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 119 ∨ ¬ v 132
  c3017 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 119 ∨ ¬ v 145
  c3019 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 132 ∨ ¬ v 145
  c3020 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 132 ∨ ¬ v 158
  c3021 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 145 ∨ ¬ v 158
  c3022 : ¬ v 93 ∨ ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145
  c3025 : ¬ v 93 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158
  c3026 : ¬ v 106 ∨ ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145
  c3029 : ¬ v 106 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158
  c3030 : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158
  c3033 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 64
  c3036 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 48 ∨ ¬ v 64
  c3042 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 64
  c3043 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 72
  c3044 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64
  c3046 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 64 ∨ ¬ v 72
  c3047 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64
  c3048 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 72
  c3049 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 64 ∨ ¬ v 72
  c3050 : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3054 : ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64
  c3056 : ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 64 ∨ ¬ v 72
  c3061 : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64
  c3063 : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 64 ∨ ¬ v 72
  c3064 : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3065 : ¬ v 89 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3071 : ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 64 ∨ ¬ v 72
  c3075 : ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3076 : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64
  c3078 : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 64 ∨ ¬ v 72
  c3079 : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72

structure Input23 (v : Nat → Prop) : Prop where
  c3080 : ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3084 : ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3086 : ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72
  c3125 : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 159
  c3137 : ¬ v 77 ∨ ¬ v 107 ∨ ¬ v 146 ∨ ¬ v 159
  c3144 : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 120 ∨ ¬ v 159
  c3147 : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 146 ∨ ¬ v 159
  c3155 : ¬ v 107 ∨ ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 159
  c3156 : ¬ v 120 ∨ ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 159
  c3171 : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 73
  c3173 : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 65
  c3175 : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 65 ∨ ¬ v 73
  c3189 : ¬ v 90 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 65 ∨ ¬ v 73
  c3191 : ¬ v 90 ∨ ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 65 ∨ ¬ v 73
  c3220 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 31
  c3221 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 39
  c3223 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 54 ∨ ¬ v 55
  c3224 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 62 ∨ ¬ v 63
  c3225 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 70 ∨ ¬ v 71
  c3226 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 39
  c3228 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55
  c3229 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 62 ∨ ¬ v 63
  c3230 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 70 ∨ ¬ v 71
  c3231 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 47
  c3232 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 54 ∨ ¬ v 55
  c3233 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 63
  c3234 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 70 ∨ ¬ v 71
  c3235 : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 55
  c3236 : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 62 ∨ ¬ v 63
  c3237 : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 70 ∨ ¬ v 71
  c3238 : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63
  c3239 : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 70 ∨ ¬ v 71
  c3240 : ¬ v 62 ∨ ¬ v 63 ∨ ¬ v 70 ∨ ¬ v 71
  c3241 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 22 ∨ ¬ v 24
  c3242 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 30 ∨ ¬ v 32
  c3243 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 38 ∨ ¬ v 40
  c3244 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 48
  c3245 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 54 ∨ ¬ v 56
  c3246 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 62 ∨ ¬ v 64
  c3247 : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 70 ∨ ¬ v 72
  c3248 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 32
  c3249 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40
  c3250 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 46 ∨ ¬ v 48
  c3251 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 54 ∨ ¬ v 56
  c3252 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 62 ∨ ¬ v 64
  c3253 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 70 ∨ ¬ v 72
  c3254 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 40
  c3255 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 48
  c3256 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 54 ∨ ¬ v 56
  c3257 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 62 ∨ ¬ v 64
  c3258 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 70 ∨ ¬ v 72
  c3259 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 48
  c3260 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 56
  c3261 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 62 ∨ ¬ v 64
  c3262 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 70 ∨ ¬ v 72
  c3263 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 56
  c3264 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 62 ∨ ¬ v 64
  c3265 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 72
  c3266 : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 62 ∨ ¬ v 64
  c3267 : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 70 ∨ ¬ v 72
  c3268 : ¬ v 62 ∨ ¬ v 64 ∨ ¬ v 70 ∨ ¬ v 72
  c3269 : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 22 ∨ ¬ v 25
  c3270 : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 30 ∨ ¬ v 33
  c3272 : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 46 ∨ ¬ v 49
  c3273 : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 54 ∨ ¬ v 57
  c3274 : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 62 ∨ ¬ v 65
  c3275 : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 70 ∨ ¬ v 73
  c3276 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 33
  c3277 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 41
  c3278 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 46 ∨ ¬ v 49
  c3279 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 54 ∨ ¬ v 57
  c3280 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 62 ∨ ¬ v 65
  c3281 : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 70 ∨ ¬ v 73
  c3282 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 41
  c3283 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 49
  c3284 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 54 ∨ ¬ v 57
  c3285 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 62 ∨ ¬ v 65
  c3286 : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 70 ∨ ¬ v 73
  c3287 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 49
  c3288 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 54 ∨ ¬ v 57

structure Input24 (v : Nat → Prop) : Prop where
  c3289 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 62 ∨ ¬ v 65
  c3290 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 70 ∨ ¬ v 73
  c3291 : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 57
  c3292 : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 65
  c3293 : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 70 ∨ ¬ v 73
  c3294 : ¬ v 54 ∨ ¬ v 57 ∨ ¬ v 62 ∨ ¬ v 65
  c3295 : ¬ v 54 ∨ ¬ v 57 ∨ ¬ v 70 ∨ ¬ v 73
  c3296 : ¬ v 62 ∨ ¬ v 65 ∨ ¬ v 70 ∨ ¬ v 73
  c3298 : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 11
  c3300 : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 13
  c3301 : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 54 ∨ ¬ v 14
  c3302 : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 62 ∨ ¬ v 15
  c3304 : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 30 ∨ ¬ v 11
  c3306 : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 13
  c3307 : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 54 ∨ ¬ v 14
  c3308 : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 62 ∨ ¬ v 15
  c3311 : ¬ v 30 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 13
  c3320 : ¬ v 46 ∨ ¬ v 13 ∨ ¬ v 62 ∨ ¬ v 15
  c3321 : ¬ v 46 ∨ ¬ v 13 ∨ ¬ v 70 ∨ ¬ v 16
  c3322 : ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 62 ∨ ¬ v 15
  c3323 : ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 70 ∨ ¬ v 16
  c3324 : ¬ v 62 ∨ ¬ v 15 ∨ ¬ v 70 ∨ ¬ v 16
  c3326 : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 30 ∨ ¬ v 80
  c3327 : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 38 ∨ ¬ v 81
  c3328 : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 46 ∨ ¬ v 82
  c3329 : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 54 ∨ ¬ v 83
  c3330 : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 62 ∨ ¬ v 84
  c3331 : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 70 ∨ ¬ v 85
  c3334 : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 46 ∨ ¬ v 82
  c3335 : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 54 ∨ ¬ v 83
  c3336 : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 62 ∨ ¬ v 84
  c3337 : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 85
  c3338 : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 38 ∨ ¬ v 81
  c3339 : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 46 ∨ ¬ v 82
  c3340 : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 54 ∨ ¬ v 83
  c3341 : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 62 ∨ ¬ v 84
  c3342 : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 85
  c3343 : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 46 ∨ ¬ v 82
  c3344 : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 54 ∨ ¬ v 83
  c3345 : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 62 ∨ ¬ v 84
  c3346 : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 70 ∨ ¬ v 85
  c3347 : ¬ v 46 ∨ ¬ v 82 ∨ ¬ v 54 ∨ ¬ v 83
  c3348 : ¬ v 46 ∨ ¬ v 82 ∨ ¬ v 62 ∨ ¬ v 84
  c3349 : ¬ v 46 ∨ ¬ v 82 ∨ ¬ v 70 ∨ ¬ v 85
  c3350 : ¬ v 54 ∨ ¬ v 83 ∨ ¬ v 62 ∨ ¬ v 84
  c3351 : ¬ v 54 ∨ ¬ v 83 ∨ ¬ v 70 ∨ ¬ v 85
  c3352 : ¬ v 62 ∨ ¬ v 84 ∨ ¬ v 70 ∨ ¬ v 85
  c3353 : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 22 ∨ ¬ v 96
  c3355 : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 38 ∨ ¬ v 98
  c3356 : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 46 ∨ ¬ v 99
  c3357 : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 54 ∨ ¬ v 100
  c3358 : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 62 ∨ ¬ v 101
  c3359 : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 70 ∨ ¬ v 102
  c3360 : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 30 ∨ ¬ v 97
  c3361 : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 38 ∨ ¬ v 98
  c3362 : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 46 ∨ ¬ v 99
  c3363 : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 54 ∨ ¬ v 100
  c3364 : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 62 ∨ ¬ v 101
  c3365 : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 70 ∨ ¬ v 102
  c3366 : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 38 ∨ ¬ v 98
  c3367 : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 46 ∨ ¬ v 99
  c3368 : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 54 ∨ ¬ v 100
  c3369 : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 62 ∨ ¬ v 101
  c3370 : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 70 ∨ ¬ v 102
  c3371 : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 46 ∨ ¬ v 99
  c3372 : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 54 ∨ ¬ v 100
  c3373 : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 62 ∨ ¬ v 101
  c3374 : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 70 ∨ ¬ v 102
  c3375 : ¬ v 46 ∨ ¬ v 99 ∨ ¬ v 54 ∨ ¬ v 100
  c3376 : ¬ v 46 ∨ ¬ v 99 ∨ ¬ v 62 ∨ ¬ v 101
  c3377 : ¬ v 46 ∨ ¬ v 99 ∨ ¬ v 70 ∨ ¬ v 102
  c3378 : ¬ v 54 ∨ ¬ v 100 ∨ ¬ v 62 ∨ ¬ v 101
  c3379 : ¬ v 54 ∨ ¬ v 100 ∨ ¬ v 70 ∨ ¬ v 102
  c3380 : ¬ v 62 ∨ ¬ v 101 ∨ ¬ v 70 ∨ ¬ v 102
  c3382 : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 30 ∨ ¬ v 110
  c3384 : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 46 ∨ ¬ v 112
  c3385 : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 54 ∨ ¬ v 113
  c3386 : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 62 ∨ ¬ v 114
  c3387 : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 70 ∨ ¬ v 115
  c3388 : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 30 ∨ ¬ v 110

structure Input25 (v : Nat → Prop) : Prop where
  c3390 : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 46 ∨ ¬ v 112
  c3391 : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 54 ∨ ¬ v 113
  c3392 : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 62 ∨ ¬ v 114
  c3393 : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 70 ∨ ¬ v 115
  c3394 : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 38 ∨ ¬ v 111
  c3395 : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 46 ∨ ¬ v 112
  c3396 : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 54 ∨ ¬ v 113
  c3397 : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 62 ∨ ¬ v 114
  c3398 : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 70 ∨ ¬ v 115
  c3399 : ¬ v 38 ∨ ¬ v 111 ∨ ¬ v 46 ∨ ¬ v 112
  c3400 : ¬ v 38 ∨ ¬ v 111 ∨ ¬ v 54 ∨ ¬ v 113
  c3401 : ¬ v 38 ∨ ¬ v 111 ∨ ¬ v 62 ∨ ¬ v 114
  c3403 : ¬ v 46 ∨ ¬ v 112 ∨ ¬ v 54 ∨ ¬ v 113
  c3404 : ¬ v 46 ∨ ¬ v 112 ∨ ¬ v 62 ∨ ¬ v 114
  c3405 : ¬ v 46 ∨ ¬ v 112 ∨ ¬ v 70 ∨ ¬ v 115
  c3406 : ¬ v 54 ∨ ¬ v 113 ∨ ¬ v 62 ∨ ¬ v 114
  c3407 : ¬ v 54 ∨ ¬ v 113 ∨ ¬ v 70 ∨ ¬ v 115
  c3408 : ¬ v 62 ∨ ¬ v 114 ∨ ¬ v 70 ∨ ¬ v 115
  c3410 : ¬ v 169 ∨ v 87 ∨ ¬ v 121
  c3411 : ¬ v 169 ∨ ¬ v 22 ∨ v 122
  c3412 : ¬ v 169 ∨ v 22 ∨ ¬ v 122
  c3413 : ¬ v 169 ∨ ¬ v 30 ∨ v 123
  c3414 : ¬ v 169 ∨ v 30 ∨ ¬ v 123
  c3415 : ¬ v 169 ∨ ¬ v 38 ∨ v 124
  c3416 : ¬ v 169 ∨ v 38 ∨ ¬ v 124
  c3417 : ¬ v 169 ∨ ¬ v 46 ∨ v 125
  c3418 : ¬ v 169 ∨ v 46 ∨ ¬ v 125
  c3419 : ¬ v 169 ∨ ¬ v 54 ∨ v 126
  c3420 : ¬ v 169 ∨ v 54 ∨ ¬ v 126
  c3421 : ¬ v 169 ∨ ¬ v 62 ∨ v 127
  c3422 : ¬ v 169 ∨ v 62 ∨ ¬ v 127
  c3423 : ¬ v 169 ∨ ¬ v 70 ∨ v 128
  c3424 : ¬ v 169 ∨ v 70 ∨ ¬ v 128
  c3430 : v 169 ∨ ¬ v 87 ∨ ¬ v 121 ∨ ¬ v 62 ∨ ¬ v 127
  c3432 : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 30 ∨ ¬ v 123
  c3434 : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 46 ∨ ¬ v 125
  c3435 : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 54 ∨ ¬ v 126
  c3436 : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 62 ∨ ¬ v 127
  c3437 : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 70 ∨ ¬ v 128
  c3438 : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 38 ∨ ¬ v 124
  c3439 : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 46 ∨ ¬ v 125
  c3440 : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 54 ∨ ¬ v 126
  c3441 : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 62 ∨ ¬ v 127
  c3442 : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 70 ∨ ¬ v 128
  c3444 : v 169 ∨ ¬ v 38 ∨ ¬ v 124 ∨ ¬ v 54 ∨ ¬ v 126
  c3445 : v 169 ∨ ¬ v 38 ∨ ¬ v 124 ∨ ¬ v 62 ∨ ¬ v 127
  c3446 : v 169 ∨ ¬ v 38 ∨ ¬ v 124 ∨ ¬ v 70 ∨ ¬ v 128
  c3447 : v 169 ∨ ¬ v 46 ∨ ¬ v 125 ∨ ¬ v 54 ∨ ¬ v 126
  c3448 : v 169 ∨ ¬ v 46 ∨ ¬ v 125 ∨ ¬ v 62 ∨ ¬ v 127
  c3450 : v 169 ∨ ¬ v 54 ∨ ¬ v 126 ∨ ¬ v 62 ∨ ¬ v 127
  c3451 : v 169 ∨ ¬ v 54 ∨ ¬ v 126 ∨ ¬ v 70 ∨ ¬ v 128
  c3452 : v 169 ∨ ¬ v 62 ∨ ¬ v 127 ∨ ¬ v 70 ∨ ¬ v 128
  c3454 : ¬ v 170 ∨ v 87 ∨ ¬ v 134
  c3455 : ¬ v 170 ∨ ¬ v 22 ∨ v 135
  c3456 : ¬ v 170 ∨ v 22 ∨ ¬ v 135
  c3457 : ¬ v 170 ∨ ¬ v 30 ∨ v 136
  c3458 : ¬ v 170 ∨ v 30 ∨ ¬ v 136
  c3459 : ¬ v 170 ∨ ¬ v 38 ∨ v 137
  c3460 : ¬ v 170 ∨ v 38 ∨ ¬ v 137
  c3461 : ¬ v 170 ∨ ¬ v 46 ∨ v 138
  c3462 : ¬ v 170 ∨ v 46 ∨ ¬ v 138
  c3463 : ¬ v 170 ∨ ¬ v 54 ∨ v 139
  c3464 : ¬ v 170 ∨ v 54 ∨ ¬ v 139
  c3465 : ¬ v 170 ∨ ¬ v 62 ∨ v 140
  c3466 : ¬ v 170 ∨ v 62 ∨ ¬ v 140
  c3467 : ¬ v 170 ∨ ¬ v 70 ∨ v 141
  c3468 : ¬ v 170 ∨ v 70 ∨ ¬ v 141
  c3469 : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 22 ∨ ¬ v 135
  c3470 : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 30 ∨ ¬ v 136
  c3472 : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 46 ∨ ¬ v 138
  c3475 : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 70 ∨ ¬ v 141
  c3476 : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 30 ∨ ¬ v 136
  c3477 : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 38 ∨ ¬ v 137
  c3478 : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 46 ∨ ¬ v 138
  c3479 : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 54 ∨ ¬ v 139
  c3480 : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 62 ∨ ¬ v 140
  c3481 : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 70 ∨ ¬ v 141
  c3482 : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 38 ∨ ¬ v 137
  c3483 : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 46 ∨ ¬ v 138
  c3484 : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 54 ∨ ¬ v 139

structure Input26 (v : Nat → Prop) : Prop where
  c3485 : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 62 ∨ ¬ v 140
  c3486 : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 70 ∨ ¬ v 141
  c3487 : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 46 ∨ ¬ v 138
  c3488 : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 54 ∨ ¬ v 139
  c3489 : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 62 ∨ ¬ v 140
  c3490 : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 70 ∨ ¬ v 141
  c3491 : v 170 ∨ ¬ v 46 ∨ ¬ v 138 ∨ ¬ v 54 ∨ ¬ v 139
  c3492 : v 170 ∨ ¬ v 46 ∨ ¬ v 138 ∨ ¬ v 62 ∨ ¬ v 140
  c3493 : v 170 ∨ ¬ v 46 ∨ ¬ v 138 ∨ ¬ v 70 ∨ ¬ v 141
  c3494 : v 170 ∨ ¬ v 54 ∨ ¬ v 139 ∨ ¬ v 62 ∨ ¬ v 140
  c3495 : v 170 ∨ ¬ v 54 ∨ ¬ v 139 ∨ ¬ v 70 ∨ ¬ v 141
  c3496 : v 170 ∨ ¬ v 62 ∨ ¬ v 140 ∨ ¬ v 70 ∨ ¬ v 141
  c3497 : ¬ v 171 ∨ ¬ v 87 ∨ v 147
  c3498 : ¬ v 171 ∨ v 87 ∨ ¬ v 147
  c3499 : ¬ v 171 ∨ ¬ v 22 ∨ v 148
  c3500 : ¬ v 171 ∨ v 22 ∨ ¬ v 148
  c3501 : ¬ v 171 ∨ ¬ v 30 ∨ v 149
  c3502 : ¬ v 171 ∨ v 30 ∨ ¬ v 149
  c3503 : ¬ v 171 ∨ ¬ v 38 ∨ v 150
  c3504 : ¬ v 171 ∨ v 38 ∨ ¬ v 150
  c3505 : ¬ v 171 ∨ ¬ v 46 ∨ v 151
  c3506 : ¬ v 171 ∨ v 46 ∨ ¬ v 151
  c3507 : ¬ v 171 ∨ ¬ v 54 ∨ v 152
  c3508 : ¬ v 171 ∨ v 54 ∨ ¬ v 152
  c3509 : ¬ v 171 ∨ ¬ v 62 ∨ v 153
  c3510 : ¬ v 171 ∨ v 62 ∨ ¬ v 153
  c3511 : ¬ v 171 ∨ ¬ v 70 ∨ v 154
  c3512 : ¬ v 171 ∨ v 70 ∨ ¬ v 154
  c3517 : v 171 ∨ ¬ v 87 ∨ ¬ v 147 ∨ ¬ v 54 ∨ ¬ v 152
  c3518 : v 171 ∨ ¬ v 87 ∨ ¬ v 147 ∨ ¬ v 62 ∨ ¬ v 153
  c3519 : v 171 ∨ ¬ v 87 ∨ ¬ v 147 ∨ ¬ v 70 ∨ ¬ v 154
  c3520 : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 30 ∨ ¬ v 149
  c3521 : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 38 ∨ ¬ v 150
  c3522 : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 46 ∨ ¬ v 151
  c3523 : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 54 ∨ ¬ v 152
  c3524 : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 62 ∨ ¬ v 153
  c3525 : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 70 ∨ ¬ v 154
  c3526 : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 38 ∨ ¬ v 150
  c3527 : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 46 ∨ ¬ v 151
  c3528 : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 54 ∨ ¬ v 152
  c3529 : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 62 ∨ ¬ v 153
  c3530 : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 70 ∨ ¬ v 154
  c3531 : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 46 ∨ ¬ v 151
  c3532 : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 54 ∨ ¬ v 152
  c3533 : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 62 ∨ ¬ v 153
  c3534 : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 70 ∨ ¬ v 154
  c3535 : v 171 ∨ ¬ v 46 ∨ ¬ v 151 ∨ ¬ v 54 ∨ ¬ v 152
  c3536 : v 171 ∨ ¬ v 46 ∨ ¬ v 151 ∨ ¬ v 62 ∨ ¬ v 153
  c3537 : v 171 ∨ ¬ v 46 ∨ ¬ v 151 ∨ ¬ v 70 ∨ ¬ v 154
  c3538 : v 171 ∨ ¬ v 54 ∨ ¬ v 152 ∨ ¬ v 62 ∨ ¬ v 153
  c3539 : v 171 ∨ ¬ v 54 ∨ ¬ v 152 ∨ ¬ v 70 ∨ ¬ v 154
  c3540 : v 171 ∨ ¬ v 62 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 154
  c3542 : ¬ v 172 ∨ v 87 ∨ ¬ v 160
  c3543 : ¬ v 172 ∨ ¬ v 22 ∨ v 161
  c3544 : ¬ v 172 ∨ v 22 ∨ ¬ v 161
  c3545 : ¬ v 172 ∨ ¬ v 30 ∨ v 162
  c3546 : ¬ v 172 ∨ v 30 ∨ ¬ v 162
  c3547 : ¬ v 172 ∨ ¬ v 38 ∨ v 163
  c3548 : ¬ v 172 ∨ v 38 ∨ ¬ v 163
  c3549 : ¬ v 172 ∨ ¬ v 46 ∨ v 164
  c3550 : ¬ v 172 ∨ v 46 ∨ ¬ v 164
  c3551 : ¬ v 172 ∨ ¬ v 54 ∨ v 165
  c3552 : ¬ v 172 ∨ v 54 ∨ ¬ v 165
  c3553 : ¬ v 172 ∨ ¬ v 62 ∨ v 166
  c3554 : ¬ v 172 ∨ v 62 ∨ ¬ v 166
  c3555 : ¬ v 172 ∨ ¬ v 70 ∨ v 167
  c3556 : ¬ v 172 ∨ v 70 ∨ ¬ v 167
  c3564 : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 30 ∨ ¬ v 162
  c3565 : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 38 ∨ ¬ v 163
  c3567 : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 54 ∨ ¬ v 165
  c3568 : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 62 ∨ ¬ v 166
  c3569 : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 70 ∨ ¬ v 167
  c3570 : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 38 ∨ ¬ v 163
  c3571 : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 46 ∨ ¬ v 164
  c3572 : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 54 ∨ ¬ v 165
  c3573 : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 62 ∨ ¬ v 166
  c3574 : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 70 ∨ ¬ v 167
  c3576 : v 172 ∨ ¬ v 38 ∨ ¬ v 163 ∨ ¬ v 54 ∨ ¬ v 165
  c3577 : v 172 ∨ ¬ v 38 ∨ ¬ v 163 ∨ ¬ v 62 ∨ ¬ v 166
  c3578 : v 172 ∨ ¬ v 38 ∨ ¬ v 163 ∨ ¬ v 70 ∨ ¬ v 167

structure Input27 (v : Nat → Prop) : Prop where
  c3579 : v 172 ∨ ¬ v 46 ∨ ¬ v 164 ∨ ¬ v 54 ∨ ¬ v 165
  c3580 : v 172 ∨ ¬ v 46 ∨ ¬ v 164 ∨ ¬ v 62 ∨ ¬ v 166
  c3581 : v 172 ∨ ¬ v 46 ∨ ¬ v 164 ∨ ¬ v 70 ∨ ¬ v 167
  c3582 : v 172 ∨ ¬ v 54 ∨ ¬ v 165 ∨ ¬ v 62 ∨ ¬ v 166
  c3583 : v 172 ∨ ¬ v 54 ∨ ¬ v 165 ∨ ¬ v 70 ∨ ¬ v 167
  c3584 : v 172 ∨ ¬ v 62 ∨ ¬ v 166 ∨ ¬ v 70 ∨ ¬ v 167
  c3590 : ¬ v 88 ∨ ¬ v 89 ∨ ¬ v 63 ∨ ¬ v 64
  c3592 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 32
  c3593 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 40
  c3594 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 47 ∨ ¬ v 48
  c3598 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 40
  c3599 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 48
  c3600 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 56
  c3602 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 71 ∨ ¬ v 72
  c3603 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 48
  c3604 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 55 ∨ ¬ v 56
  c3605 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 63 ∨ ¬ v 64
  c3608 : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 63 ∨ ¬ v 64
  c3609 : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 71 ∨ ¬ v 72
  c3610 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 64
  c3611 : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 71 ∨ ¬ v 72
  c3612 : ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 71 ∨ ¬ v 72
  c3615 : ¬ v 88 ∨ ¬ v 90 ∨ ¬ v 39 ∨ ¬ v 41
  c3620 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 33
  c3621 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 41
  c3623 : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 55 ∨ ¬ v 57
  c3627 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 49
  c3631 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 49
  c3632 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 55 ∨ ¬ v 57
  c3634 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 71 ∨ ¬ v 73
  c3635 : ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 57
  c3636 : ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 65
  c3638 : ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 63 ∨ ¬ v 65
  c3639 : ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 71 ∨ ¬ v 73
  c3641 : ¬ v 88 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 10
  c3643 : ¬ v 88 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 12
  c3644 : ¬ v 88 ∨ ¬ v 9 ∨ ¬ v 47 ∨ ¬ v 13
  c3648 : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 11
  c3649 : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 12
  c3650 : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 47 ∨ ¬ v 13
  c3651 : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 55 ∨ ¬ v 14
  c3652 : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 63 ∨ ¬ v 15
  c3653 : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 71 ∨ ¬ v 16
  c3654 : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 12
  c3655 : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 13
  c3656 : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 55 ∨ ¬ v 14
  c3657 : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 63 ∨ ¬ v 15
  c3658 : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 71 ∨ ¬ v 16
  c3659 : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 13
  c3660 : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 55 ∨ ¬ v 14
  c3661 : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 63 ∨ ¬ v 15
  c3662 : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 71 ∨ ¬ v 16
  c3663 : ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 55 ∨ ¬ v 14
  c3664 : ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 63 ∨ ¬ v 15
  c3665 : ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 71 ∨ ¬ v 16
  c3666 : ¬ v 55 ∨ ¬ v 14 ∨ ¬ v 63 ∨ ¬ v 15
  c3667 : ¬ v 55 ∨ ¬ v 14 ∨ ¬ v 71 ∨ ¬ v 16
  c3668 : ¬ v 63 ∨ ¬ v 15 ∨ ¬ v 71 ∨ ¬ v 16
  c3671 : ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 39 ∨ ¬ v 81
  c3672 : ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 47 ∨ ¬ v 82
  c3673 : ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 55 ∨ ¬ v 83
  c3682 : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 39 ∨ ¬ v 81
  c3683 : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 47 ∨ ¬ v 82
  c3684 : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 55 ∨ ¬ v 83
  c3685 : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 63 ∨ ¬ v 84
  c3686 : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 71 ∨ ¬ v 85
  c3687 : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 47 ∨ ¬ v 82
  c3688 : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 55 ∨ ¬ v 83
  c3689 : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 63 ∨ ¬ v 84
  c3690 : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 71 ∨ ¬ v 85
  c3691 : ¬ v 47 ∨ ¬ v 82 ∨ ¬ v 55 ∨ ¬ v 83
  c3692 : ¬ v 47 ∨ ¬ v 82 ∨ ¬ v 63 ∨ ¬ v 84
  c3693 : ¬ v 47 ∨ ¬ v 82 ∨ ¬ v 71 ∨ ¬ v 85
  c3694 : ¬ v 55 ∨ ¬ v 83 ∨ ¬ v 63 ∨ ¬ v 84
  c3695 : ¬ v 55 ∨ ¬ v 83 ∨ ¬ v 71 ∨ ¬ v 85
  c3696 : ¬ v 63 ∨ ¬ v 84 ∨ ¬ v 71 ∨ ¬ v 85
  c3699 : ¬ v 88 ∨ ¬ v 95 ∨ ¬ v 39 ∨ ¬ v 98
  c3705 : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 39 ∨ ¬ v 98
  c3706 : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 47 ∨ ¬ v 99
  c3707 : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 55 ∨ ¬ v 100

structure Input28 (v : Nat → Prop) : Prop where
  c3708 : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 63 ∨ ¬ v 101
  c3709 : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 71 ∨ ¬ v 102
  c3715 : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 47 ∨ ¬ v 99
  c3716 : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 55 ∨ ¬ v 100
  c3717 : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 63 ∨ ¬ v 101
  c3718 : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 71 ∨ ¬ v 102
  c3719 : ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 55 ∨ ¬ v 100
  c3720 : ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 63 ∨ ¬ v 101
  c3721 : ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 71 ∨ ¬ v 102
  c3722 : ¬ v 55 ∨ ¬ v 100 ∨ ¬ v 63 ∨ ¬ v 101
  c3723 : ¬ v 55 ∨ ¬ v 100 ∨ ¬ v 71 ∨ ¬ v 102
  c3724 : ¬ v 63 ∨ ¬ v 101 ∨ ¬ v 71 ∨ ¬ v 102
  c3731 : ¬ v 88 ∨ ¬ v 108 ∨ ¬ v 71 ∨ ¬ v 115
  c3732 : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 31 ∨ ¬ v 110
  c3734 : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 47 ∨ ¬ v 112
  c3735 : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 55 ∨ ¬ v 113
  c3736 : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 63 ∨ ¬ v 114
  c3737 : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 71 ∨ ¬ v 115
  c3738 : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 39 ∨ ¬ v 111
  c3739 : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 47 ∨ ¬ v 112
  c3740 : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 55 ∨ ¬ v 113
  c3741 : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 63 ∨ ¬ v 114
  c3742 : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 71 ∨ ¬ v 115
  c3744 : ¬ v 39 ∨ ¬ v 111 ∨ ¬ v 55 ∨ ¬ v 113
  c3745 : ¬ v 39 ∨ ¬ v 111 ∨ ¬ v 63 ∨ ¬ v 114
  c3746 : ¬ v 39 ∨ ¬ v 111 ∨ ¬ v 71 ∨ ¬ v 115
  c3747 : ¬ v 47 ∨ ¬ v 112 ∨ ¬ v 55 ∨ ¬ v 113
  c3748 : ¬ v 47 ∨ ¬ v 112 ∨ ¬ v 63 ∨ ¬ v 114
  c3749 : ¬ v 47 ∨ ¬ v 112 ∨ ¬ v 71 ∨ ¬ v 115
  c3750 : ¬ v 55 ∨ ¬ v 113 ∨ ¬ v 63 ∨ ¬ v 114
  c3751 : ¬ v 55 ∨ ¬ v 113 ∨ ¬ v 71 ∨ ¬ v 115
  c3752 : ¬ v 63 ∨ ¬ v 114 ∨ ¬ v 71 ∨ ¬ v 115
  c3754 : ¬ v 173 ∨ v 88 ∨ ¬ v 121
  c3755 : ¬ v 173 ∨ ¬ v 23 ∨ v 122
  c3757 : ¬ v 173 ∨ ¬ v 31 ∨ v 123
  c3759 : ¬ v 173 ∨ ¬ v 39 ∨ v 124
  c3761 : ¬ v 173 ∨ ¬ v 47 ∨ v 125
  c3765 : ¬ v 173 ∨ ¬ v 63 ∨ v 127
  c3767 : ¬ v 173 ∨ ¬ v 71 ∨ v 128
  c3777 : v 173 ∨ ¬ v 23 ∨ ¬ v 122 ∨ ¬ v 39 ∨ ¬ v 124
  c3780 : v 173 ∨ ¬ v 23 ∨ ¬ v 122 ∨ ¬ v 63 ∨ ¬ v 127
  c3782 : v 173 ∨ ¬ v 31 ∨ ¬ v 123 ∨ ¬ v 39 ∨ ¬ v 124
  c3786 : v 173 ∨ ¬ v 31 ∨ ¬ v 123 ∨ ¬ v 71 ∨ ¬ v 128
  c3788 : v 173 ∨ ¬ v 39 ∨ ¬ v 124 ∨ ¬ v 55 ∨ ¬ v 126
  c3790 : v 173 ∨ ¬ v 39 ∨ ¬ v 124 ∨ ¬ v 71 ∨ ¬ v 128
  c3794 : v 173 ∨ ¬ v 55 ∨ ¬ v 126 ∨ ¬ v 63 ∨ ¬ v 127
  c3798 : ¬ v 174 ∨ v 88 ∨ ¬ v 134
  c3799 : ¬ v 174 ∨ ¬ v 23 ∨ v 135
  c3800 : ¬ v 174 ∨ v 23 ∨ ¬ v 135
  c3801 : ¬ v 174 ∨ ¬ v 31 ∨ v 136
  c3802 : ¬ v 174 ∨ v 31 ∨ ¬ v 136
  c3805 : ¬ v 174 ∨ ¬ v 47 ∨ v 138
  c3807 : ¬ v 174 ∨ ¬ v 55 ∨ v 139
  c3810 : ¬ v 174 ∨ v 63 ∨ ¬ v 140
  c3826 : v 174 ∨ ¬ v 31 ∨ ¬ v 136 ∨ ¬ v 39 ∨ ¬ v 137
  c3830 : v 174 ∨ ¬ v 31 ∨ ¬ v 136 ∨ ¬ v 71 ∨ ¬ v 141
  c3831 : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 47 ∨ ¬ v 138
  c3832 : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 55 ∨ ¬ v 139
  c3833 : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 63 ∨ ¬ v 140
  c3834 : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 71 ∨ ¬ v 141
  c3837 : v 174 ∨ ¬ v 47 ∨ ¬ v 138 ∨ ¬ v 71 ∨ ¬ v 141
  c3838 : v 174 ∨ ¬ v 55 ∨ ¬ v 139 ∨ ¬ v 63 ∨ ¬ v 140
  c3840 : v 174 ∨ ¬ v 63 ∨ ¬ v 140 ∨ ¬ v 71 ∨ ¬ v 141
  c3842 : ¬ v 175 ∨ v 88 ∨ ¬ v 147
  c3843 : ¬ v 175 ∨ ¬ v 23 ∨ v 148
  c3844 : ¬ v 175 ∨ v 23 ∨ ¬ v 148
  c3845 : ¬ v 175 ∨ ¬ v 31 ∨ v 149
  c3846 : ¬ v 175 ∨ v 31 ∨ ¬ v 149
  c3847 : ¬ v 175 ∨ ¬ v 39 ∨ v 150
  c3848 : ¬ v 175 ∨ v 39 ∨ ¬ v 150
  c3849 : ¬ v 175 ∨ ¬ v 47 ∨ v 151
  c3850 : ¬ v 175 ∨ v 47 ∨ ¬ v 151
  c3851 : ¬ v 175 ∨ ¬ v 55 ∨ v 152
  c3852 : ¬ v 175 ∨ v 55 ∨ ¬ v 152
  c3853 : ¬ v 175 ∨ ¬ v 63 ∨ v 153
  c3854 : ¬ v 175 ∨ v 63 ∨ ¬ v 153
  c3855 : ¬ v 175 ∨ ¬ v 71 ∨ v 154
  c3856 : ¬ v 175 ∨ v 71 ∨ ¬ v 154
  c3864 : v 175 ∨ ¬ v 23 ∨ ¬ v 148 ∨ ¬ v 31 ∨ ¬ v 149
  c3865 : v 175 ∨ ¬ v 23 ∨ ¬ v 148 ∨ ¬ v 39 ∨ ¬ v 150

structure Input29 (v : Nat → Prop) : Prop where
  c3867 : v 175 ∨ ¬ v 23 ∨ ¬ v 148 ∨ ¬ v 55 ∨ ¬ v 152
  c3870 : v 175 ∨ ¬ v 31 ∨ ¬ v 149 ∨ ¬ v 39 ∨ ¬ v 150
  c3872 : v 175 ∨ ¬ v 31 ∨ ¬ v 149 ∨ ¬ v 55 ∨ ¬ v 152
  c3874 : v 175 ∨ ¬ v 31 ∨ ¬ v 149 ∨ ¬ v 71 ∨ ¬ v 154
  c3875 : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 47 ∨ ¬ v 151
  c3876 : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 55 ∨ ¬ v 152
  c3877 : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 63 ∨ ¬ v 153
  c3878 : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 71 ∨ ¬ v 154
  c3879 : v 175 ∨ ¬ v 47 ∨ ¬ v 151 ∨ ¬ v 55 ∨ ¬ v 152
  c3880 : v 175 ∨ ¬ v 47 ∨ ¬ v 151 ∨ ¬ v 63 ∨ ¬ v 153
  c3881 : v 175 ∨ ¬ v 47 ∨ ¬ v 151 ∨ ¬ v 71 ∨ ¬ v 154
  c3883 : v 175 ∨ ¬ v 55 ∨ ¬ v 152 ∨ ¬ v 71 ∨ ¬ v 154
  c3884 : v 175 ∨ ¬ v 63 ∨ ¬ v 153 ∨ ¬ v 71 ∨ ¬ v 154
  c3886 : ¬ v 176 ∨ v 88 ∨ ¬ v 160
  c3887 : ¬ v 176 ∨ ¬ v 23 ∨ v 161
  c3888 : ¬ v 176 ∨ v 23 ∨ ¬ v 161
  c3889 : ¬ v 176 ∨ ¬ v 31 ∨ v 162
  c3890 : ¬ v 176 ∨ v 31 ∨ ¬ v 162
  c3891 : ¬ v 176 ∨ ¬ v 39 ∨ v 163
  c3892 : ¬ v 176 ∨ v 39 ∨ ¬ v 163
  c3893 : ¬ v 176 ∨ ¬ v 47 ∨ v 164
  c3894 : ¬ v 176 ∨ v 47 ∨ ¬ v 164
  c3895 : ¬ v 176 ∨ ¬ v 55 ∨ v 165
  c3896 : ¬ v 176 ∨ v 55 ∨ ¬ v 165
  c3897 : ¬ v 176 ∨ ¬ v 63 ∨ v 166
  c3898 : ¬ v 176 ∨ v 63 ∨ ¬ v 166
  c3899 : ¬ v 176 ∨ ¬ v 71 ∨ v 167
  c3909 : v 176 ∨ ¬ v 23 ∨ ¬ v 161 ∨ ¬ v 39 ∨ ¬ v 163
  c3910 : v 176 ∨ ¬ v 23 ∨ ¬ v 161 ∨ ¬ v 47 ∨ ¬ v 164
  c3911 : v 176 ∨ ¬ v 23 ∨ ¬ v 161 ∨ ¬ v 55 ∨ ¬ v 165
  c3914 : v 176 ∨ ¬ v 31 ∨ ¬ v 162 ∨ ¬ v 39 ∨ ¬ v 163
  c3915 : v 176 ∨ ¬ v 31 ∨ ¬ v 162 ∨ ¬ v 47 ∨ ¬ v 164
  c3916 : v 176 ∨ ¬ v 31 ∨ ¬ v 162 ∨ ¬ v 55 ∨ ¬ v 165
  c3919 : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 47 ∨ ¬ v 164
  c3920 : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 55 ∨ ¬ v 165
  c3921 : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 63 ∨ ¬ v 166
  c3922 : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 71 ∨ ¬ v 167
  c3924 : v 176 ∨ ¬ v 47 ∨ ¬ v 164 ∨ ¬ v 63 ∨ ¬ v 166
  c3926 : v 176 ∨ ¬ v 55 ∨ ¬ v 165 ∨ ¬ v 63 ∨ ¬ v 166
  c3927 : v 176 ∨ ¬ v 55 ∨ ¬ v 165 ∨ ¬ v 71 ∨ ¬ v 167
  c3928 : v 176 ∨ ¬ v 63 ∨ ¬ v 166 ∨ ¬ v 71 ∨ ¬ v 167
  c3929 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 24 ∨ ¬ v 25
  c3931 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 40 ∨ ¬ v 41
  c3932 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 48 ∨ ¬ v 49
  c3933 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 56 ∨ ¬ v 57
  c3934 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 64 ∨ ¬ v 65
  c3935 : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 72 ∨ ¬ v 73
  c3957 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 10
  c3958 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 11
  c3959 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 12
  c3960 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 48 ∨ ¬ v 13
  c3961 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 56 ∨ ¬ v 14
  c3962 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 64 ∨ ¬ v 15
  c3963 : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 72 ∨ ¬ v 16
  c3964 : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 11
  c3965 : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 12
  c3966 : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 48 ∨ ¬ v 13
  c3967 : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 56 ∨ ¬ v 14
  c3968 : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 64 ∨ ¬ v 15
  c3969 : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 72 ∨ ¬ v 16
  c3970 : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 12
  c3971 : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 48 ∨ ¬ v 13
  c3972 : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 56 ∨ ¬ v 14
  c3973 : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 64 ∨ ¬ v 15
  c3974 : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 72 ∨ ¬ v 16
  c3975 : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 13
  c3976 : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 56 ∨ ¬ v 14
  c3977 : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 64 ∨ ¬ v 15
  c3978 : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 72 ∨ ¬ v 16
  c3979 : ¬ v 48 ∨ ¬ v 13 ∨ ¬ v 56 ∨ ¬ v 14
  c3980 : ¬ v 48 ∨ ¬ v 13 ∨ ¬ v 64 ∨ ¬ v 15
  c3981 : ¬ v 48 ∨ ¬ v 13 ∨ ¬ v 72 ∨ ¬ v 16
  c3982 : ¬ v 56 ∨ ¬ v 14 ∨ ¬ v 64 ∨ ¬ v 15
  c3983 : ¬ v 56 ∨ ¬ v 14 ∨ ¬ v 72 ∨ ¬ v 16
  c3984 : ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 72 ∨ ¬ v 16
  c3986 : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 32 ∨ ¬ v 80
  c3987 : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 40 ∨ ¬ v 81
  c3988 : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 48 ∨ ¬ v 82
  c3989 : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 56 ∨ ¬ v 83
  c3990 : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 64 ∨ ¬ v 84

structure Input30 (v : Nat → Prop) : Prop where
  c3991 : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 72 ∨ ¬ v 85
  c3998 : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 40 ∨ ¬ v 81
  c3999 : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 48 ∨ ¬ v 82
  c4001 : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 64 ∨ ¬ v 84
  c4007 : ¬ v 48 ∨ ¬ v 82 ∨ ¬ v 56 ∨ ¬ v 83
  c4008 : ¬ v 48 ∨ ¬ v 82 ∨ ¬ v 64 ∨ ¬ v 84
  c4012 : ¬ v 64 ∨ ¬ v 84 ∨ ¬ v 72 ∨ ¬ v 85
  c4013 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 24 ∨ ¬ v 96
  c4015 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 40 ∨ ¬ v 98
  c4016 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 48 ∨ ¬ v 99
  c4017 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 56 ∨ ¬ v 100
  c4018 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 64 ∨ ¬ v 101
  c4019 : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 72 ∨ ¬ v 102
  c4021 : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 40 ∨ ¬ v 98
  c4022 : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 48 ∨ ¬ v 99
  c4023 : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 56 ∨ ¬ v 100
  c4024 : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 64 ∨ ¬ v 101
  c4025 : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 72 ∨ ¬ v 102
  c4031 : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 48 ∨ ¬ v 99
  c4032 : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 56 ∨ ¬ v 100
  c4033 : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 64 ∨ ¬ v 101
  c4034 : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 72 ∨ ¬ v 102
  c4036 : ¬ v 48 ∨ ¬ v 99 ∨ ¬ v 64 ∨ ¬ v 101
  c4037 : ¬ v 48 ∨ ¬ v 99 ∨ ¬ v 72 ∨ ¬ v 102
  c4038 : ¬ v 56 ∨ ¬ v 100 ∨ ¬ v 64 ∨ ¬ v 101
  c4039 : ¬ v 56 ∨ ¬ v 100 ∨ ¬ v 72 ∨ ¬ v 102
  c4040 : ¬ v 64 ∨ ¬ v 101 ∨ ¬ v 72 ∨ ¬ v 102
  c4041 : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 24 ∨ ¬ v 109
  c4042 : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 32 ∨ ¬ v 110
  c4045 : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 56 ∨ ¬ v 113
  c4046 : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 64 ∨ ¬ v 114
  c4047 : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 72 ∨ ¬ v 115
  c4048 : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 32 ∨ ¬ v 110
  c4050 : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 48 ∨ ¬ v 112
  c4051 : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 56 ∨ ¬ v 113
  c4052 : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 64 ∨ ¬ v 114
  c4053 : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 72 ∨ ¬ v 115
  c4055 : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 48 ∨ ¬ v 112
  c4056 : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 56 ∨ ¬ v 113
  c4057 : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 64 ∨ ¬ v 114
  c4058 : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 72 ∨ ¬ v 115
  c4063 : ¬ v 48 ∨ ¬ v 112 ∨ ¬ v 56 ∨ ¬ v 113
  c4064 : ¬ v 48 ∨ ¬ v 112 ∨ ¬ v 64 ∨ ¬ v 114
  c4065 : ¬ v 48 ∨ ¬ v 112 ∨ ¬ v 72 ∨ ¬ v 115
  c4066 : ¬ v 56 ∨ ¬ v 113 ∨ ¬ v 64 ∨ ¬ v 114
  c4067 : ¬ v 56 ∨ ¬ v 113 ∨ ¬ v 72 ∨ ¬ v 115
  c4068 : ¬ v 64 ∨ ¬ v 114 ∨ ¬ v 72 ∨ ¬ v 115
  c4069 : ¬ v 177 ∨ ¬ v 89 ∨ v 121
  c4070 : ¬ v 177 ∨ v 89 ∨ ¬ v 121
  c4071 : ¬ v 177 ∨ ¬ v 24 ∨ v 122
  c4072 : ¬ v 177 ∨ v 24 ∨ ¬ v 122
  c4074 : ¬ v 177 ∨ v 32 ∨ ¬ v 123
  c4075 : ¬ v 177 ∨ ¬ v 40 ∨ v 124
  c4076 : ¬ v 177 ∨ v 40 ∨ ¬ v 124
  c4077 : ¬ v 177 ∨ ¬ v 48 ∨ v 125
  c4079 : ¬ v 177 ∨ ¬ v 56 ∨ v 126
  c4080 : ¬ v 177 ∨ v 56 ∨ ¬ v 126
  c4081 : ¬ v 177 ∨ ¬ v 64 ∨ v 127
  c4082 : ¬ v 177 ∨ v 64 ∨ ¬ v 127
  c4083 : ¬ v 177 ∨ ¬ v 72 ∨ v 128
  c4084 : ¬ v 177 ∨ v 72 ∨ ¬ v 128
  c4085 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 24 ∨ ¬ v 122
  c4086 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 32 ∨ ¬ v 123
  c4087 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 40 ∨ ¬ v 124
  c4088 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 48 ∨ ¬ v 125
  c4089 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 56 ∨ ¬ v 126
  c4090 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 64 ∨ ¬ v 127
  c4091 : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 72 ∨ ¬ v 128
  c4096 : v 177 ∨ ¬ v 24 ∨ ¬ v 122 ∨ ¬ v 64 ∨ ¬ v 127
  c4105 : v 177 ∨ ¬ v 40 ∨ ¬ v 124 ∨ ¬ v 64 ∨ ¬ v 127
  c4106 : v 177 ∨ ¬ v 40 ∨ ¬ v 124 ∨ ¬ v 72 ∨ ¬ v 128
  c4112 : v 177 ∨ ¬ v 64 ∨ ¬ v 127 ∨ ¬ v 72 ∨ ¬ v 128
  c4113 : ¬ v 178 ∨ ¬ v 89 ∨ v 134
  c4115 : ¬ v 178 ∨ ¬ v 24 ∨ v 135
  c4116 : ¬ v 178 ∨ v 24 ∨ ¬ v 135
  c4117 : ¬ v 178 ∨ ¬ v 32 ∨ v 136
  c4118 : ¬ v 178 ∨ v 32 ∨ ¬ v 136
  c4119 : ¬ v 178 ∨ ¬ v 40 ∨ v 137
  c4120 : ¬ v 178 ∨ v 40 ∨ ¬ v 137
  c4121 : ¬ v 178 ∨ ¬ v 48 ∨ v 138

structure Input31 (v : Nat → Prop) : Prop where
  c4122 : ¬ v 178 ∨ v 48 ∨ ¬ v 138
  c4123 : ¬ v 178 ∨ ¬ v 56 ∨ v 139
  c4126 : ¬ v 178 ∨ v 64 ∨ ¬ v 140
  c4127 : ¬ v 178 ∨ ¬ v 72 ∨ v 141
  c4128 : ¬ v 178 ∨ v 72 ∨ ¬ v 141
  c4129 : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 24 ∨ ¬ v 135
  c4130 : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 32 ∨ ¬ v 136
  c4131 : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 40 ∨ ¬ v 137
  c4132 : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 48 ∨ ¬ v 138
  c4134 : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 64 ∨ ¬ v 140
  c4135 : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 72 ∨ ¬ v 141
  c4140 : v 178 ∨ ¬ v 24 ∨ ¬ v 135 ∨ ¬ v 64 ∨ ¬ v 140
  c4143 : v 178 ∨ ¬ v 32 ∨ ¬ v 136 ∨ ¬ v 48 ∨ ¬ v 138
  c4150 : v 178 ∨ ¬ v 40 ∨ ¬ v 137 ∨ ¬ v 72 ∨ ¬ v 141
  c4151 : v 178 ∨ ¬ v 48 ∨ ¬ v 138 ∨ ¬ v 56 ∨ ¬ v 139
  c4153 : v 178 ∨ ¬ v 48 ∨ ¬ v 138 ∨ ¬ v 72 ∨ ¬ v 141
  c4154 : v 178 ∨ ¬ v 56 ∨ ¬ v 139 ∨ ¬ v 64 ∨ ¬ v 140
  c4155 : v 178 ∨ ¬ v 56 ∨ ¬ v 139 ∨ ¬ v 72 ∨ ¬ v 141
  c4156 : v 178 ∨ ¬ v 64 ∨ ¬ v 140 ∨ ¬ v 72 ∨ ¬ v 141
  c4157 : ¬ v 179 ∨ ¬ v 89 ∨ v 147
  c4158 : ¬ v 179 ∨ v 89 ∨ ¬ v 147
  c4159 : ¬ v 179 ∨ ¬ v 24 ∨ v 148
  c4160 : ¬ v 179 ∨ v 24 ∨ ¬ v 148
  c4161 : ¬ v 179 ∨ ¬ v 32 ∨ v 149
  c4162 : ¬ v 179 ∨ v 32 ∨ ¬ v 149
  c4163 : ¬ v 179 ∨ ¬ v 40 ∨ v 150
  c4165 : ¬ v 179 ∨ ¬ v 48 ∨ v 151
  c4166 : ¬ v 179 ∨ v 48 ∨ ¬ v 151
  c4167 : ¬ v 179 ∨ ¬ v 56 ∨ v 152
  c4168 : ¬ v 179 ∨ v 56 ∨ ¬ v 152
  c4169 : ¬ v 179 ∨ ¬ v 64 ∨ v 153
  c4170 : ¬ v 179 ∨ v 64 ∨ ¬ v 153
  c4171 : ¬ v 179 ∨ ¬ v 72 ∨ v 154
  c4172 : ¬ v 179 ∨ v 72 ∨ ¬ v 154
  c4173 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 24 ∨ ¬ v 148
  c4174 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 32 ∨ ¬ v 149
  c4175 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 40 ∨ ¬ v 150
  c4176 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 48 ∨ ¬ v 151
  c4177 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 56 ∨ ¬ v 152
  c4178 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 64 ∨ ¬ v 153
  c4179 : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 72 ∨ ¬ v 154
  c4180 : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 32 ∨ ¬ v 149
  c4181 : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 40 ∨ ¬ v 150
  c4182 : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 48 ∨ ¬ v 151
  c4183 : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 56 ∨ ¬ v 152
  c4185 : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 72 ∨ ¬ v 154
  c4186 : v 179 ∨ ¬ v 32 ∨ ¬ v 149 ∨ ¬ v 40 ∨ ¬ v 150
  c4188 : v 179 ∨ ¬ v 32 ∨ ¬ v 149 ∨ ¬ v 56 ∨ ¬ v 152
  c4190 : v 179 ∨ ¬ v 32 ∨ ¬ v 149 ∨ ¬ v 72 ∨ ¬ v 154
  c4192 : v 179 ∨ ¬ v 40 ∨ ¬ v 150 ∨ ¬ v 56 ∨ ¬ v 152
  c4195 : v 179 ∨ ¬ v 48 ∨ ¬ v 151 ∨ ¬ v 56 ∨ ¬ v 152
  c4198 : v 179 ∨ ¬ v 56 ∨ ¬ v 152 ∨ ¬ v 64 ∨ ¬ v 153
  c4199 : v 179 ∨ ¬ v 56 ∨ ¬ v 152 ∨ ¬ v 72 ∨ ¬ v 154
  c4200 : v 179 ∨ ¬ v 64 ∨ ¬ v 153 ∨ ¬ v 72 ∨ ¬ v 154
  c4201 : ¬ v 180 ∨ ¬ v 89 ∨ v 160
  c4202 : ¬ v 180 ∨ v 89 ∨ ¬ v 160
  c4203 : ¬ v 180 ∨ ¬ v 24 ∨ v 161
  c4204 : ¬ v 180 ∨ v 24 ∨ ¬ v 161
  c4205 : ¬ v 180 ∨ ¬ v 32 ∨ v 162
  c4206 : ¬ v 180 ∨ v 32 ∨ ¬ v 162
  c4207 : ¬ v 180 ∨ ¬ v 40 ∨ v 163
  c4208 : ¬ v 180 ∨ v 40 ∨ ¬ v 163
  c4209 : ¬ v 180 ∨ ¬ v 48 ∨ v 164
  c4210 : ¬ v 180 ∨ v 48 ∨ ¬ v 164
  c4211 : ¬ v 180 ∨ ¬ v 56 ∨ v 165
  c4212 : ¬ v 180 ∨ v 56 ∨ ¬ v 165
  c4214 : ¬ v 180 ∨ v 64 ∨ ¬ v 166
  c4215 : ¬ v 180 ∨ ¬ v 72 ∨ v 167
  c4216 : ¬ v 180 ∨ v 72 ∨ ¬ v 167
  c4222 : v 180 ∨ ¬ v 89 ∨ ¬ v 160 ∨ ¬ v 64 ∨ ¬ v 166
  c4224 : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 32 ∨ ¬ v 162
  c4225 : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 40 ∨ ¬ v 163
  c4226 : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 48 ∨ ¬ v 164
  c4227 : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 56 ∨ ¬ v 165
  c4228 : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 64 ∨ ¬ v 166
  c4229 : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 72 ∨ ¬ v 167
  c4230 : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 40 ∨ ¬ v 163
  c4231 : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 48 ∨ ¬ v 164
  c4232 : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 56 ∨ ¬ v 165
  c4233 : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 64 ∨ ¬ v 166

structure Input32 (v : Nat → Prop) : Prop where
  c4234 : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 72 ∨ ¬ v 167
  c4236 : v 180 ∨ ¬ v 40 ∨ ¬ v 163 ∨ ¬ v 56 ∨ ¬ v 165
  c4237 : v 180 ∨ ¬ v 40 ∨ ¬ v 163 ∨ ¬ v 64 ∨ ¬ v 166
  c4239 : v 180 ∨ ¬ v 48 ∨ ¬ v 164 ∨ ¬ v 56 ∨ ¬ v 165
  c4240 : v 180 ∨ ¬ v 48 ∨ ¬ v 164 ∨ ¬ v 64 ∨ ¬ v 166
  c4242 : v 180 ∨ ¬ v 56 ∨ ¬ v 165 ∨ ¬ v 64 ∨ ¬ v 166
  c4243 : v 180 ∨ ¬ v 56 ∨ ¬ v 165 ∨ ¬ v 72 ∨ ¬ v 167
  c4244 : v 180 ∨ ¬ v 64 ∨ ¬ v 166 ∨ ¬ v 72 ∨ ¬ v 167
  c4245 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 10
  c4246 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 11
  c4247 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 41 ∨ ¬ v 12
  c4248 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 49 ∨ ¬ v 13
  c4249 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 14
  c4250 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 65 ∨ ¬ v 15
  c4251 : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 73 ∨ ¬ v 16
  c4252 : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 11
  c4253 : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 41 ∨ ¬ v 12
  c4254 : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 49 ∨ ¬ v 13
  c4255 : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 57 ∨ ¬ v 14
  c4256 : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 65 ∨ ¬ v 15
  c4257 : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 73 ∨ ¬ v 16
  c4258 : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 12
  c4259 : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 49 ∨ ¬ v 13
  c4260 : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 14
  c4261 : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 65 ∨ ¬ v 15
  c4262 : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 73 ∨ ¬ v 16
  c4263 : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 13
  c4264 : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 14
  c4265 : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 65 ∨ ¬ v 15
  c4267 : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 14
  c4268 : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 65 ∨ ¬ v 15
  c4269 : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 73 ∨ ¬ v 16
  c4270 : ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 65 ∨ ¬ v 15
  c4271 : ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 73 ∨ ¬ v 16
  c4272 : ¬ v 65 ∨ ¬ v 15 ∨ ¬ v 73 ∨ ¬ v 16
  c4274 : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 33 ∨ ¬ v 80
  c4275 : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 41 ∨ ¬ v 81
  c4276 : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 49 ∨ ¬ v 82
  c4277 : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 57 ∨ ¬ v 83
  c4278 : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 65 ∨ ¬ v 84
  c4279 : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 73 ∨ ¬ v 85
  c4286 : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 81
  c4287 : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 49 ∨ ¬ v 82
  c4288 : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 57 ∨ ¬ v 83
  c4289 : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 65 ∨ ¬ v 84
  c4293 : ¬ v 41 ∨ ¬ v 81 ∨ ¬ v 65 ∨ ¬ v 84
  c4295 : ¬ v 49 ∨ ¬ v 82 ∨ ¬ v 57 ∨ ¬ v 83
  c4296 : ¬ v 49 ∨ ¬ v 82 ∨ ¬ v 65 ∨ ¬ v 84
  c4297 : ¬ v 49 ∨ ¬ v 82 ∨ ¬ v 73 ∨ ¬ v 85
  c4298 : ¬ v 57 ∨ ¬ v 83 ∨ ¬ v 65 ∨ ¬ v 84
  c4299 : ¬ v 57 ∨ ¬ v 83 ∨ ¬ v 73 ∨ ¬ v 85
  c4300 : ¬ v 65 ∨ ¬ v 84 ∨ ¬ v 73 ∨ ¬ v 85
  c4301 : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 25 ∨ ¬ v 96
  c4303 : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 41 ∨ ¬ v 98
  c4304 : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 49 ∨ ¬ v 99
  c4305 : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 57 ∨ ¬ v 100
  c4306 : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 65 ∨ ¬ v 101
  c4307 : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 73 ∨ ¬ v 102
  c4309 : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 41 ∨ ¬ v 98
  c4310 : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 49 ∨ ¬ v 99
  c4311 : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 57 ∨ ¬ v 100
  c4312 : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 65 ∨ ¬ v 101
  c4313 : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 73 ∨ ¬ v 102
  c4314 : ¬ v 33 ∨ ¬ v 97 ∨ ¬ v 41 ∨ ¬ v 98
  c4319 : ¬ v 41 ∨ ¬ v 98 ∨ ¬ v 49 ∨ ¬ v 99
  c4320 : ¬ v 41 ∨ ¬ v 98 ∨ ¬ v 57 ∨ ¬ v 100
  c4321 : ¬ v 41 ∨ ¬ v 98 ∨ ¬ v 65 ∨ ¬ v 101
  c4323 : ¬ v 49 ∨ ¬ v 99 ∨ ¬ v 57 ∨ ¬ v 100
  c4324 : ¬ v 49 ∨ ¬ v 99 ∨ ¬ v 65 ∨ ¬ v 101
  c4325 : ¬ v 49 ∨ ¬ v 99 ∨ ¬ v 73 ∨ ¬ v 102
  c4326 : ¬ v 57 ∨ ¬ v 100 ∨ ¬ v 65 ∨ ¬ v 101
  c4327 : ¬ v 57 ∨ ¬ v 100 ∨ ¬ v 73 ∨ ¬ v 102
  c4328 : ¬ v 65 ∨ ¬ v 101 ∨ ¬ v 73 ∨ ¬ v 102
  c4329 : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 25 ∨ ¬ v 109
  c4330 : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 33 ∨ ¬ v 110
  c4332 : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 49 ∨ ¬ v 112
  c4333 : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 57 ∨ ¬ v 113
  c4334 : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 65 ∨ ¬ v 114
  c4336 : ¬ v 25 ∨ ¬ v 109 ∨ ¬ v 33 ∨ ¬ v 110
  c4338 : ¬ v 25 ∨ ¬ v 109 ∨ ¬ v 49 ∨ ¬ v 112

structure Input33 (v : Nat → Prop) : Prop where
  c4341 : ¬ v 25 ∨ ¬ v 109 ∨ ¬ v 73 ∨ ¬ v 115
  c4343 : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 49 ∨ ¬ v 112
  c4344 : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 57 ∨ ¬ v 113
  c4345 : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 65 ∨ ¬ v 114
  c4346 : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 73 ∨ ¬ v 115
  c4351 : ¬ v 49 ∨ ¬ v 112 ∨ ¬ v 57 ∨ ¬ v 113
  c4352 : ¬ v 49 ∨ ¬ v 112 ∨ ¬ v 65 ∨ ¬ v 114
  c4353 : ¬ v 49 ∨ ¬ v 112 ∨ ¬ v 73 ∨ ¬ v 115
  c4355 : ¬ v 57 ∨ ¬ v 113 ∨ ¬ v 73 ∨ ¬ v 115
  c4356 : ¬ v 65 ∨ ¬ v 114 ∨ ¬ v 73 ∨ ¬ v 115
  c4357 : ¬ v 181 ∨ ¬ v 90 ∨ v 121
  c4359 : ¬ v 181 ∨ ¬ v 25 ∨ v 122
  c4360 : ¬ v 181 ∨ v 25 ∨ ¬ v 122
  c4361 : ¬ v 181 ∨ ¬ v 33 ∨ v 123
  c4362 : ¬ v 181 ∨ v 33 ∨ ¬ v 123
  c4364 : ¬ v 181 ∨ v 41 ∨ ¬ v 124
  c4365 : ¬ v 181 ∨ ¬ v 49 ∨ v 125
  c4366 : ¬ v 181 ∨ v 49 ∨ ¬ v 125
  c4367 : ¬ v 181 ∨ ¬ v 57 ∨ v 126
  c4368 : ¬ v 181 ∨ v 57 ∨ ¬ v 126
  c4370 : ¬ v 181 ∨ v 65 ∨ ¬ v 127
  c4372 : ¬ v 181 ∨ v 73 ∨ ¬ v 128
  c4373 : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 25 ∨ ¬ v 122
  c4374 : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 33 ∨ ¬ v 123
  c4375 : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 41 ∨ ¬ v 124
  c4376 : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 49 ∨ ¬ v 125
  c4377 : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 57 ∨ ¬ v 126
  c4378 : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 65 ∨ ¬ v 127
  c4383 : v 181 ∨ ¬ v 25 ∨ ¬ v 122 ∨ ¬ v 57 ∨ ¬ v 126
  c4386 : v 181 ∨ ¬ v 33 ∨ ¬ v 123 ∨ ¬ v 41 ∨ ¬ v 124
  c4401 : ¬ v 182 ∨ ¬ v 90 ∨ v 134
  c4402 : ¬ v 182 ∨ v 90 ∨ ¬ v 134
  c4403 : ¬ v 182 ∨ ¬ v 25 ∨ v 135
  c4404 : ¬ v 182 ∨ v 25 ∨ ¬ v 135
  c4406 : ¬ v 182 ∨ v 33 ∨ ¬ v 136
  c4408 : ¬ v 182 ∨ v 41 ∨ ¬ v 137
  c4409 : ¬ v 182 ∨ ¬ v 49 ∨ v 138
  c4410 : ¬ v 182 ∨ v 49 ∨ ¬ v 138
  c4411 : ¬ v 182 ∨ ¬ v 57 ∨ v 139
  c4412 : ¬ v 182 ∨ v 57 ∨ ¬ v 139
  c4414 : ¬ v 182 ∨ v 65 ∨ ¬ v 140
  c4416 : ¬ v 182 ∨ v 73 ∨ ¬ v 141
  c4417 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 25 ∨ ¬ v 135
  c4418 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 33 ∨ ¬ v 136
  c4419 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 41 ∨ ¬ v 137
  c4420 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 49 ∨ ¬ v 138
  c4421 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 57 ∨ ¬ v 139
  c4422 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 65 ∨ ¬ v 140
  c4423 : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 73 ∨ ¬ v 141
  c4425 : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 41 ∨ ¬ v 137
  c4426 : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 49 ∨ ¬ v 138
  c4427 : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 57 ∨ ¬ v 139
  c4428 : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 65 ∨ ¬ v 140
  c4430 : v 182 ∨ ¬ v 33 ∨ ¬ v 136 ∨ ¬ v 41 ∨ ¬ v 137
  c4431 : v 182 ∨ ¬ v 33 ∨ ¬ v 136 ∨ ¬ v 49 ∨ ¬ v 138
  c4439 : v 182 ∨ ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 57 ∨ ¬ v 139
  c4440 : v 182 ∨ ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 65 ∨ ¬ v 140
  c4441 : v 182 ∨ ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 73 ∨ ¬ v 141
  c4442 : v 182 ∨ ¬ v 57 ∨ ¬ v 139 ∨ ¬ v 65 ∨ ¬ v 140
  c4444 : v 182 ∨ ¬ v 65 ∨ ¬ v 140 ∨ ¬ v 73 ∨ ¬ v 141
  c4445 : ¬ v 183 ∨ ¬ v 90 ∨ v 147
  c4446 : ¬ v 183 ∨ v 90 ∨ ¬ v 147
  c4447 : ¬ v 183 ∨ ¬ v 25 ∨ v 148
  c4448 : ¬ v 183 ∨ v 25 ∨ ¬ v 148
  c4449 : ¬ v 183 ∨ ¬ v 33 ∨ v 149
  c4450 : ¬ v 183 ∨ v 33 ∨ ¬ v 149
  c4452 : ¬ v 183 ∨ v 41 ∨ ¬ v 150
  c4453 : ¬ v 183 ∨ ¬ v 49 ∨ v 151
  c4454 : ¬ v 183 ∨ v 49 ∨ ¬ v 151
  c4455 : ¬ v 183 ∨ ¬ v 57 ∨ v 152
  c4456 : ¬ v 183 ∨ v 57 ∨ ¬ v 152
  c4457 : ¬ v 183 ∨ ¬ v 65 ∨ v 153
  c4458 : ¬ v 183 ∨ v 65 ∨ ¬ v 153
  c4460 : ¬ v 183 ∨ v 73 ∨ ¬ v 154
  c4461 : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 25 ∨ ¬ v 148
  c4464 : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 49 ∨ ¬ v 151
  c4465 : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 57 ∨ ¬ v 152
  c4467 : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 73 ∨ ¬ v 154
  c4475 : v 183 ∨ ¬ v 33 ∨ ¬ v 149 ∨ ¬ v 49 ∨ ¬ v 151
  c4483 : v 183 ∨ ¬ v 49 ∨ ¬ v 151 ∨ ¬ v 57 ∨ ¬ v 152

structure Input34 (v : Nat → Prop) : Prop where
  c4484 : v 183 ∨ ¬ v 49 ∨ ¬ v 151 ∨ ¬ v 65 ∨ ¬ v 153
  c4486 : v 183 ∨ ¬ v 57 ∨ ¬ v 152 ∨ ¬ v 65 ∨ ¬ v 153
  c4487 : v 183 ∨ ¬ v 57 ∨ ¬ v 152 ∨ ¬ v 73 ∨ ¬ v 154
  c4488 : v 183 ∨ ¬ v 65 ∨ ¬ v 153 ∨ ¬ v 73 ∨ ¬ v 154
  c4489 : ¬ v 184 ∨ ¬ v 90 ∨ v 160
  c4490 : ¬ v 184 ∨ v 90 ∨ ¬ v 160
  c4491 : ¬ v 184 ∨ ¬ v 25 ∨ v 161
  c4493 : ¬ v 184 ∨ ¬ v 33 ∨ v 162
  c4494 : ¬ v 184 ∨ v 33 ∨ ¬ v 162
  c4496 : ¬ v 184 ∨ v 41 ∨ ¬ v 163
  c4497 : ¬ v 184 ∨ ¬ v 49 ∨ v 164
  c4499 : ¬ v 184 ∨ ¬ v 57 ∨ v 165
  c4503 : ¬ v 184 ∨ ¬ v 73 ∨ v 167
  c4510 : v 184 ∨ ¬ v 90 ∨ ¬ v 160 ∨ ¬ v 65 ∨ ¬ v 166
  c4516 : v 184 ∨ ¬ v 25 ∨ ¬ v 161 ∨ ¬ v 65 ∨ ¬ v 166
  c4530 : v 184 ∨ ¬ v 57 ∨ ¬ v 165 ∨ ¬ v 65 ∨ ¬ v 166
  c4532 : v 184 ∨ ¬ v 65 ∨ ¬ v 166 ∨ ¬ v 73 ∨ ¬ v 167
  c4534 : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 11 ∨ ¬ v 80
  c4535 : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 12 ∨ ¬ v 81
  c4536 : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 13 ∨ ¬ v 82
  c4537 : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 14 ∨ ¬ v 83
  c4538 : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 15 ∨ ¬ v 84
  c4542 : ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 13 ∨ ¬ v 82
  c4543 : ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 14 ∨ ¬ v 83
  c4544 : ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 15 ∨ ¬ v 84
  c4546 : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 12 ∨ ¬ v 81
  c4547 : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 13 ∨ ¬ v 82
  c4548 : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 14 ∨ ¬ v 83
  c4549 : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 84
  c4550 : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 16 ∨ ¬ v 85
  c4551 : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 13 ∨ ¬ v 82
  c4552 : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 14 ∨ ¬ v 83
  c4553 : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 15 ∨ ¬ v 84
  c4554 : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 16 ∨ ¬ v 85
  c4555 : ¬ v 13 ∨ ¬ v 82 ∨ ¬ v 14 ∨ ¬ v 83
  c4556 : ¬ v 13 ∨ ¬ v 82 ∨ ¬ v 15 ∨ ¬ v 84
  c4557 : ¬ v 13 ∨ ¬ v 82 ∨ ¬ v 16 ∨ ¬ v 85
  c4558 : ¬ v 14 ∨ ¬ v 83 ∨ ¬ v 15 ∨ ¬ v 84
  c4559 : ¬ v 14 ∨ ¬ v 83 ∨ ¬ v 16 ∨ ¬ v 85
  c4560 : ¬ v 15 ∨ ¬ v 84 ∨ ¬ v 16 ∨ ¬ v 85
  c4561 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 10 ∨ ¬ v 96
  c4562 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 11 ∨ ¬ v 97
  c4563 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 12 ∨ ¬ v 98
  c4564 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 13 ∨ ¬ v 99
  c4565 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 14 ∨ ¬ v 100
  c4566 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 15 ∨ ¬ v 101
  c4567 : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 16 ∨ ¬ v 102
  c4568 : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 11 ∨ ¬ v 97
  c4569 : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 12 ∨ ¬ v 98
  c4570 : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 13 ∨ ¬ v 99
  c4571 : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 14 ∨ ¬ v 100
  c4572 : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 15 ∨ ¬ v 101
  c4573 : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 16 ∨ ¬ v 102
  c4579 : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 13 ∨ ¬ v 99
  c4580 : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 14 ∨ ¬ v 100
  c4581 : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 15 ∨ ¬ v 101
  c4582 : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 16 ∨ ¬ v 102
  c4583 : ¬ v 13 ∨ ¬ v 99 ∨ ¬ v 14 ∨ ¬ v 100
  c4584 : ¬ v 13 ∨ ¬ v 99 ∨ ¬ v 15 ∨ ¬ v 101
  c4585 : ¬ v 13 ∨ ¬ v 99 ∨ ¬ v 16 ∨ ¬ v 102
  c4586 : ¬ v 14 ∨ ¬ v 100 ∨ ¬ v 15 ∨ ¬ v 101
  c4587 : ¬ v 14 ∨ ¬ v 100 ∨ ¬ v 16 ∨ ¬ v 102
  c4588 : ¬ v 15 ∨ ¬ v 101 ∨ ¬ v 16 ∨ ¬ v 102
  c4589 : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 10 ∨ ¬ v 109
  c4590 : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 11 ∨ ¬ v 110
  c4592 : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 13 ∨ ¬ v 112
  c4593 : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 14 ∨ ¬ v 113
  c4594 : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 15 ∨ ¬ v 114
  c4595 : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 16 ∨ ¬ v 115
  c4596 : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 11 ∨ ¬ v 110
  c4598 : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 13 ∨ ¬ v 112
  c4599 : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 14 ∨ ¬ v 113
  c4600 : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 15 ∨ ¬ v 114
  c4601 : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 16 ∨ ¬ v 115
  c4603 : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 13 ∨ ¬ v 112
  c4604 : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 14 ∨ ¬ v 113
  c4605 : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 15 ∨ ¬ v 114
  c4606 : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 16 ∨ ¬ v 115
  c4610 : ¬ v 12 ∨ ¬ v 111 ∨ ¬ v 16 ∨ ¬ v 115
  c4611 : ¬ v 13 ∨ ¬ v 112 ∨ ¬ v 14 ∨ ¬ v 113

structure Input35 (v : Nat → Prop) : Prop where
  c4612 : ¬ v 13 ∨ ¬ v 112 ∨ ¬ v 15 ∨ ¬ v 114
  c4613 : ¬ v 13 ∨ ¬ v 112 ∨ ¬ v 16 ∨ ¬ v 115
  c4614 : ¬ v 14 ∨ ¬ v 113 ∨ ¬ v 15 ∨ ¬ v 114
  c4615 : ¬ v 14 ∨ ¬ v 113 ∨ ¬ v 16 ∨ ¬ v 115
  c4616 : ¬ v 15 ∨ ¬ v 114 ∨ ¬ v 16 ∨ ¬ v 115
  c4618 : ¬ v 185 ∨ v 9 ∨ ¬ v 121
  c4619 : ¬ v 185 ∨ ¬ v 10 ∨ v 122
  c4620 : ¬ v 185 ∨ v 10 ∨ ¬ v 122
  c4622 : ¬ v 185 ∨ v 11 ∨ ¬ v 123
  c4623 : ¬ v 185 ∨ ¬ v 12 ∨ v 124
  c4624 : ¬ v 185 ∨ v 12 ∨ ¬ v 124
  c4625 : ¬ v 185 ∨ ¬ v 13 ∨ v 125
  c4626 : ¬ v 185 ∨ v 13 ∨ ¬ v 125
  c4627 : ¬ v 185 ∨ ¬ v 14 ∨ v 126
  c4628 : ¬ v 185 ∨ v 14 ∨ ¬ v 126
  c4629 : ¬ v 185 ∨ ¬ v 15 ∨ v 127
  c4630 : ¬ v 185 ∨ v 15 ∨ ¬ v 127
  c4631 : ¬ v 185 ∨ ¬ v 16 ∨ v 128
  c4632 : ¬ v 185 ∨ v 16 ∨ ¬ v 128
  c4633 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 10 ∨ ¬ v 122
  c4634 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 11 ∨ ¬ v 123
  c4635 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 12 ∨ ¬ v 124
  c4636 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 13 ∨ ¬ v 125
  c4637 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 14 ∨ ¬ v 126
  c4638 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 15 ∨ ¬ v 127
  c4639 : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 16 ∨ ¬ v 128
  c4640 : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 11 ∨ ¬ v 123
  c4641 : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 12 ∨ ¬ v 124
  c4642 : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 13 ∨ ¬ v 125
  c4643 : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 14 ∨ ¬ v 126
  c4644 : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 15 ∨ ¬ v 127
  c4645 : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 16 ∨ ¬ v 128
  c4646 : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 12 ∨ ¬ v 124
  c4647 : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 13 ∨ ¬ v 125
  c4648 : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 14 ∨ ¬ v 126
  c4649 : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 15 ∨ ¬ v 127
  c4650 : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 16 ∨ ¬ v 128
  c4652 : v 185 ∨ ¬ v 12 ∨ ¬ v 124 ∨ ¬ v 14 ∨ ¬ v 126
  c4653 : v 185 ∨ ¬ v 12 ∨ ¬ v 124 ∨ ¬ v 15 ∨ ¬ v 127
  c4654 : v 185 ∨ ¬ v 12 ∨ ¬ v 124 ∨ ¬ v 16 ∨ ¬ v 128
  c4655 : v 185 ∨ ¬ v 13 ∨ ¬ v 125 ∨ ¬ v 14 ∨ ¬ v 126
  c4656 : v 185 ∨ ¬ v 13 ∨ ¬ v 125 ∨ ¬ v 15 ∨ ¬ v 127
  c4657 : v 185 ∨ ¬ v 13 ∨ ¬ v 125 ∨ ¬ v 16 ∨ ¬ v 128
  c4658 : v 185 ∨ ¬ v 14 ∨ ¬ v 126 ∨ ¬ v 15 ∨ ¬ v 127
  c4659 : v 185 ∨ ¬ v 14 ∨ ¬ v 126 ∨ ¬ v 16 ∨ ¬ v 128
  c4660 : v 185 ∨ ¬ v 15 ∨ ¬ v 127 ∨ ¬ v 16 ∨ ¬ v 128
  c4662 : ¬ v 186 ∨ v 9 ∨ ¬ v 134
  c4663 : ¬ v 186 ∨ ¬ v 10 ∨ v 135
  c4664 : ¬ v 186 ∨ v 10 ∨ ¬ v 135
  c4665 : ¬ v 186 ∨ ¬ v 11 ∨ v 136
  c4666 : ¬ v 186 ∨ v 11 ∨ ¬ v 136
  c4667 : ¬ v 186 ∨ ¬ v 12 ∨ v 137
  c4668 : ¬ v 186 ∨ v 12 ∨ ¬ v 137
  c4669 : ¬ v 186 ∨ ¬ v 13 ∨ v 138
  c4670 : ¬ v 186 ∨ v 13 ∨ ¬ v 138
  c4672 : ¬ v 186 ∨ v 14 ∨ ¬ v 139
  c4673 : ¬ v 186 ∨ ¬ v 15 ∨ v 140
  c4674 : ¬ v 186 ∨ v 15 ∨ ¬ v 140
  c4676 : ¬ v 186 ∨ v 16 ∨ ¬ v 141
  c4677 : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 10 ∨ ¬ v 135
  c4678 : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 11 ∨ ¬ v 136
  c4679 : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 12 ∨ ¬ v 137
  c4680 : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 13 ∨ ¬ v 138
  c4681 : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 14 ∨ ¬ v 139
  c4682 : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 15 ∨ ¬ v 140
  c4684 : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 11 ∨ ¬ v 136
  c4685 : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 12 ∨ ¬ v 137
  c4686 : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 13 ∨ ¬ v 138
  c4687 : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 14 ∨ ¬ v 139
  c4688 : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 15 ∨ ¬ v 140
  c4689 : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 16 ∨ ¬ v 141
  c4690 : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 12 ∨ ¬ v 137
  c4691 : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 138
  c4692 : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 14 ∨ ¬ v 139
  c4693 : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 15 ∨ ¬ v 140
  c4694 : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 16 ∨ ¬ v 141
  c4695 : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 13 ∨ ¬ v 138
  c4696 : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 14 ∨ ¬ v 139
  c4697 : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 15 ∨ ¬ v 140
  c4698 : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 16 ∨ ¬ v 141

structure Input36 (v : Nat → Prop) : Prop where
  c4699 : v 186 ∨ ¬ v 13 ∨ ¬ v 138 ∨ ¬ v 14 ∨ ¬ v 139
  c4700 : v 186 ∨ ¬ v 13 ∨ ¬ v 138 ∨ ¬ v 15 ∨ ¬ v 140
  c4701 : v 186 ∨ ¬ v 13 ∨ ¬ v 138 ∨ ¬ v 16 ∨ ¬ v 141
  c4702 : v 186 ∨ ¬ v 14 ∨ ¬ v 139 ∨ ¬ v 15 ∨ ¬ v 140
  c4704 : v 186 ∨ ¬ v 15 ∨ ¬ v 140 ∨ ¬ v 16 ∨ ¬ v 141
  c4706 : ¬ v 187 ∨ v 9 ∨ ¬ v 147
  c4707 : ¬ v 187 ∨ ¬ v 10 ∨ v 148
  c4708 : ¬ v 187 ∨ v 10 ∨ ¬ v 148
  c4709 : ¬ v 187 ∨ ¬ v 11 ∨ v 149
  c4710 : ¬ v 187 ∨ v 11 ∨ ¬ v 149
  c4711 : ¬ v 187 ∨ ¬ v 12 ∨ v 150
  c4712 : ¬ v 187 ∨ v 12 ∨ ¬ v 150
  c4713 : ¬ v 187 ∨ ¬ v 13 ∨ v 151
  c4714 : ¬ v 187 ∨ v 13 ∨ ¬ v 151
  c4715 : ¬ v 187 ∨ ¬ v 14 ∨ v 152
  c4716 : ¬ v 187 ∨ v 14 ∨ ¬ v 152
  c4718 : ¬ v 187 ∨ v 15 ∨ ¬ v 153
  c4719 : ¬ v 187 ∨ ¬ v 16 ∨ v 154
  c4720 : ¬ v 187 ∨ v 16 ∨ ¬ v 154
  c4721 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 10 ∨ ¬ v 148
  c4722 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 11 ∨ ¬ v 149
  c4723 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 12 ∨ ¬ v 150
  c4724 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 13 ∨ ¬ v 151
  c4725 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 14 ∨ ¬ v 152
  c4726 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 15 ∨ ¬ v 153
  c4727 : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 16 ∨ ¬ v 154
  c4728 : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 11 ∨ ¬ v 149
  c4729 : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 12 ∨ ¬ v 150
  c4730 : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 13 ∨ ¬ v 151
  c4731 : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 14 ∨ ¬ v 152
  c4732 : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 15 ∨ ¬ v 153
  c4733 : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 16 ∨ ¬ v 154
  c4734 : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 12 ∨ ¬ v 150
  c4735 : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 13 ∨ ¬ v 151
  c4736 : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 14 ∨ ¬ v 152
  c4737 : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 15 ∨ ¬ v 153
  c4739 : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 13 ∨ ¬ v 151
  c4740 : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 14 ∨ ¬ v 152
  c4741 : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 15 ∨ ¬ v 153
  c4742 : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 16 ∨ ¬ v 154
  c4743 : v 187 ∨ ¬ v 13 ∨ ¬ v 151 ∨ ¬ v 14 ∨ ¬ v 152
  c4744 : v 187 ∨ ¬ v 13 ∨ ¬ v 151 ∨ ¬ v 15 ∨ ¬ v 153
  c4745 : v 187 ∨ ¬ v 13 ∨ ¬ v 151 ∨ ¬ v 16 ∨ ¬ v 154
  c4746 : v 187 ∨ ¬ v 14 ∨ ¬ v 152 ∨ ¬ v 15 ∨ ¬ v 153
  c4747 : v 187 ∨ ¬ v 14 ∨ ¬ v 152 ∨ ¬ v 16 ∨ ¬ v 154
  c4748 : v 187 ∨ ¬ v 15 ∨ ¬ v 153 ∨ ¬ v 16 ∨ ¬ v 154
  c4749 : ¬ v 188 ∨ ¬ v 9 ∨ v 160
  c4750 : ¬ v 188 ∨ v 9 ∨ ¬ v 160
  c4751 : ¬ v 188 ∨ ¬ v 10 ∨ v 161
  c4752 : ¬ v 188 ∨ v 10 ∨ ¬ v 161
  c4753 : ¬ v 188 ∨ ¬ v 11 ∨ v 162
  c4754 : ¬ v 188 ∨ v 11 ∨ ¬ v 162
  c4755 : ¬ v 188 ∨ ¬ v 12 ∨ v 163
  c4756 : ¬ v 188 ∨ v 12 ∨ ¬ v 163
  c4757 : ¬ v 188 ∨ ¬ v 13 ∨ v 164
  c4758 : ¬ v 188 ∨ v 13 ∨ ¬ v 164
  c4759 : ¬ v 188 ∨ ¬ v 14 ∨ v 165
  c4760 : ¬ v 188 ∨ v 14 ∨ ¬ v 165
  c4761 : ¬ v 188 ∨ ¬ v 15 ∨ v 166
  c4762 : ¬ v 188 ∨ v 15 ∨ ¬ v 166
  c4764 : ¬ v 188 ∨ v 16 ∨ ¬ v 167
  c4765 : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 10 ∨ ¬ v 161
  c4766 : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 11 ∨ ¬ v 162
  c4768 : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 13 ∨ ¬ v 164
  c4769 : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 14 ∨ ¬ v 165
  c4770 : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 15 ∨ ¬ v 166
  c4772 : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 11 ∨ ¬ v 162
  c4773 : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 12 ∨ ¬ v 163
  c4774 : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 13 ∨ ¬ v 164
  c4775 : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 14 ∨ ¬ v 165
  c4776 : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 15 ∨ ¬ v 166
  c4777 : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 16 ∨ ¬ v 167
  c4778 : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 12 ∨ ¬ v 163
  c4779 : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 13 ∨ ¬ v 164
  c4780 : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 14 ∨ ¬ v 165
  c4781 : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 15 ∨ ¬ v 166
  c4782 : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 16 ∨ ¬ v 167
  c4783 : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 13 ∨ ¬ v 164
  c4784 : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 14 ∨ ¬ v 165
  c4785 : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 15 ∨ ¬ v 166

structure Input37 (v : Nat → Prop) : Prop where
  c4786 : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 16 ∨ ¬ v 167
  c4787 : v 188 ∨ ¬ v 13 ∨ ¬ v 164 ∨ ¬ v 14 ∨ ¬ v 165
  c4788 : v 188 ∨ ¬ v 13 ∨ ¬ v 164 ∨ ¬ v 15 ∨ ¬ v 166
  c4790 : v 188 ∨ ¬ v 14 ∨ ¬ v 165 ∨ ¬ v 15 ∨ ¬ v 166
  c4791 : v 188 ∨ ¬ v 14 ∨ ¬ v 165 ∨ ¬ v 16 ∨ ¬ v 167
  c4792 : v 188 ∨ ¬ v 15 ∨ ¬ v 166 ∨ ¬ v 16 ∨ ¬ v 167
  c4793 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 79 ∨ ¬ v 96
  c4794 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 80 ∨ ¬ v 97
  c4795 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 81 ∨ ¬ v 98
  c4796 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 82 ∨ ¬ v 99
  c4797 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 83 ∨ ¬ v 100
  c4798 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 84 ∨ ¬ v 101
  c4799 : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 85 ∨ ¬ v 102
  c4801 : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 81 ∨ ¬ v 98
  c4802 : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 82 ∨ ¬ v 99
  c4803 : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 83 ∨ ¬ v 100
  c4804 : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 84 ∨ ¬ v 101
  c4805 : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 102
  c4806 : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 81 ∨ ¬ v 98
  c4808 : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 83 ∨ ¬ v 100
  c4809 : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 84 ∨ ¬ v 101
  c4810 : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 85 ∨ ¬ v 102
  c4811 : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 82 ∨ ¬ v 99
  c4812 : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 83 ∨ ¬ v 100
  c4813 : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 84 ∨ ¬ v 101
  c4814 : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 85 ∨ ¬ v 102
  c4815 : ¬ v 82 ∨ ¬ v 99 ∨ ¬ v 83 ∨ ¬ v 100
  c4816 : ¬ v 82 ∨ ¬ v 99 ∨ ¬ v 84 ∨ ¬ v 101
  c4817 : ¬ v 82 ∨ ¬ v 99 ∨ ¬ v 85 ∨ ¬ v 102
  c4818 : ¬ v 83 ∨ ¬ v 100 ∨ ¬ v 84 ∨ ¬ v 101
  c4819 : ¬ v 83 ∨ ¬ v 100 ∨ ¬ v 85 ∨ ¬ v 102
  c4820 : ¬ v 84 ∨ ¬ v 101 ∨ ¬ v 85 ∨ ¬ v 102
  c4822 : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 80 ∨ ¬ v 110
  c4824 : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 82 ∨ ¬ v 112
  c4825 : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 83 ∨ ¬ v 113
  c4826 : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 84 ∨ ¬ v 114
  c4827 : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 85 ∨ ¬ v 115
  c4828 : ¬ v 79 ∨ ¬ v 109 ∨ ¬ v 80 ∨ ¬ v 110
  c4834 : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 81 ∨ ¬ v 111
  c4835 : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 82 ∨ ¬ v 112
  c4836 : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 83 ∨ ¬ v 113
  c4837 : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 84 ∨ ¬ v 114
  c4838 : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 85 ∨ ¬ v 115
  c4843 : ¬ v 82 ∨ ¬ v 112 ∨ ¬ v 83 ∨ ¬ v 113
  c4844 : ¬ v 82 ∨ ¬ v 112 ∨ ¬ v 84 ∨ ¬ v 114
  c4845 : ¬ v 82 ∨ ¬ v 112 ∨ ¬ v 85 ∨ ¬ v 115
  c4846 : ¬ v 83 ∨ ¬ v 113 ∨ ¬ v 84 ∨ ¬ v 114
  c4847 : ¬ v 83 ∨ ¬ v 113 ∨ ¬ v 85 ∨ ¬ v 115
  c4848 : ¬ v 84 ∨ ¬ v 114 ∨ ¬ v 85 ∨ ¬ v 115
  c4849 : ¬ v 189 ∨ ¬ v 78 ∨ v 121
  c4850 : ¬ v 189 ∨ v 78 ∨ ¬ v 121
  c4852 : ¬ v 189 ∨ v 79 ∨ ¬ v 122
  c4853 : ¬ v 189 ∨ ¬ v 80 ∨ v 123
  c4854 : ¬ v 189 ∨ v 80 ∨ ¬ v 123
  c4855 : ¬ v 189 ∨ ¬ v 81 ∨ v 124
  c4856 : ¬ v 189 ∨ v 81 ∨ ¬ v 124
  c4857 : ¬ v 189 ∨ ¬ v 82 ∨ v 125
  c4859 : ¬ v 189 ∨ ¬ v 83 ∨ v 126
  c4860 : ¬ v 189 ∨ v 83 ∨ ¬ v 126
  c4861 : ¬ v 189 ∨ ¬ v 84 ∨ v 127
  c4862 : ¬ v 189 ∨ v 84 ∨ ¬ v 127
  c4863 : ¬ v 189 ∨ ¬ v 85 ∨ v 128
  c4864 : ¬ v 189 ∨ v 85 ∨ ¬ v 128
  c4866 : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 80 ∨ ¬ v 123
  c4867 : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 81 ∨ ¬ v 124
  c4868 : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 82 ∨ ¬ v 125
  c4869 : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 83 ∨ ¬ v 126
  c4870 : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 84 ∨ ¬ v 127
  c4871 : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 85 ∨ ¬ v 128
  c4878 : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 81 ∨ ¬ v 124
  c4880 : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 83 ∨ ¬ v 126
  c4881 : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 84 ∨ ¬ v 127
  c4882 : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 85 ∨ ¬ v 128
  c4884 : v 189 ∨ ¬ v 81 ∨ ¬ v 124 ∨ ¬ v 83 ∨ ¬ v 126
  c4886 : v 189 ∨ ¬ v 81 ∨ ¬ v 124 ∨ ¬ v 85 ∨ ¬ v 128
  c4887 : v 189 ∨ ¬ v 82 ∨ ¬ v 125 ∨ ¬ v 83 ∨ ¬ v 126
  c4890 : v 189 ∨ ¬ v 83 ∨ ¬ v 126 ∨ ¬ v 84 ∨ ¬ v 127
  c4892 : v 189 ∨ ¬ v 84 ∨ ¬ v 127 ∨ ¬ v 85 ∨ ¬ v 128
  c4893 : ¬ v 190 ∨ ¬ v 78 ∨ v 134
  c4894 : ¬ v 190 ∨ v 78 ∨ ¬ v 134

structure Input38 (v : Nat → Prop) : Prop where
  c4896 : ¬ v 190 ∨ v 79 ∨ ¬ v 135
  c4897 : ¬ v 190 ∨ ¬ v 80 ∨ v 136
  c4898 : ¬ v 190 ∨ v 80 ∨ ¬ v 136
  c4899 : ¬ v 190 ∨ ¬ v 81 ∨ v 137
  c4900 : ¬ v 190 ∨ v 81 ∨ ¬ v 137
  c4901 : ¬ v 190 ∨ ¬ v 82 ∨ v 138
  c4902 : ¬ v 190 ∨ v 82 ∨ ¬ v 138
  c4903 : ¬ v 190 ∨ ¬ v 83 ∨ v 139
  c4904 : ¬ v 190 ∨ v 83 ∨ ¬ v 139
  c4905 : ¬ v 190 ∨ ¬ v 84 ∨ v 140
  c4906 : ¬ v 190 ∨ v 84 ∨ ¬ v 140
  c4907 : ¬ v 190 ∨ ¬ v 85 ∨ v 141
  c4908 : ¬ v 190 ∨ v 85 ∨ ¬ v 141
  c4910 : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 80 ∨ ¬ v 136
  c4911 : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 81 ∨ ¬ v 137
  c4912 : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 82 ∨ ¬ v 138
  c4913 : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 83 ∨ ¬ v 139
  c4914 : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 84 ∨ ¬ v 140
  c4915 : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 85 ∨ ¬ v 141
  c4920 : v 190 ∨ ¬ v 79 ∨ ¬ v 135 ∨ ¬ v 84 ∨ ¬ v 140
  c4922 : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 81 ∨ ¬ v 137
  c4923 : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 82 ∨ ¬ v 138
  c4925 : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 84 ∨ ¬ v 140
  c4926 : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 85 ∨ ¬ v 141
  c4927 : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 82 ∨ ¬ v 138
  c4928 : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 83 ∨ ¬ v 139
  c4929 : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 84 ∨ ¬ v 140
  c4930 : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 85 ∨ ¬ v 141
  c4931 : v 190 ∨ ¬ v 82 ∨ ¬ v 138 ∨ ¬ v 83 ∨ ¬ v 139
  c4932 : v 190 ∨ ¬ v 82 ∨ ¬ v 138 ∨ ¬ v 84 ∨ ¬ v 140
  c4933 : v 190 ∨ ¬ v 82 ∨ ¬ v 138 ∨ ¬ v 85 ∨ ¬ v 141
  c4934 : v 190 ∨ ¬ v 83 ∨ ¬ v 139 ∨ ¬ v 84 ∨ ¬ v 140
  c4936 : v 190 ∨ ¬ v 84 ∨ ¬ v 140 ∨ ¬ v 85 ∨ ¬ v 141
  c4937 : ¬ v 191 ∨ ¬ v 78 ∨ v 147
  c4938 : ¬ v 191 ∨ v 78 ∨ ¬ v 147
  c4940 : ¬ v 191 ∨ v 79 ∨ ¬ v 148
  c4941 : ¬ v 191 ∨ ¬ v 80 ∨ v 149
  c4942 : ¬ v 191 ∨ v 80 ∨ ¬ v 149
  c4943 : ¬ v 191 ∨ ¬ v 81 ∨ v 150
  c4944 : ¬ v 191 ∨ v 81 ∨ ¬ v 150
  c4945 : ¬ v 191 ∨ ¬ v 82 ∨ v 151
  c4946 : ¬ v 191 ∨ v 82 ∨ ¬ v 151
  c4947 : ¬ v 191 ∨ ¬ v 83 ∨ v 152
  c4948 : ¬ v 191 ∨ v 83 ∨ ¬ v 152
  c4950 : ¬ v 191 ∨ v 84 ∨ ¬ v 153
  c4951 : ¬ v 191 ∨ ¬ v 85 ∨ v 154
  c4952 : ¬ v 191 ∨ v 85 ∨ ¬ v 154
  c4954 : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 80 ∨ ¬ v 149
  c4955 : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 81 ∨ ¬ v 150
  c4956 : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 82 ∨ ¬ v 151
  c4957 : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 83 ∨ ¬ v 152
  c4959 : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 85 ∨ ¬ v 154
  c4966 : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 81 ∨ ¬ v 150
  c4967 : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 82 ∨ ¬ v 151
  c4968 : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 83 ∨ ¬ v 152
  c4969 : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 84 ∨ ¬ v 153
  c4970 : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 85 ∨ ¬ v 154
  c4971 : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 82 ∨ ¬ v 151
  c4972 : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 83 ∨ ¬ v 152
  c4973 : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 84 ∨ ¬ v 153
  c4974 : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 85 ∨ ¬ v 154
  c4975 : v 191 ∨ ¬ v 82 ∨ ¬ v 151 ∨ ¬ v 83 ∨ ¬ v 152
  c4976 : v 191 ∨ ¬ v 82 ∨ ¬ v 151 ∨ ¬ v 84 ∨ ¬ v 153
  c4977 : v 191 ∨ ¬ v 82 ∨ ¬ v 151 ∨ ¬ v 85 ∨ ¬ v 154
  c4978 : v 191 ∨ ¬ v 83 ∨ ¬ v 152 ∨ ¬ v 84 ∨ ¬ v 153
  c4979 : v 191 ∨ ¬ v 83 ∨ ¬ v 152 ∨ ¬ v 85 ∨ ¬ v 154
  c4980 : v 191 ∨ ¬ v 84 ∨ ¬ v 153 ∨ ¬ v 85 ∨ ¬ v 154
  c4981 : ¬ v 192 ∨ ¬ v 78 ∨ v 160
  c4982 : ¬ v 192 ∨ v 78 ∨ ¬ v 160
  c4984 : ¬ v 192 ∨ v 79 ∨ ¬ v 161
  c4985 : ¬ v 192 ∨ ¬ v 80 ∨ v 162
  c4986 : ¬ v 192 ∨ v 80 ∨ ¬ v 162
  c4988 : ¬ v 192 ∨ v 81 ∨ ¬ v 163
  c4989 : ¬ v 192 ∨ ¬ v 82 ∨ v 164
  c4990 : ¬ v 192 ∨ v 82 ∨ ¬ v 164
  c4992 : ¬ v 192 ∨ v 83 ∨ ¬ v 165
  c4994 : ¬ v 192 ∨ v 84 ∨ ¬ v 166
  c4995 : ¬ v 192 ∨ ¬ v 85 ∨ v 167
  c4998 : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 80 ∨ ¬ v 162
  c4999 : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 81 ∨ ¬ v 163

structure Input39 (v : Nat → Prop) : Prop where
  c5000 : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 82 ∨ ¬ v 164
  c5001 : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 83 ∨ ¬ v 165
  c5002 : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 84 ∨ ¬ v 166
  c5010 : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 81 ∨ ¬ v 163
  c5011 : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 82 ∨ ¬ v 164
  c5012 : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 83 ∨ ¬ v 165
  c5013 : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 84 ∨ ¬ v 166
  c5015 : v 192 ∨ ¬ v 81 ∨ ¬ v 163 ∨ ¬ v 82 ∨ ¬ v 164
  c5016 : v 192 ∨ ¬ v 81 ∨ ¬ v 163 ∨ ¬ v 83 ∨ ¬ v 165
  c5017 : v 192 ∨ ¬ v 81 ∨ ¬ v 163 ∨ ¬ v 84 ∨ ¬ v 166
  c5019 : v 192 ∨ ¬ v 82 ∨ ¬ v 164 ∨ ¬ v 83 ∨ ¬ v 165
  c5020 : v 192 ∨ ¬ v 82 ∨ ¬ v 164 ∨ ¬ v 84 ∨ ¬ v 166
  c5021 : v 192 ∨ ¬ v 82 ∨ ¬ v 164 ∨ ¬ v 85 ∨ ¬ v 167
  c5022 : v 192 ∨ ¬ v 83 ∨ ¬ v 165 ∨ ¬ v 84 ∨ ¬ v 166
  c5023 : v 192 ∨ ¬ v 83 ∨ ¬ v 165 ∨ ¬ v 85 ∨ ¬ v 167
  c5024 : v 192 ∨ ¬ v 84 ∨ ¬ v 166 ∨ ¬ v 85 ∨ ¬ v 167
  c5025 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 96 ∨ ¬ v 109
  c5026 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 97 ∨ ¬ v 110
  c5027 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 98 ∨ ¬ v 111
  c5028 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 99 ∨ ¬ v 112
  c5029 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 100 ∨ ¬ v 113
  c5030 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 101 ∨ ¬ v 114
  c5031 : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 102 ∨ ¬ v 115
  c5032 : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 97 ∨ ¬ v 110
  c5033 : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 98 ∨ ¬ v 111
  c5034 : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 99 ∨ ¬ v 112
  c5035 : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 100 ∨ ¬ v 113
  c5036 : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 101 ∨ ¬ v 114
  c5037 : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 102 ∨ ¬ v 115
  c5039 : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 99 ∨ ¬ v 112
  c5040 : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 100 ∨ ¬ v 113
  c5041 : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 101 ∨ ¬ v 114
  c5042 : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 102 ∨ ¬ v 115
  c5043 : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 99 ∨ ¬ v 112
  c5044 : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 100 ∨ ¬ v 113
  c5045 : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 101 ∨ ¬ v 114
  c5046 : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 102 ∨ ¬ v 115
  c5047 : ¬ v 99 ∨ ¬ v 112 ∨ ¬ v 100 ∨ ¬ v 113
  c5048 : ¬ v 99 ∨ ¬ v 112 ∨ ¬ v 101 ∨ ¬ v 114
  c5049 : ¬ v 99 ∨ ¬ v 112 ∨ ¬ v 102 ∨ ¬ v 115
  c5050 : ¬ v 100 ∨ ¬ v 113 ∨ ¬ v 101 ∨ ¬ v 114
  c5051 : ¬ v 100 ∨ ¬ v 113 ∨ ¬ v 102 ∨ ¬ v 115
  c5052 : ¬ v 101 ∨ ¬ v 114 ∨ ¬ v 102 ∨ ¬ v 115
  c5053 : ¬ v 193 ∨ ¬ v 95 ∨ v 121
  c5054 : ¬ v 193 ∨ v 95 ∨ ¬ v 121
  c5055 : ¬ v 193 ∨ ¬ v 96 ∨ v 122
  c5056 : ¬ v 193 ∨ v 96 ∨ ¬ v 122
  c5058 : ¬ v 193 ∨ v 97 ∨ ¬ v 123
  c5059 : ¬ v 193 ∨ ¬ v 98 ∨ v 124
  c5060 : ¬ v 193 ∨ v 98 ∨ ¬ v 124
  c5061 : ¬ v 193 ∨ ¬ v 99 ∨ v 125
  c5063 : ¬ v 193 ∨ ¬ v 100 ∨ v 126
  c5064 : ¬ v 193 ∨ v 100 ∨ ¬ v 126
  c5065 : ¬ v 193 ∨ ¬ v 101 ∨ v 127
  c5066 : ¬ v 193 ∨ v 101 ∨ ¬ v 127
  c5067 : ¬ v 193 ∨ ¬ v 102 ∨ v 128
  c5068 : ¬ v 193 ∨ v 102 ∨ ¬ v 128
  c5069 : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 96 ∨ ¬ v 122
  c5071 : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 98 ∨ ¬ v 124
  c5072 : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 99 ∨ ¬ v 125
  c5073 : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 100 ∨ ¬ v 126
  c5074 : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 101 ∨ ¬ v 127
  c5075 : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 102 ∨ ¬ v 128
  c5077 : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 98 ∨ ¬ v 124
  c5079 : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 100 ∨ ¬ v 126
  c5080 : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 101 ∨ ¬ v 127
  c5081 : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 102 ∨ ¬ v 128
  c5088 : v 193 ∨ ¬ v 98 ∨ ¬ v 124 ∨ ¬ v 100 ∨ ¬ v 126
  c5089 : v 193 ∨ ¬ v 98 ∨ ¬ v 124 ∨ ¬ v 101 ∨ ¬ v 127
  c5090 : v 193 ∨ ¬ v 98 ∨ ¬ v 124 ∨ ¬ v 102 ∨ ¬ v 128
  c5091 : v 193 ∨ ¬ v 99 ∨ ¬ v 125 ∨ ¬ v 100 ∨ ¬ v 126
  c5092 : v 193 ∨ ¬ v 99 ∨ ¬ v 125 ∨ ¬ v 101 ∨ ¬ v 127
  c5094 : v 193 ∨ ¬ v 100 ∨ ¬ v 126 ∨ ¬ v 101 ∨ ¬ v 127
  c5095 : v 193 ∨ ¬ v 100 ∨ ¬ v 126 ∨ ¬ v 102 ∨ ¬ v 128
  c5096 : v 193 ∨ ¬ v 101 ∨ ¬ v 127 ∨ ¬ v 102 ∨ ¬ v 128
  c5097 : ¬ v 194 ∨ ¬ v 95 ∨ v 134
  c5098 : ¬ v 194 ∨ v 95 ∨ ¬ v 134
  c5099 : ¬ v 194 ∨ ¬ v 96 ∨ v 135
  c5100 : ¬ v 194 ∨ v 96 ∨ ¬ v 135
  c5102 : ¬ v 194 ∨ v 97 ∨ ¬ v 136

structure Input40 (v : Nat → Prop) : Prop where
  c5103 : ¬ v 194 ∨ ¬ v 98 ∨ v 137
  c5104 : ¬ v 194 ∨ v 98 ∨ ¬ v 137
  c5105 : ¬ v 194 ∨ ¬ v 99 ∨ v 138
  c5106 : ¬ v 194 ∨ v 99 ∨ ¬ v 138
  c5107 : ¬ v 194 ∨ ¬ v 100 ∨ v 139
  c5108 : ¬ v 194 ∨ v 100 ∨ ¬ v 139
  c5109 : ¬ v 194 ∨ ¬ v 101 ∨ v 140
  c5110 : ¬ v 194 ∨ v 101 ∨ ¬ v 140
  c5111 : ¬ v 194 ∨ ¬ v 102 ∨ v 141
  c5112 : ¬ v 194 ∨ v 102 ∨ ¬ v 141
  c5113 : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 96 ∨ ¬ v 135
  c5115 : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 98 ∨ ¬ v 137
  c5116 : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 99 ∨ ¬ v 138
  c5117 : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 100 ∨ ¬ v 139
  c5118 : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 101 ∨ ¬ v 140
  c5119 : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 102 ∨ ¬ v 141
  c5121 : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 98 ∨ ¬ v 137
  c5122 : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 99 ∨ ¬ v 138
  c5123 : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 100 ∨ ¬ v 139
  c5124 : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 101 ∨ ¬ v 140
  c5125 : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 102 ∨ ¬ v 141
  c5130 : v 194 ∨ ¬ v 97 ∨ ¬ v 136 ∨ ¬ v 102 ∨ ¬ v 141
  c5131 : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 99 ∨ ¬ v 138
  c5132 : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 100 ∨ ¬ v 139
  c5133 : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 101 ∨ ¬ v 140
  c5134 : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 141
  c5135 : v 194 ∨ ¬ v 99 ∨ ¬ v 138 ∨ ¬ v 100 ∨ ¬ v 139
  c5136 : v 194 ∨ ¬ v 99 ∨ ¬ v 138 ∨ ¬ v 101 ∨ ¬ v 140
  c5137 : v 194 ∨ ¬ v 99 ∨ ¬ v 138 ∨ ¬ v 102 ∨ ¬ v 141
  c5138 : v 194 ∨ ¬ v 100 ∨ ¬ v 139 ∨ ¬ v 101 ∨ ¬ v 140
  c5139 : v 194 ∨ ¬ v 100 ∨ ¬ v 139 ∨ ¬ v 102 ∨ ¬ v 141
  c5140 : v 194 ∨ ¬ v 101 ∨ ¬ v 140 ∨ ¬ v 102 ∨ ¬ v 141
  c5141 : ¬ v 195 ∨ ¬ v 95 ∨ v 147
  c5142 : ¬ v 195 ∨ v 95 ∨ ¬ v 147
  c5143 : ¬ v 195 ∨ ¬ v 96 ∨ v 148
  c5144 : ¬ v 195 ∨ v 96 ∨ ¬ v 148
  c5146 : ¬ v 195 ∨ v 97 ∨ ¬ v 149
  c5147 : ¬ v 195 ∨ ¬ v 98 ∨ v 150
  c5148 : ¬ v 195 ∨ v 98 ∨ ¬ v 150
  c5149 : ¬ v 195 ∨ ¬ v 99 ∨ v 151
  c5150 : ¬ v 195 ∨ v 99 ∨ ¬ v 151
  c5151 : ¬ v 195 ∨ ¬ v 100 ∨ v 152
  c5152 : ¬ v 195 ∨ v 100 ∨ ¬ v 152
  c5153 : ¬ v 195 ∨ ¬ v 101 ∨ v 153
  c5154 : ¬ v 195 ∨ v 101 ∨ ¬ v 153
  c5155 : ¬ v 195 ∨ ¬ v 102 ∨ v 154
  c5156 : ¬ v 195 ∨ v 102 ∨ ¬ v 154
  c5157 : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 96 ∨ ¬ v 148
  c5159 : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 98 ∨ ¬ v 150
  c5160 : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 99 ∨ ¬ v 151
  c5161 : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 100 ∨ ¬ v 152
  c5162 : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 101 ∨ ¬ v 153
  c5163 : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 102 ∨ ¬ v 154
  c5165 : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 98 ∨ ¬ v 150
  c5166 : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 99 ∨ ¬ v 151
  c5167 : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 100 ∨ ¬ v 152
  c5169 : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 102 ∨ ¬ v 154
  c5175 : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 99 ∨ ¬ v 151
  c5176 : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 100 ∨ ¬ v 152
  c5177 : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 101 ∨ ¬ v 153
  c5178 : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 102 ∨ ¬ v 154
  c5179 : v 195 ∨ ¬ v 99 ∨ ¬ v 151 ∨ ¬ v 100 ∨ ¬ v 152
  c5180 : v 195 ∨ ¬ v 99 ∨ ¬ v 151 ∨ ¬ v 101 ∨ ¬ v 153
  c5181 : v 195 ∨ ¬ v 99 ∨ ¬ v 151 ∨ ¬ v 102 ∨ ¬ v 154
  c5182 : v 195 ∨ ¬ v 100 ∨ ¬ v 152 ∨ ¬ v 101 ∨ ¬ v 153
  c5183 : v 195 ∨ ¬ v 100 ∨ ¬ v 152 ∨ ¬ v 102 ∨ ¬ v 154
  c5184 : v 195 ∨ ¬ v 101 ∨ ¬ v 153 ∨ ¬ v 102 ∨ ¬ v 154
  c5185 : ¬ v 196 ∨ ¬ v 95 ∨ v 160
  c5186 : ¬ v 196 ∨ v 95 ∨ ¬ v 160
  c5187 : ¬ v 196 ∨ ¬ v 96 ∨ v 161
  c5188 : ¬ v 196 ∨ v 96 ∨ ¬ v 161
  c5190 : ¬ v 196 ∨ v 97 ∨ ¬ v 162
  c5191 : ¬ v 196 ∨ ¬ v 98 ∨ v 163
  c5192 : ¬ v 196 ∨ v 98 ∨ ¬ v 163
  c5193 : ¬ v 196 ∨ ¬ v 99 ∨ v 164
  c5194 : ¬ v 196 ∨ v 99 ∨ ¬ v 164
  c5195 : ¬ v 196 ∨ ¬ v 100 ∨ v 165
  c5196 : ¬ v 196 ∨ v 100 ∨ ¬ v 165
  c5197 : ¬ v 196 ∨ ¬ v 101 ∨ v 166
  c5198 : ¬ v 196 ∨ v 101 ∨ ¬ v 166

structure Input41 (v : Nat → Prop) : Prop where
  c5200 : ¬ v 196 ∨ v 102 ∨ ¬ v 167
  c5201 : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 96 ∨ ¬ v 161
  c5203 : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 98 ∨ ¬ v 163
  c5204 : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 99 ∨ ¬ v 164
  c5205 : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 100 ∨ ¬ v 165
  c5206 : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 101 ∨ ¬ v 166
  c5207 : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 102 ∨ ¬ v 167
  c5209 : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 98 ∨ ¬ v 163
  c5210 : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 99 ∨ ¬ v 164
  c5211 : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 100 ∨ ¬ v 165
  c5212 : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 101 ∨ ¬ v 166
  c5213 : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 102 ∨ ¬ v 167
  c5219 : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 99 ∨ ¬ v 164
  c5220 : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 100 ∨ ¬ v 165
  c5221 : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 101 ∨ ¬ v 166
  c5222 : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 102 ∨ ¬ v 167
  c5223 : v 196 ∨ ¬ v 99 ∨ ¬ v 164 ∨ ¬ v 100 ∨ ¬ v 165
  c5224 : v 196 ∨ ¬ v 99 ∨ ¬ v 164 ∨ ¬ v 101 ∨ ¬ v 166
  c5225 : v 196 ∨ ¬ v 99 ∨ ¬ v 164 ∨ ¬ v 102 ∨ ¬ v 167
  c5226 : v 196 ∨ ¬ v 100 ∨ ¬ v 165 ∨ ¬ v 101 ∨ ¬ v 166
  c5227 : v 196 ∨ ¬ v 100 ∨ ¬ v 165 ∨ ¬ v 102 ∨ ¬ v 167
  c5228 : v 196 ∨ ¬ v 101 ∨ ¬ v 166 ∨ ¬ v 102 ∨ ¬ v 167
  c5230 : ¬ v 197 ∨ v 108 ∨ ¬ v 121
  c5231 : ¬ v 197 ∨ ¬ v 109 ∨ v 122
  c5232 : ¬ v 197 ∨ v 109 ∨ ¬ v 122
  c5233 : ¬ v 197 ∨ ¬ v 110 ∨ v 123
  c5234 : ¬ v 197 ∨ v 110 ∨ ¬ v 123
  c5236 : ¬ v 197 ∨ v 111 ∨ ¬ v 124
  c5237 : ¬ v 197 ∨ ¬ v 112 ∨ v 125
  c5238 : ¬ v 197 ∨ v 112 ∨ ¬ v 125
  c5239 : ¬ v 197 ∨ ¬ v 113 ∨ v 126
  c5240 : ¬ v 197 ∨ v 113 ∨ ¬ v 126
  c5241 : ¬ v 197 ∨ ¬ v 114 ∨ v 127
  c5242 : ¬ v 197 ∨ v 114 ∨ ¬ v 127
  c5243 : ¬ v 197 ∨ ¬ v 115 ∨ v 128
  c5244 : ¬ v 197 ∨ v 115 ∨ ¬ v 128
  c5245 : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 109 ∨ ¬ v 122
  c5246 : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 110 ∨ ¬ v 123
  c5248 : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 112 ∨ ¬ v 125
  c5249 : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 113 ∨ ¬ v 126
  c5250 : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 114 ∨ ¬ v 127
  c5251 : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 115 ∨ ¬ v 128
  c5252 : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 110 ∨ ¬ v 123
  c5254 : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 112 ∨ ¬ v 125
  c5255 : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 113 ∨ ¬ v 126
  c5256 : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 114 ∨ ¬ v 127
  c5257 : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 115 ∨ ¬ v 128
  c5259 : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 112 ∨ ¬ v 125
  c5260 : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 113 ∨ ¬ v 126
  c5261 : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 114 ∨ ¬ v 127
  c5262 : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 115 ∨ ¬ v 128
  c5267 : v 197 ∨ ¬ v 112 ∨ ¬ v 125 ∨ ¬ v 113 ∨ ¬ v 126
  c5269 : v 197 ∨ ¬ v 112 ∨ ¬ v 125 ∨ ¬ v 115 ∨ ¬ v 128
  c5270 : v 197 ∨ ¬ v 113 ∨ ¬ v 126 ∨ ¬ v 114 ∨ ¬ v 127
  c5271 : v 197 ∨ ¬ v 113 ∨ ¬ v 126 ∨ ¬ v 115 ∨ ¬ v 128
  c5272 : v 197 ∨ ¬ v 114 ∨ ¬ v 127 ∨ ¬ v 115 ∨ ¬ v 128
  c5273 : ¬ v 198 ∨ ¬ v 108 ∨ v 134
  c5274 : ¬ v 198 ∨ v 108 ∨ ¬ v 134
  c5275 : ¬ v 198 ∨ ¬ v 109 ∨ v 135
  c5276 : ¬ v 198 ∨ v 109 ∨ ¬ v 135
  c5277 : ¬ v 198 ∨ ¬ v 110 ∨ v 136
  c5278 : ¬ v 198 ∨ v 110 ∨ ¬ v 136
  c5280 : ¬ v 198 ∨ v 111 ∨ ¬ v 137
  c5281 : ¬ v 198 ∨ ¬ v 112 ∨ v 138
  c5282 : ¬ v 198 ∨ v 112 ∨ ¬ v 138
  c5283 : ¬ v 198 ∨ ¬ v 113 ∨ v 139
  c5284 : ¬ v 198 ∨ v 113 ∨ ¬ v 139
  c5285 : ¬ v 198 ∨ ¬ v 114 ∨ v 140
  c5286 : ¬ v 198 ∨ v 114 ∨ ¬ v 140
  c5287 : ¬ v 198 ∨ ¬ v 115 ∨ v 141
  c5288 : ¬ v 198 ∨ v 115 ∨ ¬ v 141
  c5289 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 109 ∨ ¬ v 135
  c5290 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 110 ∨ ¬ v 136
  c5291 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 111 ∨ ¬ v 137
  c5292 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 112 ∨ ¬ v 138
  c5293 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 113 ∨ ¬ v 139
  c5294 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 114 ∨ ¬ v 140
  c5295 : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 115 ∨ ¬ v 141
  c5296 : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 110 ∨ ¬ v 136
  c5298 : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 112 ∨ ¬ v 138

structure Input42 (v : Nat → Prop) : Prop where
  c5300 : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 114 ∨ ¬ v 140
  c5301 : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 115 ∨ ¬ v 141
  c5303 : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 112 ∨ ¬ v 138
  c5304 : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 113 ∨ ¬ v 139
  c5305 : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 114 ∨ ¬ v 140
  c5306 : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 115 ∨ ¬ v 141
  c5311 : v 198 ∨ ¬ v 112 ∨ ¬ v 138 ∨ ¬ v 113 ∨ ¬ v 139
  c5312 : v 198 ∨ ¬ v 112 ∨ ¬ v 138 ∨ ¬ v 114 ∨ ¬ v 140
  c5313 : v 198 ∨ ¬ v 112 ∨ ¬ v 138 ∨ ¬ v 115 ∨ ¬ v 141
  c5314 : v 198 ∨ ¬ v 113 ∨ ¬ v 139 ∨ ¬ v 114 ∨ ¬ v 140
  c5315 : v 198 ∨ ¬ v 113 ∨ ¬ v 139 ∨ ¬ v 115 ∨ ¬ v 141
  c5316 : v 198 ∨ ¬ v 114 ∨ ¬ v 140 ∨ ¬ v 115 ∨ ¬ v 141
  c5317 : ¬ v 199 ∨ ¬ v 108 ∨ v 147
  c5318 : ¬ v 199 ∨ v 108 ∨ ¬ v 147
  c5319 : ¬ v 199 ∨ ¬ v 109 ∨ v 148
  c5320 : ¬ v 199 ∨ v 109 ∨ ¬ v 148
  c5321 : ¬ v 199 ∨ ¬ v 110 ∨ v 149
  c5322 : ¬ v 199 ∨ v 110 ∨ ¬ v 149
  c5324 : ¬ v 199 ∨ v 111 ∨ ¬ v 150
  c5325 : ¬ v 199 ∨ ¬ v 112 ∨ v 151
  c5326 : ¬ v 199 ∨ v 112 ∨ ¬ v 151
  c5327 : ¬ v 199 ∨ ¬ v 113 ∨ v 152
  c5328 : ¬ v 199 ∨ v 113 ∨ ¬ v 152
  c5329 : ¬ v 199 ∨ ¬ v 114 ∨ v 153
  c5330 : ¬ v 199 ∨ v 114 ∨ ¬ v 153
  c5331 : ¬ v 199 ∨ ¬ v 115 ∨ v 154
  c5332 : ¬ v 199 ∨ v 115 ∨ ¬ v 154
  c5333 : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 109 ∨ ¬ v 148
  c5334 : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 110 ∨ ¬ v 149
  c5336 : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 112 ∨ ¬ v 151
  c5337 : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 113 ∨ ¬ v 152
  c5338 : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 114 ∨ ¬ v 153
  c5339 : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 115 ∨ ¬ v 154
  c5340 : v 199 ∨ ¬ v 109 ∨ ¬ v 148 ∨ ¬ v 110 ∨ ¬ v 149
  c5343 : v 199 ∨ ¬ v 109 ∨ ¬ v 148 ∨ ¬ v 113 ∨ ¬ v 152
  c5345 : v 199 ∨ ¬ v 109 ∨ ¬ v 148 ∨ ¬ v 115 ∨ ¬ v 154
  c5347 : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 112 ∨ ¬ v 151
  c5348 : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 113 ∨ ¬ v 152
  c5349 : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 114 ∨ ¬ v 153
  c5350 : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 115 ∨ ¬ v 154
  c5352 : v 199 ∨ ¬ v 111 ∨ ¬ v 150 ∨ ¬ v 113 ∨ ¬ v 152
  c5354 : v 199 ∨ ¬ v 111 ∨ ¬ v 150 ∨ ¬ v 115 ∨ ¬ v 154
  c5355 : v 199 ∨ ¬ v 112 ∨ ¬ v 151 ∨ ¬ v 113 ∨ ¬ v 152
  c5356 : v 199 ∨ ¬ v 112 ∨ ¬ v 151 ∨ ¬ v 114 ∨ ¬ v 153
  c5357 : v 199 ∨ ¬ v 112 ∨ ¬ v 151 ∨ ¬ v 115 ∨ ¬ v 154
  c5358 : v 199 ∨ ¬ v 113 ∨ ¬ v 152 ∨ ¬ v 114 ∨ ¬ v 153
  c5359 : v 199 ∨ ¬ v 113 ∨ ¬ v 152 ∨ ¬ v 115 ∨ ¬ v 154
  c5360 : v 199 ∨ ¬ v 114 ∨ ¬ v 153 ∨ ¬ v 115 ∨ ¬ v 154
  c5361 : ¬ v 200 ∨ ¬ v 108 ∨ v 160
  c5362 : ¬ v 200 ∨ v 108 ∨ ¬ v 160
  c5363 : ¬ v 200 ∨ ¬ v 109 ∨ v 161
  c5364 : ¬ v 200 ∨ v 109 ∨ ¬ v 161
  c5365 : ¬ v 200 ∨ ¬ v 110 ∨ v 162
  c5366 : ¬ v 200 ∨ v 110 ∨ ¬ v 162
  c5368 : ¬ v 200 ∨ v 111 ∨ ¬ v 163
  c5369 : ¬ v 200 ∨ ¬ v 112 ∨ v 164
  c5370 : ¬ v 200 ∨ v 112 ∨ ¬ v 164
  c5371 : ¬ v 200 ∨ ¬ v 113 ∨ v 165
  c5372 : ¬ v 200 ∨ v 113 ∨ ¬ v 165
  c5373 : ¬ v 200 ∨ ¬ v 114 ∨ v 166
  c5374 : ¬ v 200 ∨ v 114 ∨ ¬ v 166
  c5375 : ¬ v 200 ∨ ¬ v 115 ∨ v 167
  c5376 : ¬ v 200 ∨ v 115 ∨ ¬ v 167
  c5378 : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 110 ∨ ¬ v 162
  c5380 : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 112 ∨ ¬ v 164
  c5381 : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 113 ∨ ¬ v 165
  c5382 : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 114 ∨ ¬ v 166
  c5383 : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 115 ∨ ¬ v 167
  c5384 : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 110 ∨ ¬ v 162
  c5386 : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 112 ∨ ¬ v 164
  c5387 : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 113 ∨ ¬ v 165
  c5388 : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 114 ∨ ¬ v 166
  c5390 : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 111 ∨ ¬ v 163
  c5391 : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 112 ∨ ¬ v 164
  c5392 : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 113 ∨ ¬ v 165
  c5393 : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 114 ∨ ¬ v 166
  c5394 : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 115 ∨ ¬ v 167
  c5397 : v 200 ∨ ¬ v 111 ∨ ¬ v 163 ∨ ¬ v 114 ∨ ¬ v 166
  c5399 : v 200 ∨ ¬ v 112 ∨ ¬ v 164 ∨ ¬ v 113 ∨ ¬ v 165
  c5400 : v 200 ∨ ¬ v 112 ∨ ¬ v 164 ∨ ¬ v 114 ∨ ¬ v 166

structure Input43 (v : Nat → Prop) : Prop where
  c5402 : v 200 ∨ ¬ v 113 ∨ ¬ v 165 ∨ ¬ v 114 ∨ ¬ v 166
  c5403 : v 200 ∨ ¬ v 113 ∨ ¬ v 165 ∨ ¬ v 115 ∨ ¬ v 167
  c5404 : v 200 ∨ ¬ v 114 ∨ ¬ v 166 ∨ ¬ v 115 ∨ ¬ v 167
  c5405 : ¬ v 201 ∨ ¬ v 121 ∨ v 134
  c5406 : ¬ v 201 ∨ v 121 ∨ ¬ v 134
  c5407 : ¬ v 201 ∨ ¬ v 122 ∨ v 135
  c5408 : ¬ v 201 ∨ v 122 ∨ ¬ v 135
  c5409 : ¬ v 201 ∨ ¬ v 123 ∨ v 136
  c5410 : ¬ v 201 ∨ v 123 ∨ ¬ v 136
  c5411 : ¬ v 201 ∨ ¬ v 124 ∨ v 137
  c5412 : ¬ v 201 ∨ v 124 ∨ ¬ v 137
  c5413 : ¬ v 201 ∨ ¬ v 125 ∨ v 138
  c5414 : ¬ v 201 ∨ v 125 ∨ ¬ v 138
  c5415 : ¬ v 201 ∨ ¬ v 126 ∨ v 139
  c5417 : ¬ v 201 ∨ ¬ v 127 ∨ v 140
  c5418 : ¬ v 201 ∨ v 127 ∨ ¬ v 140
  c5419 : ¬ v 201 ∨ ¬ v 128 ∨ v 141
  c5420 : ¬ v 201 ∨ v 128 ∨ ¬ v 141
  c5421 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 122 ∨ ¬ v 135
  c5422 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 123 ∨ ¬ v 136
  c5423 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 124 ∨ ¬ v 137
  c5424 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 125 ∨ ¬ v 138
  c5425 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 126 ∨ ¬ v 139
  c5426 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 127 ∨ ¬ v 140
  c5427 : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 128 ∨ ¬ v 141
  c5428 : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 123 ∨ ¬ v 136
  c5429 : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 124 ∨ ¬ v 137
  c5432 : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 127 ∨ ¬ v 140
  c5433 : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 128 ∨ ¬ v 141
  c5434 : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 124 ∨ ¬ v 137
  c5435 : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 125 ∨ ¬ v 138
  c5436 : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 126 ∨ ¬ v 139
  c5437 : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 127 ∨ ¬ v 140
  c5438 : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 128 ∨ ¬ v 141
  c5441 : v 201 ∨ ¬ v 124 ∨ ¬ v 137 ∨ ¬ v 127 ∨ ¬ v 140
  c5442 : v 201 ∨ ¬ v 124 ∨ ¬ v 137 ∨ ¬ v 128 ∨ ¬ v 141
  c5445 : v 201 ∨ ¬ v 125 ∨ ¬ v 138 ∨ ¬ v 128 ∨ ¬ v 141
  c5446 : v 201 ∨ ¬ v 126 ∨ ¬ v 139 ∨ ¬ v 127 ∨ ¬ v 140
  c5447 : v 201 ∨ ¬ v 126 ∨ ¬ v 139 ∨ ¬ v 128 ∨ ¬ v 141
  c5448 : v 201 ∨ ¬ v 127 ∨ ¬ v 140 ∨ ¬ v 128 ∨ ¬ v 141
  c5449 : ¬ v 202 ∨ ¬ v 121 ∨ v 147
  c5450 : ¬ v 202 ∨ v 121 ∨ ¬ v 147
  c5451 : ¬ v 202 ∨ ¬ v 122 ∨ v 148
  c5452 : ¬ v 202 ∨ v 122 ∨ ¬ v 148
  c5453 : ¬ v 202 ∨ ¬ v 123 ∨ v 149
  c5454 : ¬ v 202 ∨ v 123 ∨ ¬ v 149
  c5455 : ¬ v 202 ∨ ¬ v 124 ∨ v 150
  c5456 : ¬ v 202 ∨ v 124 ∨ ¬ v 150
  c5457 : ¬ v 202 ∨ ¬ v 125 ∨ v 151
  c5458 : ¬ v 202 ∨ v 125 ∨ ¬ v 151
  c5459 : ¬ v 202 ∨ ¬ v 126 ∨ v 152
  c5460 : ¬ v 202 ∨ v 126 ∨ ¬ v 152
  c5461 : ¬ v 202 ∨ ¬ v 127 ∨ v 153
  c5462 : ¬ v 202 ∨ v 127 ∨ ¬ v 153
  c5463 : ¬ v 202 ∨ ¬ v 128 ∨ v 154
  c5464 : ¬ v 202 ∨ v 128 ∨ ¬ v 154
  c5465 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 122 ∨ ¬ v 148
  c5466 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 123 ∨ ¬ v 149
  c5467 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 124 ∨ ¬ v 150
  c5468 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 125 ∨ ¬ v 151
  c5469 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 126 ∨ ¬ v 152
  c5470 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 127 ∨ ¬ v 153
  c5471 : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 128 ∨ ¬ v 154
  c5472 : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 123 ∨ ¬ v 149
  c5473 : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 124 ∨ ¬ v 150
  c5475 : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 126 ∨ ¬ v 152
  c5476 : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 127 ∨ ¬ v 153
  c5477 : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 128 ∨ ¬ v 154
  c5478 : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 124 ∨ ¬ v 150
  c5480 : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 126 ∨ ¬ v 152
  c5481 : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 127 ∨ ¬ v 153
  c5482 : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 128 ∨ ¬ v 154
  c5484 : v 202 ∨ ¬ v 124 ∨ ¬ v 150 ∨ ¬ v 126 ∨ ¬ v 152
  c5485 : v 202 ∨ ¬ v 124 ∨ ¬ v 150 ∨ ¬ v 127 ∨ ¬ v 153
  c5486 : v 202 ∨ ¬ v 124 ∨ ¬ v 150 ∨ ¬ v 128 ∨ ¬ v 154
  c5487 : v 202 ∨ ¬ v 125 ∨ ¬ v 151 ∨ ¬ v 126 ∨ ¬ v 152
  c5489 : v 202 ∨ ¬ v 125 ∨ ¬ v 151 ∨ ¬ v 128 ∨ ¬ v 154
  c5490 : v 202 ∨ ¬ v 126 ∨ ¬ v 152 ∨ ¬ v 127 ∨ ¬ v 153
  c5491 : v 202 ∨ ¬ v 126 ∨ ¬ v 152 ∨ ¬ v 128 ∨ ¬ v 154
  c5492 : v 202 ∨ ¬ v 127 ∨ ¬ v 153 ∨ ¬ v 128 ∨ ¬ v 154

structure Input44 (v : Nat → Prop) : Prop where
  c5493 : ¬ v 203 ∨ ¬ v 121 ∨ v 160
  c5494 : ¬ v 203 ∨ v 121 ∨ ¬ v 160
  c5495 : ¬ v 203 ∨ ¬ v 122 ∨ v 161
  c5496 : ¬ v 203 ∨ v 122 ∨ ¬ v 161
  c5497 : ¬ v 203 ∨ ¬ v 123 ∨ v 162
  c5498 : ¬ v 203 ∨ v 123 ∨ ¬ v 162
  c5499 : ¬ v 203 ∨ ¬ v 124 ∨ v 163
  c5500 : ¬ v 203 ∨ v 124 ∨ ¬ v 163
  c5502 : ¬ v 203 ∨ v 125 ∨ ¬ v 164
  c5504 : ¬ v 203 ∨ v 126 ∨ ¬ v 165
  c5505 : ¬ v 203 ∨ ¬ v 127 ∨ v 166
  c5506 : ¬ v 203 ∨ v 127 ∨ ¬ v 166
  c5507 : ¬ v 203 ∨ ¬ v 128 ∨ v 167
  c5509 : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 122 ∨ ¬ v 161
  c5510 : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 123 ∨ ¬ v 162
  c5511 : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 124 ∨ ¬ v 163
  c5513 : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 126 ∨ ¬ v 165
  c5514 : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 127 ∨ ¬ v 166
  c5516 : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 123 ∨ ¬ v 162
  c5517 : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 124 ∨ ¬ v 163
  c5518 : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 125 ∨ ¬ v 164
  c5519 : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 126 ∨ ¬ v 165
  c5520 : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 127 ∨ ¬ v 166
  c5521 : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 128 ∨ ¬ v 167
  c5522 : v 203 ∨ ¬ v 123 ∨ ¬ v 162 ∨ ¬ v 124 ∨ ¬ v 163
  c5524 : v 203 ∨ ¬ v 123 ∨ ¬ v 162 ∨ ¬ v 126 ∨ ¬ v 165
  c5525 : v 203 ∨ ¬ v 123 ∨ ¬ v 162 ∨ ¬ v 127 ∨ ¬ v 166
  c5527 : v 203 ∨ ¬ v 124 ∨ ¬ v 163 ∨ ¬ v 125 ∨ ¬ v 164
  c5528 : v 203 ∨ ¬ v 124 ∨ ¬ v 163 ∨ ¬ v 126 ∨ ¬ v 165
  c5529 : v 203 ∨ ¬ v 124 ∨ ¬ v 163 ∨ ¬ v 127 ∨ ¬ v 166
  c5531 : v 203 ∨ ¬ v 125 ∨ ¬ v 164 ∨ ¬ v 126 ∨ ¬ v 165
  c5534 : v 203 ∨ ¬ v 126 ∨ ¬ v 165 ∨ ¬ v 127 ∨ ¬ v 166
  c5535 : v 203 ∨ ¬ v 126 ∨ ¬ v 165 ∨ ¬ v 128 ∨ ¬ v 167
  c5536 : v 203 ∨ ¬ v 127 ∨ ¬ v 166 ∨ ¬ v 128 ∨ ¬ v 167
  c5537 : ¬ v 204 ∨ ¬ v 134 ∨ v 147
  c5538 : ¬ v 204 ∨ v 134 ∨ ¬ v 147
  c5539 : ¬ v 204 ∨ ¬ v 135 ∨ v 148
  c5540 : ¬ v 204 ∨ v 135 ∨ ¬ v 148
  c5541 : ¬ v 204 ∨ ¬ v 136 ∨ v 149
  c5542 : ¬ v 204 ∨ v 136 ∨ ¬ v 149
  c5543 : ¬ v 204 ∨ ¬ v 137 ∨ v 150
  c5544 : ¬ v 204 ∨ v 137 ∨ ¬ v 150
  c5545 : ¬ v 204 ∨ ¬ v 138 ∨ v 151
  c5546 : ¬ v 204 ∨ v 138 ∨ ¬ v 151
  c5547 : ¬ v 204 ∨ ¬ v 139 ∨ v 152
  c5548 : ¬ v 204 ∨ v 139 ∨ ¬ v 152
  c5549 : ¬ v 204 ∨ ¬ v 140 ∨ v 153
  c5550 : ¬ v 204 ∨ v 140 ∨ ¬ v 153
  c5551 : ¬ v 204 ∨ ¬ v 141 ∨ v 154
  c5552 : ¬ v 204 ∨ v 141 ∨ ¬ v 154
  c5553 : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 135 ∨ ¬ v 148
  c5554 : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 136 ∨ ¬ v 149
  c5555 : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 137 ∨ ¬ v 150
  c5556 : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 138 ∨ ¬ v 151
  c5557 : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 139 ∨ ¬ v 152
  c5559 : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 141 ∨ ¬ v 154
  c5560 : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 136 ∨ ¬ v 149
  c5561 : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 137 ∨ ¬ v 150
  c5562 : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 138 ∨ ¬ v 151
  c5564 : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 140 ∨ ¬ v 153
  c5565 : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 141 ∨ ¬ v 154
  c5566 : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 137 ∨ ¬ v 150
  c5567 : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 138 ∨ ¬ v 151
  c5568 : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 139 ∨ ¬ v 152
  c5569 : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 140 ∨ ¬ v 153
  c5570 : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 141 ∨ ¬ v 154
  c5571 : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 138 ∨ ¬ v 151
  c5572 : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 139 ∨ ¬ v 152
  c5573 : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 140 ∨ ¬ v 153
  c5574 : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 141 ∨ ¬ v 154
  c5575 : v 204 ∨ ¬ v 138 ∨ ¬ v 151 ∨ ¬ v 139 ∨ ¬ v 152
  c5576 : v 204 ∨ ¬ v 138 ∨ ¬ v 151 ∨ ¬ v 140 ∨ ¬ v 153
  c5577 : v 204 ∨ ¬ v 138 ∨ ¬ v 151 ∨ ¬ v 141 ∨ ¬ v 154
  c5578 : v 204 ∨ ¬ v 139 ∨ ¬ v 152 ∨ ¬ v 140 ∨ ¬ v 153
  c5579 : v 204 ∨ ¬ v 139 ∨ ¬ v 152 ∨ ¬ v 141 ∨ ¬ v 154
  c5580 : v 204 ∨ ¬ v 140 ∨ ¬ v 153 ∨ ¬ v 141 ∨ ¬ v 154
  c5581 : ¬ v 205 ∨ ¬ v 134 ∨ v 160
  c5582 : ¬ v 205 ∨ v 134 ∨ ¬ v 160
  c5583 : ¬ v 205 ∨ ¬ v 135 ∨ v 161
  c5584 : ¬ v 205 ∨ v 135 ∨ ¬ v 161

structure Input45 (v : Nat → Prop) : Prop where
  c5585 : ¬ v 205 ∨ ¬ v 136 ∨ v 162
  c5586 : ¬ v 205 ∨ v 136 ∨ ¬ v 162
  c5587 : ¬ v 205 ∨ ¬ v 137 ∨ v 163
  c5588 : ¬ v 205 ∨ v 137 ∨ ¬ v 163
  c5589 : ¬ v 205 ∨ ¬ v 138 ∨ v 164
  c5590 : ¬ v 205 ∨ v 138 ∨ ¬ v 164
  c5591 : ¬ v 205 ∨ ¬ v 139 ∨ v 165
  c5592 : ¬ v 205 ∨ v 139 ∨ ¬ v 165
  c5593 : ¬ v 205 ∨ ¬ v 140 ∨ v 166
  c5594 : ¬ v 205 ∨ v 140 ∨ ¬ v 166
  c5595 : ¬ v 205 ∨ ¬ v 141 ∨ v 167
  c5596 : ¬ v 205 ∨ v 141 ∨ ¬ v 167
  c5597 : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 135 ∨ ¬ v 161
  c5598 : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 136 ∨ ¬ v 162
  c5599 : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 137 ∨ ¬ v 163
  c5600 : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 138 ∨ ¬ v 164
  c5601 : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 139 ∨ ¬ v 165
  c5602 : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 140 ∨ ¬ v 166
  c5605 : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 137 ∨ ¬ v 163
  c5606 : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 138 ∨ ¬ v 164
  c5607 : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 139 ∨ ¬ v 165
  c5608 : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 140 ∨ ¬ v 166
  c5610 : v 205 ∨ ¬ v 136 ∨ ¬ v 162 ∨ ¬ v 137 ∨ ¬ v 163
  c5611 : v 205 ∨ ¬ v 136 ∨ ¬ v 162 ∨ ¬ v 138 ∨ ¬ v 164
  c5613 : v 205 ∨ ¬ v 136 ∨ ¬ v 162 ∨ ¬ v 140 ∨ ¬ v 166
  c5615 : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 138 ∨ ¬ v 164
  c5616 : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 139 ∨ ¬ v 165
  c5617 : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 140 ∨ ¬ v 166
  c5618 : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 141 ∨ ¬ v 167
  c5619 : v 205 ∨ ¬ v 138 ∨ ¬ v 164 ∨ ¬ v 139 ∨ ¬ v 165
  c5620 : v 205 ∨ ¬ v 138 ∨ ¬ v 164 ∨ ¬ v 140 ∨ ¬ v 166
  c5622 : v 205 ∨ ¬ v 139 ∨ ¬ v 165 ∨ ¬ v 140 ∨ ¬ v 166
  c5624 : v 205 ∨ ¬ v 140 ∨ ¬ v 166 ∨ ¬ v 141 ∨ ¬ v 167
  c5625 : ¬ v 206 ∨ ¬ v 147 ∨ v 160
  c5626 : ¬ v 206 ∨ v 147 ∨ ¬ v 160
  c5627 : ¬ v 206 ∨ ¬ v 148 ∨ v 161
  c5628 : ¬ v 206 ∨ v 148 ∨ ¬ v 161
  c5629 : ¬ v 206 ∨ ¬ v 149 ∨ v 162
  c5630 : ¬ v 206 ∨ v 149 ∨ ¬ v 162
  c5631 : ¬ v 206 ∨ ¬ v 150 ∨ v 163
  c5632 : ¬ v 206 ∨ v 150 ∨ ¬ v 163
  c5633 : ¬ v 206 ∨ ¬ v 151 ∨ v 164
  c5634 : ¬ v 206 ∨ v 151 ∨ ¬ v 164
  c5635 : ¬ v 206 ∨ ¬ v 152 ∨ v 165
  c5636 : ¬ v 206 ∨ v 152 ∨ ¬ v 165
  c5637 : ¬ v 206 ∨ ¬ v 153 ∨ v 166
  c5638 : ¬ v 206 ∨ v 153 ∨ ¬ v 166
  c5639 : ¬ v 206 ∨ ¬ v 154 ∨ v 167
  c5640 : ¬ v 206 ∨ v 154 ∨ ¬ v 167
  c5641 : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 148 ∨ ¬ v 161
  c5642 : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 149 ∨ ¬ v 162
  c5643 : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 150 ∨ ¬ v 163
  c5644 : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 151 ∨ ¬ v 164
  c5645 : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 152 ∨ ¬ v 165
  c5648 : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 149 ∨ ¬ v 162
  c5649 : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 150 ∨ ¬ v 163
  c5650 : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 151 ∨ ¬ v 164
  c5651 : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 152 ∨ ¬ v 165
  c5653 : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 154 ∨ ¬ v 167
  c5654 : v 206 ∨ ¬ v 149 ∨ ¬ v 162 ∨ ¬ v 150 ∨ ¬ v 163
  c5655 : v 206 ∨ ¬ v 149 ∨ ¬ v 162 ∨ ¬ v 151 ∨ ¬ v 164
  c5656 : v 206 ∨ ¬ v 149 ∨ ¬ v 162 ∨ ¬ v 152 ∨ ¬ v 165
  c5659 : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 151 ∨ ¬ v 164
  c5660 : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 152 ∨ ¬ v 165
  c5661 : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 153 ∨ ¬ v 166
  c5662 : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 154 ∨ ¬ v 167
  c5663 : v 206 ∨ ¬ v 151 ∨ ¬ v 164 ∨ ¬ v 152 ∨ ¬ v 165
  c5664 : v 206 ∨ ¬ v 151 ∨ ¬ v 164 ∨ ¬ v 153 ∨ ¬ v 166
  c5665 : v 206 ∨ ¬ v 151 ∨ ¬ v 164 ∨ ¬ v 154 ∨ ¬ v 167
  c5666 : v 206 ∨ ¬ v 152 ∨ ¬ v 165 ∨ ¬ v 153 ∨ ¬ v 166
  c5667 : v 206 ∨ ¬ v 152 ∨ ¬ v 165 ∨ ¬ v 154 ∨ ¬ v 167
  c5669 : v 5
  c5670 : v 2
  c5671 : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 20 ∨ ¬ v 27
  c5672 : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 21 ∨ ¬ v 27
  c5673 : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 21 ∨ ¬ v 28
  c5674 : ¬ v 75 ∨ ¬ v 91
  c5675 : ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 20 ∨ ¬ v 26
  c5676 : ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 21 ∨ ¬ v 26
  c5677 : ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 21 ∨ ¬ v 28

structure Input46 (v : Nat → Prop) : Prop where
  c5678 : ¬ v 76 ∨ ¬ v 91
  c5679 : ¬ v 76 ∨ ¬ v 92
  c5680 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 19 ∨ ¬ v 26
  c5681 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 21 ∨ ¬ v 26
  c5682 : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 21 ∨ ¬ v 27
  c5683 : ¬ v 77 ∨ ¬ v 91
  c5684 : ¬ v 77 ∨ ¬ v 92
  c5685 : ¬ v 77 ∨ ¬ v 93
  c5686 : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 19 ∨ ¬ v 26
  c5687 : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 26
  c5688 : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 27
  c5692 : ¬ v 92 ∨ ¬ v 104
  c5693 : ¬ v 92 ∨ ¬ v 105 ∨ ¬ v 28 ∨ ¬ v 34
  c5694 : ¬ v 92 ∨ ¬ v 105 ∨ ¬ v 29 ∨ ¬ v 34
  c5695 : ¬ v 92 ∨ ¬ v 105 ∨ ¬ v 29 ∨ ¬ v 36
  c5696 : ¬ v 93 ∨ ¬ v 104
  c5697 : ¬ v 93 ∨ ¬ v 105
  c5698 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 27 ∨ ¬ v 34
  c5699 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 29 ∨ ¬ v 34
  c5700 : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 29 ∨ ¬ v 35
  c5701 : ¬ v 94 ∨ ¬ v 104
  c5702 : ¬ v 94 ∨ ¬ v 105
  c5703 : ¬ v 94 ∨ ¬ v 106
  c5704 : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 27 ∨ ¬ v 34
  c5705 : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 28 ∨ ¬ v 34
  c5706 : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 28 ∨ ¬ v 35
  c5707 : ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 44 ∨ ¬ v 51
  c5708 : ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 45 ∨ ¬ v 51
  c5709 : ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 45 ∨ ¬ v 52
  c5710 : ¬ v 118 ∨ ¬ v 130
  c5711 : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 44 ∨ ¬ v 50
  c5712 : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 45 ∨ ¬ v 50
  c5713 : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 45 ∨ ¬ v 52
  c5714 : ¬ v 119 ∨ ¬ v 130
  c5715 : ¬ v 119 ∨ ¬ v 131
  c5716 : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 43 ∨ ¬ v 50
  c5717 : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 45 ∨ ¬ v 50
  c5718 : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 45 ∨ ¬ v 51
  c5719 : ¬ v 120 ∨ ¬ v 130
  c5720 : ¬ v 120 ∨ ¬ v 131
  c5721 : ¬ v 120 ∨ ¬ v 132
  c5728 : ¬ v 131 ∨ ¬ v 143
  c5729 : ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 52 ∨ ¬ v 58
  c5730 : ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 53 ∨ ¬ v 58
  c5731 : ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 53 ∨ ¬ v 60
  c5732 : ¬ v 132 ∨ ¬ v 143
  c5733 : ¬ v 132 ∨ ¬ v 144
  c5734 : ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 51 ∨ ¬ v 58
  c5735 : ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 53 ∨ ¬ v 58
  c5736 : ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 53 ∨ ¬ v 59
  c5737 : ¬ v 133 ∨ ¬ v 143
  c5738 : ¬ v 133 ∨ ¬ v 144
  c5739 : ¬ v 133 ∨ ¬ v 145
  c5740 : ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 51 ∨ ¬ v 58
  c5741 : ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 52 ∨ ¬ v 58
  c5742 : ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 52 ∨ ¬ v 59
  c5746 : ¬ v 144 ∨ ¬ v 156
  c5747 : ¬ v 144 ∨ ¬ v 157 ∨ ¬ v 60 ∨ ¬ v 66
  c5748 : ¬ v 144 ∨ ¬ v 157 ∨ ¬ v 61 ∨ ¬ v 66
  c5749 : ¬ v 144 ∨ ¬ v 157 ∨ ¬ v 61 ∨ ¬ v 68
  c5750 : ¬ v 145 ∨ ¬ v 156
  c5751 : ¬ v 145 ∨ ¬ v 157
  c5752 : ¬ v 145 ∨ ¬ v 158 ∨ ¬ v 59 ∨ ¬ v 66
  c5753 : ¬ v 145 ∨ ¬ v 158 ∨ ¬ v 61 ∨ ¬ v 66
  c5754 : ¬ v 145 ∨ ¬ v 158 ∨ ¬ v 61 ∨ ¬ v 67
  c5755 : ¬ v 146 ∨ ¬ v 156
  c5756 : ¬ v 146 ∨ ¬ v 157
  c5757 : ¬ v 146 ∨ ¬ v 158
  c5758 : ¬ v 146 ∨ ¬ v 159 ∨ ¬ v 59 ∨ ¬ v 66
  c5759 : ¬ v 146 ∨ ¬ v 159 ∨ ¬ v 60 ∨ ¬ v 66
  c5760 : ¬ v 146 ∨ ¬ v 159 ∨ ¬ v 60 ∨ ¬ v 67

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
theorem i13 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ v 1 := h.g0.c13
theorem i17 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 := h.g0.c17
theorem i18 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 := h.g0.c18
theorem i19 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 14 := h.g0.c19
theorem i20 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 15 := h.g0.c20
theorem i21 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 16 := h.g0.c21
theorem i22 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 := h.g0.c22
theorem i23 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c23
theorem i24 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 15 := h.g0.c24
theorem i25 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 16 := h.g0.c25
theorem i26 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c26
theorem i27 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c27
theorem i28 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c28
theorem i29 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c29
theorem i30 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c30
theorem i31 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c31
theorem i32 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 := h.g0.c32
theorem i33 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c33
theorem i34 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15 := h.g0.c34
theorem i35 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 16 := h.g0.c35
theorem i36 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c36
theorem i37 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c37
theorem i38 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c38
theorem i39 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c39
theorem i40 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c40
theorem i42 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c42
theorem i43 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c43
theorem i44 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c44
theorem i45 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c45
theorem i46 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c46
theorem i48 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c48
theorem i49 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c49
theorem i50 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c50
theorem i51 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c51
theorem i52 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 := h.g0.c52
theorem i53 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c53
theorem i54 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15 := h.g0.c54
theorem i55 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 16 := h.g0.c55
theorem i56 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c56
theorem i57 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c57
theorem i58 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c58
theorem i59 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c59
theorem i60 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c60
theorem i61 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 11 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c61
theorem i62 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c62
theorem i63 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c63
theorem i64 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c64
theorem i65 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c65
theorem i66 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c66
theorem i67 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c67
theorem i68 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c68
theorem i69 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c69
theorem i70 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c70
theorem i71 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c71
theorem i72 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c72
theorem i73 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c73
theorem i74 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 16 := h.g0.c74
theorem i75 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c75
theorem i76 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c76
theorem i77 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c77
theorem i78 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c78
theorem i79 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c79
theorem i80 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c80
theorem i81 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c81
theorem i82 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c82
theorem i83 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 16 := h.g0.c83
theorem i84 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c84
theorem i85 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c85
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 16 := h.g0.c86
theorem i91 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 18 ∨ v 10 := h.g0.c91
theorem i95 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 10 ∨ v 22 ∨ v 23 := h.g0.c95
theorem i96 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 10 ∨ v 22 ∨ ¬ v 19 := h.g0.c96
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 26 ∨ v 11 := h.g0.c127
theorem i131 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 11 ∨ v 30 ∨ v 31 := h.g0.c131
theorem i132 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 11 ∨ v 30 ∨ ¬ v 27 := h.g0.c132
theorem i163 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 34 ∨ v 12 := h.g0.c163
theorem i167 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 12 ∨ v 38 ∨ v 39 := h.g0.c167
theorem i168 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 12 ∨ v 38 ∨ ¬ v 35 := h.g0.c168
theorem i199 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 42 ∨ v 13 := h.g0.c199
theorem i203 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 13 ∨ v 46 ∨ v 47 := h.g0.c203
theorem i204 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 13 ∨ v 46 ∨ ¬ v 43 := h.g1.c204
theorem i235 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 50 ∨ v 14 := h.g1.c235
theorem i239 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 14 ∨ v 54 ∨ v 55 := h.g1.c239
theorem i240 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 14 ∨ v 54 ∨ ¬ v 51 := h.g1.c240
theorem i271 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 58 ∨ v 15 := h.g1.c271
theorem i275 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 15 ∨ v 62 ∨ v 63 := h.g1.c275
theorem i276 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 15 ∨ v 62 ∨ ¬ v 59 := h.g1.c276
theorem i307 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 66 ∨ v 16 := h.g1.c307
theorem i311 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 16 ∨ v 70 ∨ v 71 := h.g1.c311
theorem i312 (v : Nat → Prop) (h : Inputs v) : ¬ v 1 ∨ ¬ v 2 ∨ v 16 ∨ v 70 ∨ ¬ v 67 := h.g1.c312
theorem i343 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 21 := h.g1.c343
theorem i344 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 20 := h.g1.c344
theorem i345 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 21 := h.g1.c345
theorem i346 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 := h.g1.c346
theorem i347 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 21 := h.g1.c347
theorem i348 (v : Nat → Prop) (h : Inputs v) : v 74 ∨ v 75 ∨ v 76 ∨ v 77 := h.g1.c348
theorem i349 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 75 := h.g1.c349
theorem i350 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 76 := h.g1.c350
theorem i351 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 77 := h.g1.c351
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 76 := h.g1.c352
theorem i353 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 77 := h.g1.c353
theorem i354 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 77 := h.g1.c354
theorem i355 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ v 18 := h.g1.c355
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ v 19 := h.g1.c356
theorem i357 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ v 20 := h.g1.c357
theorem i358 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ v 21 := h.g1.c358
theorem i359 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 81 := h.g1.c359
theorem i360 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 82 := h.g1.c360
theorem i361 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 83 := h.g1.c361
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 84 := h.g1.c362
theorem i364 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 82 := h.g1.c364
theorem i365 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 83 := h.g1.c365
theorem i366 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 84 := h.g1.c366
theorem i368 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 83 := h.g1.c368
theorem i369 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 84 := h.g1.c369
theorem i370 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 85 := h.g1.c370
theorem i371 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c371
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 83 ∨ ¬ v 85 := h.g1.c372
theorem i373 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 79 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c373
theorem i374 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 := h.g1.c374
theorem i375 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 83 := h.g1.c375
theorem i376 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 84 := h.g1.c376
theorem i377 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 85 := h.g1.c377
theorem i378 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 83 := h.g1.c378
theorem i379 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 84 := h.g1.c379
theorem i380 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 85 := h.g1.c380
theorem i381 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c381
theorem i382 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 85 := h.g1.c382
theorem i383 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 80 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c383
theorem i384 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 83 := h.g1.c384
theorem i385 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84 := h.g1.c385
theorem i386 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 85 := h.g1.c386
theorem i387 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c387
theorem i388 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 85 := h.g1.c388
theorem i389 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c389
theorem i390 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c390
theorem i391 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 85 := h.g1.c391
theorem i392 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c392
theorem i393 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c393
theorem i396 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 84 := h.g1.c396
theorem i401 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c401
theorem i403 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 80 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c403
theorem i405 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84 := h.g1.c405
theorem i407 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c407
theorem i409 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c409
theorem i410 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c410
theorem i411 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 85 := h.g1.c411
theorem i412 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c412
theorem i413 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c413
theorem i414 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 83 := h.g1.c414
theorem i415 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84 := h.g1.c415
theorem i416 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 85 := h.g1.c416
theorem i417 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c417
theorem i418 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 85 := h.g1.c418
theorem i419 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 81 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c419
theorem i420 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c420
theorem i422 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c422
theorem i423 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c423
theorem i424 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84 := h.g1.c424
theorem i426 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 82 ∨ ¬ v 84 ∨ ¬ v 85 := h.g1.c426
theorem i427 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85 := h.g2.c427
theorem i428 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 83 ∨ ¬ v 84 ∨ ¬ v 85 := h.g2.c428
theorem i429 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 19 ∨ v 20 ∨ v 21 := h.g2.c429
theorem i430 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 18 ∨ v 20 ∨ v 21 := h.g2.c430
theorem i431 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 18 ∨ v 19 ∨ v 21 := h.g2.c431
theorem i432 (v : Nat → Prop) (h : Inputs v) : v 86 ∨ v 18 ∨ v 19 ∨ v 20 := h.g2.c432
theorem i433 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 1 ∨ v 78 := h.g2.c433
theorem i434 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 2 ∨ v 78 := h.g2.c434
theorem i440 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 78 ∨ ¬ v 1 ∨ ¬ v 2 := h.g2.c440
theorem i443 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 1 ∨ v 89 := h.g2.c443
theorem i447 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 78 ∨ ¬ v 1 ∨ v 90 := h.g2.c447
theorem i451 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 78 ∨ ¬ v 2 ∨ v 89 := h.g2.c451
theorem i455 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 78 ∨ ¬ v 2 ∨ v 90 := h.g2.c455
theorem i457 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 78 ∨ v 89 ∨ v 90 := h.g2.c457
theorem i462 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 78 ∨ ¬ v 1 := h.g2.c462
theorem i465 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 78 ∨ v 89 := h.g2.c465
theorem i467 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 78 ∨ v 90 := h.g2.c467
theorem i469 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 26 ∨ v 80 := h.g2.c469
theorem i470 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 27 ∨ v 80 := h.g2.c470
theorem i471 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 28 ∨ v 80 := h.g2.c471
theorem i472 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 29 ∨ v 80 := h.g2.c472
theorem i474 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 80 ∨ v 30 ∨ ¬ v 27 := h.g2.c474
theorem i475 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 80 ∨ ¬ v 26 ∨ v 31 := h.g2.c475
theorem i476 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 80 ∨ ¬ v 26 ∨ ¬ v 27 := h.g2.c476
theorem i477 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 80 ∨ v 30 ∨ v 32 := h.g2.c477
theorem i478 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 80 ∨ v 30 ∨ ¬ v 28 := h.g2.c478
theorem i481 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 80 ∨ v 30 ∨ v 33 := h.g2.c481
theorem i482 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 80 ∨ v 30 ∨ ¬ v 29 := h.g2.c482
theorem i485 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ v 31 ∨ v 32 := h.g2.c485
theorem i486 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ v 31 ∨ ¬ v 28 := h.g2.c486
theorem i487 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 27 ∨ v 32 := h.g2.c487
theorem i488 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 80 ∨ ¬ v 27 ∨ ¬ v 28 := h.g2.c488
theorem i489 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 80 ∨ v 31 ∨ v 33 := h.g2.c489
theorem i490 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 80 ∨ v 31 ∨ ¬ v 29 := h.g2.c490
theorem i494 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 80 ∨ v 32 ∨ ¬ v 29 := h.g2.c494
theorem i496 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 80 ∨ ¬ v 28 ∨ ¬ v 29 := h.g2.c496
theorem i497 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 80 ∨ v 30 := h.g2.c497
theorem i498 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 80 ∨ ¬ v 26 := h.g2.c498
theorem i499 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 80 ∨ v 31 := h.g2.c499
theorem i500 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 80 ∨ ¬ v 27 := h.g2.c500
theorem i501 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 80 ∨ v 32 := h.g2.c501
theorem i502 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 80 ∨ ¬ v 28 := h.g2.c502
theorem i504 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 80 ∨ ¬ v 29 := h.g2.c504
theorem i505 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 34 ∨ v 81 := h.g2.c505
theorem i506 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 35 ∨ v 81 := h.g2.c506
theorem i507 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 36 ∨ v 81 := h.g2.c507
theorem i508 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 37 ∨ v 81 := h.g2.c508
theorem i509 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 81 ∨ v 38 ∨ v 39 := h.g2.c509
theorem i510 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 81 ∨ v 38 ∨ ¬ v 35 := h.g2.c510
theorem i513 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 81 ∨ v 38 ∨ v 40 := h.g2.c513
theorem i514 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 81 ∨ v 38 ∨ ¬ v 36 := h.g2.c514
theorem i516 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 34 ∨ ¬ v 36 := h.g2.c516
theorem i517 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 81 ∨ v 38 ∨ v 41 := h.g2.c517
theorem i518 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 81 ∨ v 38 ∨ ¬ v 37 := h.g2.c518
theorem i521 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 81 ∨ v 39 ∨ v 40 := h.g2.c521
theorem i522 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 81 ∨ v 39 ∨ ¬ v 36 := h.g2.c522
theorem i523 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 81 ∨ ¬ v 35 ∨ v 40 := h.g2.c523
theorem i525 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 81 ∨ v 39 ∨ v 41 := h.g2.c525
theorem i526 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 81 ∨ v 39 ∨ ¬ v 37 := h.g2.c526
theorem i528 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 81 ∨ ¬ v 35 ∨ ¬ v 37 := h.g2.c528
theorem i529 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 81 ∨ v 40 ∨ v 41 := h.g2.c529
theorem i530 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 81 ∨ v 40 ∨ ¬ v 37 := h.g2.c530
theorem i533 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 81 ∨ v 38 := h.g2.c533
theorem i535 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 81 ∨ v 39 := h.g2.c535
theorem i536 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 81 ∨ ¬ v 35 := h.g2.c536
theorem i537 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 81 ∨ v 40 := h.g2.c537
theorem i538 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 81 ∨ ¬ v 36 := h.g2.c538
theorem i540 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 81 ∨ ¬ v 37 := h.g2.c540
theorem i541 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 42 ∨ v 82 := h.g2.c541
theorem i542 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 43 ∨ v 82 := h.g2.c542
theorem i543 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 44 ∨ v 82 := h.g2.c543
theorem i544 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 45 ∨ v 82 := h.g2.c544
theorem i545 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ v 46 ∨ v 47 := h.g2.c545
theorem i546 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ v 46 ∨ ¬ v 43 := h.g2.c546
theorem i547 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ ¬ v 42 ∨ v 47 := h.g2.c547
theorem i548 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 82 ∨ ¬ v 42 ∨ ¬ v 43 := h.g2.c548
theorem i549 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 82 ∨ v 46 ∨ v 48 := h.g2.c549
theorem i550 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 82 ∨ v 46 ∨ ¬ v 44 := h.g2.c550
theorem i551 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 82 ∨ ¬ v 42 ∨ v 48 := h.g2.c551
theorem i553 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 82 ∨ v 46 ∨ v 49 := h.g2.c553
theorem i554 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 82 ∨ v 46 ∨ ¬ v 45 := h.g3.c554
theorem i556 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 42 ∨ ¬ v 45 := h.g3.c556
theorem i557 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ v 47 ∨ v 48 := h.g3.c557
theorem i558 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ v 47 ∨ ¬ v 44 := h.g3.c558
theorem i559 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ ¬ v 43 ∨ v 48 := h.g3.c559
theorem i560 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 82 ∨ ¬ v 43 ∨ ¬ v 44 := h.g3.c560
theorem i561 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ v 47 ∨ v 49 := h.g3.c561
theorem i562 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ v 47 ∨ ¬ v 45 := h.g3.c562
theorem i563 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 43 ∨ v 49 := h.g3.c563
theorem i564 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 43 ∨ ¬ v 45 := h.g3.c564
theorem i565 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 82 ∨ v 48 ∨ v 49 := h.g3.c565
theorem i567 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 82 ∨ ¬ v 44 ∨ v 49 := h.g3.c567
theorem i569 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 82 ∨ v 46 := h.g3.c569
theorem i570 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 82 ∨ ¬ v 42 := h.g3.c570
theorem i571 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 82 ∨ v 47 := h.g3.c571
theorem i572 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 82 ∨ ¬ v 43 := h.g3.c572
theorem i573 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 82 ∨ v 48 := h.g3.c573
theorem i574 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 82 ∨ ¬ v 44 := h.g3.c574
theorem i575 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 82 ∨ v 49 := h.g3.c575
theorem i576 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 82 ∨ ¬ v 45 := h.g3.c576
theorem i577 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 50 ∨ v 83 := h.g3.c577
theorem i578 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 51 ∨ v 83 := h.g3.c578
theorem i579 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 52 ∨ v 83 := h.g3.c579
theorem i580 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 53 ∨ v 83 := h.g3.c580
theorem i581 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 83 ∨ v 54 ∨ v 55 := h.g3.c581
theorem i582 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 83 ∨ v 54 ∨ ¬ v 51 := h.g3.c582
theorem i583 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 83 ∨ ¬ v 50 ∨ v 55 := h.g3.c583
theorem i585 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 83 ∨ v 54 ∨ v 56 := h.g3.c585
theorem i586 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 83 ∨ v 54 ∨ ¬ v 52 := h.g3.c586
theorem i589 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 83 ∨ v 54 ∨ v 57 := h.g3.c589
theorem i590 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 83 ∨ v 54 ∨ ¬ v 53 := h.g3.c590
theorem i593 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ v 55 ∨ v 56 := h.g3.c593
theorem i594 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ v 55 ∨ ¬ v 52 := h.g3.c594
theorem i595 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ ¬ v 51 ∨ v 56 := h.g3.c595
theorem i596 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 83 ∨ ¬ v 51 ∨ ¬ v 52 := h.g3.c596
theorem i597 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ v 55 ∨ v 57 := h.g3.c597
theorem i598 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ v 55 ∨ ¬ v 53 := h.g3.c598
theorem i599 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ ¬ v 51 ∨ v 57 := h.g3.c599
theorem i600 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 83 ∨ ¬ v 51 ∨ ¬ v 53 := h.g3.c600
theorem i601 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 83 ∨ v 56 ∨ v 57 := h.g3.c601
theorem i602 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 83 ∨ v 56 ∨ ¬ v 53 := h.g3.c602
theorem i603 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 83 ∨ ¬ v 52 ∨ v 57 := h.g3.c603
theorem i605 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 83 ∨ v 54 := h.g3.c605
theorem i606 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 83 ∨ ¬ v 50 := h.g3.c606
theorem i607 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 83 ∨ v 55 := h.g3.c607
theorem i608 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 83 ∨ ¬ v 51 := h.g3.c608
theorem i609 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 83 ∨ v 56 := h.g3.c609
theorem i610 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 83 ∨ ¬ v 52 := h.g3.c610
theorem i611 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 83 ∨ v 57 := h.g3.c611
theorem i613 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 58 ∨ v 84 := h.g3.c613
theorem i614 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 59 ∨ v 84 := h.g3.c614
theorem i615 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 60 ∨ v 84 := h.g3.c615
theorem i617 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 84 ∨ v 62 ∨ v 63 := h.g3.c617
theorem i618 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 84 ∨ v 62 ∨ ¬ v 59 := h.g3.c618
theorem i619 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 84 ∨ ¬ v 58 ∨ v 63 := h.g3.c619
theorem i621 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 84 ∨ v 62 ∨ v 64 := h.g3.c621
theorem i622 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 84 ∨ v 62 ∨ ¬ v 60 := h.g3.c622
theorem i625 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 84 ∨ v 62 ∨ v 65 := h.g3.c625
theorem i626 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 84 ∨ v 62 ∨ ¬ v 61 := h.g3.c626
theorem i628 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 84 ∨ ¬ v 58 ∨ ¬ v 61 := h.g3.c628
theorem i629 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ v 63 ∨ v 64 := h.g3.c629
theorem i630 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ v 63 ∨ ¬ v 60 := h.g3.c630
theorem i631 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ ¬ v 59 ∨ v 64 := h.g3.c631
theorem i632 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 84 ∨ ¬ v 59 ∨ ¬ v 60 := h.g3.c632
theorem i633 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 84 ∨ v 63 ∨ v 65 := h.g3.c633
theorem i634 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 84 ∨ v 63 ∨ ¬ v 61 := h.g3.c634
theorem i638 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 84 ∨ v 64 ∨ ¬ v 61 := h.g3.c638
theorem i641 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 84 ∨ v 62 := h.g3.c641
theorem i642 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 84 ∨ ¬ v 58 := h.g3.c642
theorem i643 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 84 ∨ v 63 := h.g3.c643
theorem i644 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 84 ∨ ¬ v 59 := h.g3.c644
theorem i645 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 84 ∨ v 64 := h.g3.c645
theorem i646 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 84 ∨ ¬ v 60 := h.g3.c646
theorem i647 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 84 ∨ v 65 := h.g3.c647
theorem i648 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 84 ∨ ¬ v 61 := h.g3.c648
theorem i649 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 66 ∨ v 85 := h.g3.c649
theorem i650 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 67 ∨ v 85 := h.g3.c650
theorem i651 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 68 ∨ v 85 := h.g3.c651
theorem i652 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 69 ∨ v 85 := h.g3.c652
theorem i653 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 85 ∨ v 70 ∨ v 71 := h.g3.c653
theorem i654 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 19 ∨ v 85 ∨ v 70 ∨ ¬ v 67 := h.g4.c654
theorem i657 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 85 ∨ v 70 ∨ v 72 := h.g4.c657
theorem i658 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 85 ∨ v 70 ∨ ¬ v 68 := h.g4.c658
theorem i660 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ v 85 ∨ ¬ v 66 ∨ ¬ v 68 := h.g4.c660
theorem i661 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 85 ∨ v 70 ∨ v 73 := h.g4.c661
theorem i662 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 85 ∨ v 70 ∨ ¬ v 69 := h.g4.c662
theorem i664 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 21 ∨ v 85 ∨ ¬ v 66 ∨ ¬ v 69 := h.g4.c664
theorem i665 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ v 71 ∨ v 72 := h.g4.c665
theorem i666 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ v 71 ∨ ¬ v 68 := h.g4.c666
theorem i667 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ ¬ v 67 ∨ v 72 := h.g4.c667
theorem i668 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 20 ∨ v 85 ∨ ¬ v 67 ∨ ¬ v 68 := h.g4.c668
theorem i669 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 85 ∨ v 71 ∨ v 73 := h.g4.c669
theorem i670 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 85 ∨ v 71 ∨ ¬ v 69 := h.g4.c670
theorem i672 (v : Nat → Prop) (h : Inputs v) : ¬ v 19 ∨ ¬ v 21 ∨ v 85 ∨ ¬ v 67 ∨ ¬ v 69 := h.g4.c672
theorem i674 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 85 ∨ v 72 ∨ ¬ v 69 := h.g4.c674
theorem i675 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ v 85 ∨ ¬ v 68 ∨ v 73 := h.g4.c675
theorem i677 (v : Nat → Prop) (h : Inputs v) : v 19 ∨ v 20 ∨ v 21 ∨ v 85 ∨ v 70 := h.g4.c677
theorem i679 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 20 ∨ v 21 ∨ v 85 ∨ v 71 := h.g4.c679
theorem i681 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 85 ∨ v 72 := h.g4.c681
theorem i682 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 21 ∨ v 85 ∨ ¬ v 68 := h.g4.c682
theorem i683 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 19 ∨ v 20 ∨ v 85 ∨ v 73 := h.g4.c683
theorem i685 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 29 := h.g4.c685
theorem i686 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 28 := h.g4.c686
theorem i687 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 := h.g4.c687
theorem i688 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 29 := h.g4.c688
theorem i689 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ ¬ v 29 := h.g4.c689
theorem i690 (v : Nat → Prop) (h : Inputs v) : v 91 ∨ v 92 ∨ v 93 ∨ v 94 := h.g4.c690
theorem i691 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 92 := h.g4.c691
theorem i692 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 93 := h.g4.c692
theorem i693 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 := h.g4.c693
theorem i694 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 93 := h.g4.c694
theorem i695 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 94 := h.g4.c695
theorem i696 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 94 := h.g4.c696
theorem i697 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ v 26 := h.g4.c697
theorem i698 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ v 27 := h.g4.c698
theorem i699 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ v 28 := h.g4.c699
theorem i700 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ v 29 := h.g4.c700
theorem i702 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 99 := h.g4.c702
theorem i703 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 100 := h.g4.c703
theorem i704 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 101 := h.g4.c704
theorem i705 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 102 := h.g4.c705
theorem i706 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 := h.g4.c706
theorem i707 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 100 := h.g4.c707
theorem i708 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 101 := h.g4.c708
theorem i709 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 102 := h.g4.c709
theorem i710 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 100 := h.g4.c710
theorem i711 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 101 := h.g4.c711
theorem i712 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 102 := h.g4.c712
theorem i713 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 101 := h.g4.c713
theorem i714 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 102 := h.g4.c714
theorem i715 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 ∨ ¬ v 101 ∨ ¬ v 102 := h.g4.c715
theorem i716 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 := h.g4.c716
theorem i717 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100 := h.g4.c717
theorem i719 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 102 := h.g4.c719
theorem i720 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100 := h.g4.c720
theorem i721 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 101 := h.g4.c721
theorem i722 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 102 := h.g4.c722
theorem i723 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 101 := h.g4.c723
theorem i724 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 102 := h.g4.c724
theorem i726 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 := h.g4.c726
theorem i727 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101 := h.g4.c727
theorem i728 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 102 := h.g4.c728
theorem i729 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101 := h.g4.c729
theorem i730 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 102 := h.g4.c730
theorem i731 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 98 ∨ ¬ v 101 ∨ ¬ v 102 := h.g4.c731
theorem i732 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101 := h.g4.c732
theorem i733 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102 := h.g4.c733
theorem i734 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102 := h.g4.c734
theorem i735 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102 := h.g4.c735
theorem i737 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100 := h.g4.c737
theorem i738 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 101 := h.g4.c738
theorem i739 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 102 := h.g4.c739
theorem i740 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100 := h.g4.c740
theorem i741 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 101 := h.g4.c741
theorem i743 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 101 := h.g4.c743
theorem i744 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 102 := h.g4.c744
theorem i745 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 97 ∨ ¬ v 101 ∨ ¬ v 102 := h.g4.c745
theorem i746 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 := h.g4.c746
theorem i747 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101 := h.g4.c747
theorem i748 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 102 := h.g4.c748
theorem i749 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101 := h.g5.c749
theorem i750 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 102 := h.g5.c750
theorem i751 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 98 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c751
theorem i752 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101 := h.g5.c752
theorem i753 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102 := h.g5.c753
theorem i754 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c754
theorem i755 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c755
theorem i756 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 := h.g5.c756
theorem i757 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101 := h.g5.c757
theorem i758 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 102 := h.g5.c758
theorem i759 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101 := h.g5.c759
theorem i760 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 102 := h.g5.c760
theorem i761 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c761
theorem i762 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101 := h.g5.c762
theorem i763 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102 := h.g5.c763
theorem i764 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c764
theorem i765 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c765
theorem i766 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101 := h.g5.c766
theorem i767 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 102 := h.g5.c767
theorem i768 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 99 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c768
theorem i769 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c769
theorem i770 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 100 ∨ ¬ v 101 ∨ ¬ v 102 := h.g5.c770
theorem i771 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 27 ∨ v 28 ∨ v 29 := h.g5.c771
theorem i772 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 26 ∨ v 28 ∨ v 29 := h.g5.c772
theorem i773 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 26 ∨ v 27 ∨ v 29 := h.g5.c773
theorem i774 (v : Nat → Prop) (h : Inputs v) : v 103 ∨ v 26 ∨ v 27 ∨ v 28 := h.g5.c774
theorem i775 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 1 ∨ v 95 := h.g5.c775
theorem i776 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 2 ∨ v 95 := h.g5.c776
theorem i782 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 95 ∨ ¬ v 1 ∨ ¬ v 2 := h.g5.c782
theorem i785 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 95 ∨ ¬ v 1 ∨ v 89 := h.g5.c785
theorem i787 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 95 ∨ v 87 ∨ v 90 := h.g5.c787
theorem i789 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 95 ∨ ¬ v 1 ∨ v 90 := h.g5.c789
theorem i791 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 95 ∨ v 88 ∨ v 89 := h.g5.c791
theorem i793 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 95 ∨ ¬ v 2 ∨ v 89 := h.g5.c793
theorem i795 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 95 ∨ v 88 ∨ v 90 := h.g5.c795
theorem i797 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 95 ∨ ¬ v 2 ∨ v 90 := h.g5.c797
theorem i799 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 95 ∨ v 89 ∨ v 90 := h.g5.c799
theorem i804 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 95 ∨ ¬ v 1 := h.g5.c804
theorem i806 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 95 ∨ ¬ v 2 := h.g5.c806
theorem i807 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 95 ∨ v 89 := h.g5.c807
theorem i809 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 95 ∨ v 90 := h.g5.c809
theorem i811 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 18 ∨ v 96 := h.g5.c811
theorem i812 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 19 ∨ v 96 := h.g5.c812
theorem i813 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 20 ∨ v 96 := h.g5.c813
theorem i814 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 21 ∨ v 96 := h.g5.c814
theorem i817 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 96 ∨ ¬ v 18 ∨ v 23 := h.g5.c817
theorem i818 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 96 ∨ ¬ v 18 ∨ ¬ v 19 := h.g5.c818
theorem i821 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 96 ∨ ¬ v 18 ∨ v 24 := h.g5.c821
theorem i825 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 18 ∨ v 25 := h.g5.c825
theorem i827 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ v 23 ∨ v 24 := h.g5.c827
theorem i828 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ v 23 ∨ ¬ v 20 := h.g5.c828
theorem i829 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ ¬ v 19 ∨ v 24 := h.g5.c829
theorem i830 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 96 ∨ ¬ v 19 ∨ ¬ v 20 := h.g5.c830
theorem i831 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ v 23 ∨ v 25 := h.g5.c831
theorem i832 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ v 23 ∨ ¬ v 21 := h.g5.c832
theorem i833 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 19 ∨ v 25 := h.g5.c833
theorem i834 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 19 ∨ ¬ v 21 := h.g5.c834
theorem i835 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ v 24 ∨ v 25 := h.g5.c835
theorem i836 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ v 24 ∨ ¬ v 21 := h.g5.c836
theorem i837 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 20 ∨ v 25 := h.g5.c837
theorem i838 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 96 ∨ ¬ v 20 ∨ ¬ v 21 := h.g5.c838
theorem i839 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 96 ∨ v 22 := h.g5.c839
theorem i840 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 96 ∨ ¬ v 18 := h.g5.c840
theorem i841 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 96 ∨ v 23 := h.g5.c841
theorem i842 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 96 ∨ ¬ v 19 := h.g5.c842
theorem i843 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 96 ∨ v 24 := h.g5.c843
theorem i844 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 96 ∨ ¬ v 20 := h.g5.c844
theorem i845 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 96 ∨ v 25 := h.g5.c845
theorem i846 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 96 ∨ ¬ v 21 := h.g5.c846
theorem i847 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 34 ∨ v 98 := h.g5.c847
theorem i848 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 35 ∨ v 98 := h.g5.c848
theorem i849 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 36 ∨ v 98 := h.g5.c849
theorem i850 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 37 ∨ v 98 := h.g5.c850
theorem i851 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ v 38 ∨ v 39 := h.g5.c851
theorem i852 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ v 38 ∨ ¬ v 35 := h.g5.c852
theorem i853 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ ¬ v 34 ∨ v 39 := h.g5.c853
theorem i854 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 98 ∨ ¬ v 34 ∨ ¬ v 35 := h.g5.c854
theorem i855 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 98 ∨ v 38 ∨ v 40 := h.g5.c855
theorem i856 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 98 ∨ v 38 ∨ ¬ v 36 := h.g5.c856
theorem i857 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 98 ∨ ¬ v 34 ∨ v 40 := h.g5.c857
theorem i863 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 98 ∨ v 39 ∨ v 40 := h.g6.c863
theorem i864 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 98 ∨ v 39 ∨ ¬ v 36 := h.g6.c864
theorem i865 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 98 ∨ ¬ v 35 ∨ v 40 := h.g6.c865
theorem i867 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 98 ∨ v 39 ∨ v 41 := h.g6.c867
theorem i868 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 98 ∨ v 39 ∨ ¬ v 37 := h.g6.c868
theorem i870 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 98 ∨ ¬ v 35 ∨ ¬ v 37 := h.g6.c870
theorem i871 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 98 ∨ v 40 ∨ v 41 := h.g6.c871
theorem i872 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 98 ∨ v 40 ∨ ¬ v 37 := h.g6.c872
theorem i874 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 98 ∨ ¬ v 36 ∨ ¬ v 37 := h.g6.c874
theorem i875 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 98 ∨ v 38 := h.g6.c875
theorem i877 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 98 ∨ v 39 := h.g6.c877
theorem i878 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 98 ∨ ¬ v 35 := h.g6.c878
theorem i879 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 98 ∨ v 40 := h.g6.c879
theorem i880 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 98 ∨ ¬ v 36 := h.g6.c880
theorem i882 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 98 ∨ ¬ v 37 := h.g6.c882
theorem i884 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 43 ∨ v 99 := h.g6.c884
theorem i885 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 44 ∨ v 99 := h.g6.c885
theorem i886 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 45 ∨ v 99 := h.g6.c886
theorem i888 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 99 ∨ v 46 ∨ ¬ v 43 := h.g6.c888
theorem i891 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ v 46 ∨ v 48 := h.g6.c891
theorem i892 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ v 46 ∨ ¬ v 44 := h.g6.c892
theorem i893 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 42 ∨ v 48 := h.g6.c893
theorem i894 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 42 ∨ ¬ v 44 := h.g6.c894
theorem i895 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 99 ∨ v 46 ∨ v 49 := h.g6.c895
theorem i896 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 99 ∨ v 46 ∨ ¬ v 45 := h.g6.c896
theorem i897 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 42 ∨ v 49 := h.g6.c897
theorem i899 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ v 47 ∨ v 48 := h.g6.c899
theorem i900 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ v 47 ∨ ¬ v 44 := h.g6.c900
theorem i901 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 43 ∨ v 48 := h.g6.c901
theorem i902 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 99 ∨ ¬ v 43 ∨ ¬ v 44 := h.g6.c902
theorem i903 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ v 47 ∨ v 49 := h.g6.c903
theorem i904 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ v 47 ∨ ¬ v 45 := h.g6.c904
theorem i905 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 43 ∨ v 49 := h.g6.c905
theorem i906 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 43 ∨ ¬ v 45 := h.g6.c906
theorem i907 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 99 ∨ v 48 ∨ v 49 := h.g6.c907
theorem i908 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 99 ∨ v 48 ∨ ¬ v 45 := h.g6.c908
theorem i909 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 99 ∨ ¬ v 44 ∨ v 49 := h.g6.c909
theorem i911 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 99 ∨ v 46 := h.g6.c911
theorem i913 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 99 ∨ v 47 := h.g6.c913
theorem i914 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 99 ∨ ¬ v 43 := h.g6.c914
theorem i915 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 99 ∨ v 48 := h.g6.c915
theorem i916 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 99 ∨ ¬ v 44 := h.g6.c916
theorem i917 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 99 ∨ v 49 := h.g6.c917
theorem i918 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 99 ∨ ¬ v 45 := h.g6.c918
theorem i920 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 51 ∨ v 100 := h.g6.c920
theorem i921 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 52 ∨ v 100 := h.g6.c921
theorem i922 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 53 ∨ v 100 := h.g6.c922
theorem i924 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 100 ∨ v 54 ∨ ¬ v 51 := h.g6.c924
theorem i925 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 100 ∨ ¬ v 50 ∨ v 55 := h.g6.c925
theorem i927 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 100 ∨ v 54 ∨ v 56 := h.g6.c927
theorem i928 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 100 ∨ v 54 ∨ ¬ v 52 := h.g6.c928
theorem i929 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 100 ∨ ¬ v 50 ∨ v 56 := h.g6.c929
theorem i931 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 100 ∨ v 54 ∨ v 57 := h.g6.c931
theorem i932 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 100 ∨ v 54 ∨ ¬ v 53 := h.g6.c932
theorem i933 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 50 ∨ v 57 := h.g6.c933
theorem i935 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ v 55 ∨ v 56 := h.g6.c935
theorem i936 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ v 55 ∨ ¬ v 52 := h.g6.c936
theorem i937 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ ¬ v 51 ∨ v 56 := h.g6.c937
theorem i938 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 100 ∨ ¬ v 51 ∨ ¬ v 52 := h.g6.c938
theorem i939 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ v 55 ∨ v 57 := h.g6.c939
theorem i940 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ v 55 ∨ ¬ v 53 := h.g6.c940
theorem i941 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 51 ∨ v 57 := h.g6.c941
theorem i942 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 51 ∨ ¬ v 53 := h.g6.c942
theorem i943 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 100 ∨ v 56 ∨ v 57 := h.g6.c943
theorem i944 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 100 ∨ v 56 ∨ ¬ v 53 := h.g6.c944
theorem i945 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 100 ∨ ¬ v 52 ∨ v 57 := h.g6.c945
theorem i947 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 100 ∨ v 54 := h.g6.c947
theorem i949 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 100 ∨ v 55 := h.g6.c949
theorem i950 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 100 ∨ ¬ v 51 := h.g6.c950
theorem i951 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 100 ∨ v 56 := h.g6.c951
theorem i952 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 100 ∨ ¬ v 52 := h.g6.c952
theorem i953 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 100 ∨ v 57 := h.g6.c953
theorem i954 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 100 ∨ ¬ v 53 := h.g6.c954
theorem i955 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 58 ∨ v 101 := h.g6.c955
theorem i956 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 59 ∨ v 101 := h.g6.c956
theorem i957 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 60 ∨ v 101 := h.g6.c957
theorem i958 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 61 ∨ v 101 := h.g6.c958
theorem i960 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 101 ∨ v 62 ∨ ¬ v 59 := h.g6.c960
theorem i963 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 101 ∨ v 62 ∨ v 64 := h.g6.c963
theorem i964 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 101 ∨ v 62 ∨ ¬ v 60 := h.g6.c964
theorem i965 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 101 ∨ ¬ v 58 ∨ v 64 := h.g7.c965
theorem i967 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 101 ∨ v 62 ∨ v 65 := h.g7.c967
theorem i968 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 101 ∨ v 62 ∨ ¬ v 61 := h.g7.c968
theorem i971 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 101 ∨ v 63 ∨ v 64 := h.g7.c971
theorem i972 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 101 ∨ v 63 ∨ ¬ v 60 := h.g7.c972
theorem i973 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 101 ∨ ¬ v 59 ∨ v 64 := h.g7.c973
theorem i975 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ v 63 ∨ v 65 := h.g7.c975
theorem i976 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ v 63 ∨ ¬ v 61 := h.g7.c976
theorem i977 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 59 ∨ v 65 := h.g7.c977
theorem i978 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 59 ∨ ¬ v 61 := h.g7.c978
theorem i979 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ v 64 ∨ v 65 := h.g7.c979
theorem i980 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ v 64 ∨ ¬ v 61 := h.g7.c980
theorem i981 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 60 ∨ v 65 := h.g7.c981
theorem i982 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 101 ∨ ¬ v 60 ∨ ¬ v 61 := h.g7.c982
theorem i983 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 101 ∨ v 62 := h.g7.c983
theorem i985 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 101 ∨ v 63 := h.g7.c985
theorem i986 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 101 ∨ ¬ v 59 := h.g7.c986
theorem i987 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 101 ∨ v 64 := h.g7.c987
theorem i988 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 101 ∨ ¬ v 60 := h.g7.c988
theorem i989 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 101 ∨ v 65 := h.g7.c989
theorem i990 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 101 ∨ ¬ v 61 := h.g7.c990
theorem i991 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 66 ∨ v 102 := h.g7.c991
theorem i992 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 67 ∨ v 102 := h.g7.c992
theorem i993 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 68 ∨ v 102 := h.g7.c993
theorem i994 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 69 ∨ v 102 := h.g7.c994
theorem i995 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 102 ∨ v 70 ∨ v 71 := h.g7.c995
theorem i996 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 102 ∨ v 70 ∨ ¬ v 67 := h.g7.c996
theorem i997 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ v 102 ∨ ¬ v 66 ∨ v 71 := h.g7.c997
theorem i999 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 102 ∨ v 70 ∨ v 72 := h.g7.c999
theorem i1000 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 28 ∨ v 102 ∨ v 70 ∨ ¬ v 68 := h.g7.c1000
theorem i1003 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 102 ∨ v 70 ∨ v 73 := h.g7.c1003
theorem i1004 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 102 ∨ v 70 ∨ ¬ v 69 := h.g7.c1004
theorem i1006 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 66 ∨ ¬ v 69 := h.g7.c1006
theorem i1007 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 102 ∨ v 71 ∨ v 72 := h.g7.c1007
theorem i1008 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 102 ∨ v 71 ∨ ¬ v 68 := h.g7.c1008
theorem i1009 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 28 ∨ v 102 ∨ ¬ v 67 ∨ v 72 := h.g7.c1009
theorem i1011 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ v 71 ∨ v 73 := h.g7.c1011
theorem i1012 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ v 71 ∨ ¬ v 69 := h.g7.c1012
theorem i1013 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 67 ∨ v 73 := h.g7.c1013
theorem i1014 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 67 ∨ ¬ v 69 := h.g7.c1014
theorem i1015 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ v 72 ∨ v 73 := h.g7.c1015
theorem i1016 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ v 72 ∨ ¬ v 69 := h.g7.c1016
theorem i1017 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 68 ∨ v 73 := h.g7.c1017
theorem i1018 (v : Nat → Prop) (h : Inputs v) : ¬ v 28 ∨ ¬ v 29 ∨ v 102 ∨ ¬ v 68 ∨ ¬ v 69 := h.g7.c1018
theorem i1019 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 28 ∨ v 29 ∨ v 102 ∨ v 70 := h.g7.c1019
theorem i1021 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 28 ∨ v 29 ∨ v 102 ∨ v 71 := h.g7.c1021
theorem i1023 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 102 ∨ v 72 := h.g7.c1023
theorem i1024 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 29 ∨ v 102 ∨ ¬ v 68 := h.g7.c1024
theorem i1025 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 102 ∨ v 73 := h.g7.c1025
theorem i1026 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 27 ∨ v 28 ∨ v 102 ∨ ¬ v 69 := h.g7.c1026
theorem i1027 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 37 := h.g7.c1027
theorem i1028 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 := h.g7.c1028
theorem i1029 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 37 := h.g7.c1029
theorem i1030 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 37 := h.g7.c1030
theorem i1031 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 37 := h.g7.c1031
theorem i1032 (v : Nat → Prop) (h : Inputs v) : v 104 ∨ v 105 ∨ v 106 ∨ v 107 := h.g7.c1032
theorem i1034 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 106 := h.g7.c1034
theorem i1036 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 106 := h.g7.c1036
theorem i1037 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 107 := h.g7.c1037
theorem i1038 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 107 := h.g7.c1038
theorem i1039 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ v 34 := h.g7.c1039
theorem i1040 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ v 35 := h.g7.c1040
theorem i1041 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ v 36 := h.g7.c1041
theorem i1042 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ v 37 := h.g7.c1042
theorem i1044 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 := h.g7.c1044
theorem i1045 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 113 := h.g7.c1045
theorem i1046 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 114 := h.g7.c1046
theorem i1047 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 115 := h.g7.c1047
theorem i1054 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 115 := h.g7.c1054
theorem i1056 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 113 ∨ ¬ v 115 := h.g7.c1056
theorem i1057 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 109 ∨ ¬ v 114 ∨ ¬ v 115 := h.g7.c1057
theorem i1058 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 := h.g7.c1058
theorem i1062 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113 := h.g7.c1062
theorem i1063 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 114 := h.g7.c1063
theorem i1064 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 115 := h.g7.c1064
theorem i1065 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 114 := h.g7.c1065
theorem i1066 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 115 := h.g7.c1066
theorem i1067 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 110 ∨ ¬ v 114 ∨ ¬ v 115 := h.g7.c1067
theorem i1068 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 := h.g7.c1068
theorem i1069 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114 := h.g7.c1069
theorem i1070 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 115 := h.g8.c1070
theorem i1072 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1072
theorem i1073 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 111 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1073
theorem i1074 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1074
theorem i1075 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1075
theorem i1076 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1076
theorem i1077 (v : Nat → Prop) (h : Inputs v) : ¬ v 108 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1077
theorem i1078 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 := h.g8.c1078
theorem i1081 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 115 := h.g8.c1081
theorem i1082 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113 := h.g8.c1082
theorem i1083 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 114 := h.g8.c1083
theorem i1084 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 115 := h.g8.c1084
theorem i1085 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1085
theorem i1086 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1086
theorem i1087 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 110 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1087
theorem i1088 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 := h.g8.c1088
theorem i1089 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114 := h.g8.c1089
theorem i1090 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 115 := h.g8.c1090
theorem i1091 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1091
theorem i1092 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1092
theorem i1093 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 111 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1093
theorem i1094 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1094
theorem i1095 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1095
theorem i1096 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1096
theorem i1097 (v : Nat → Prop) (h : Inputs v) : ¬ v 109 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1097
theorem i1098 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 := h.g8.c1098
theorem i1099 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114 := h.g8.c1099
theorem i1100 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 115 := h.g8.c1100
theorem i1101 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1101
theorem i1102 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1102
theorem i1103 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1103
theorem i1104 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1104
theorem i1105 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1105
theorem i1106 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1106
theorem i1107 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1107
theorem i1108 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114 := h.g8.c1108
theorem i1109 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 115 := h.g8.c1109
theorem i1110 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 112 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1110
theorem i1111 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1111
theorem i1112 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 113 ∨ ¬ v 114 ∨ ¬ v 115 := h.g8.c1112
theorem i1113 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 35 ∨ v 36 ∨ v 37 := h.g8.c1113
theorem i1114 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 34 ∨ v 36 ∨ v 37 := h.g8.c1114
theorem i1115 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 34 ∨ v 35 ∨ v 37 := h.g8.c1115
theorem i1116 (v : Nat → Prop) (h : Inputs v) : v 116 ∨ v 34 ∨ v 35 ∨ v 36 := h.g8.c1116
theorem i1117 (v : Nat → Prop) (h : Inputs v) : ¬ v 104 ∨ ¬ v 1 ∨ v 108 := h.g8.c1117
theorem i1118 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 2 ∨ v 108 := h.g8.c1118
theorem i1127 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 108 ∨ ¬ v 1 ∨ v 89 := h.g8.c1127
theorem i1129 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 108 ∨ v 87 ∨ v 90 := h.g8.c1129
theorem i1131 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 108 ∨ ¬ v 1 ∨ v 90 := h.g8.c1131
theorem i1135 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 108 ∨ ¬ v 2 ∨ v 89 := h.g8.c1135
theorem i1139 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 108 ∨ ¬ v 2 ∨ v 90 := h.g8.c1139
theorem i1141 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 108 ∨ v 89 ∨ v 90 := h.g8.c1141
theorem i1146 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 36 ∨ v 37 ∨ v 108 ∨ ¬ v 1 := h.g8.c1146
theorem i1148 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 108 ∨ ¬ v 2 := h.g8.c1148
theorem i1149 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 108 ∨ v 89 := h.g8.c1149
theorem i1151 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 108 ∨ v 90 := h.g8.c1151
theorem i1154 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 19 ∨ v 109 := h.g8.c1154
theorem i1155 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 20 ∨ v 109 := h.g8.c1155
theorem i1156 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 21 ∨ v 109 := h.g8.c1156
theorem i1162 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 109 ∨ v 22 ∨ ¬ v 20 := h.g8.c1162
theorem i1163 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 109 ∨ ¬ v 18 ∨ v 24 := h.g8.c1163
theorem i1167 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 18 ∨ v 25 := h.g8.c1167
theorem i1169 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 109 ∨ v 23 ∨ v 24 := h.g8.c1169
theorem i1170 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 109 ∨ v 23 ∨ ¬ v 20 := h.g8.c1170
theorem i1171 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 109 ∨ ¬ v 19 ∨ v 24 := h.g8.c1171
theorem i1173 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ v 23 ∨ v 25 := h.g8.c1173
theorem i1174 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ v 23 ∨ ¬ v 21 := h.g8.c1174
theorem i1175 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 19 ∨ v 25 := h.g8.c1175
theorem i1176 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 19 ∨ ¬ v 21 := h.g8.c1176
theorem i1177 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ v 24 ∨ v 25 := h.g8.c1177
theorem i1178 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ v 24 ∨ ¬ v 21 := h.g8.c1178
theorem i1179 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 20 ∨ v 25 := h.g8.c1179
theorem i1180 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 109 ∨ ¬ v 20 ∨ ¬ v 21 := h.g8.c1180
theorem i1183 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 109 ∨ v 23 := h.g8.c1183
theorem i1184 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 109 ∨ ¬ v 19 := h.g8.c1184
theorem i1185 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 109 ∨ v 24 := h.g8.c1185
theorem i1186 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 109 ∨ ¬ v 20 := h.g8.c1186
theorem i1187 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 109 ∨ v 25 := h.g8.c1187
theorem i1188 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 109 ∨ ¬ v 21 := h.g8.c1188
theorem i1190 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 27 ∨ v 110 := h.g8.c1190
theorem i1191 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 28 ∨ v 110 := h.g9.c1191
theorem i1192 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 29 ∨ v 110 := h.g9.c1192
theorem i1197 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 110 ∨ v 30 ∨ v 32 := h.g9.c1197
theorem i1199 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 110 ∨ ¬ v 26 ∨ v 32 := h.g9.c1199
theorem i1201 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 110 ∨ v 30 ∨ v 33 := h.g9.c1201
theorem i1203 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 26 ∨ v 33 := h.g9.c1203
theorem i1205 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 110 ∨ v 31 ∨ v 32 := h.g9.c1205
theorem i1206 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 110 ∨ v 31 ∨ ¬ v 28 := h.g9.c1206
theorem i1207 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 110 ∨ ¬ v 27 ∨ v 32 := h.g9.c1207
theorem i1209 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ v 31 ∨ v 33 := h.g9.c1209
theorem i1210 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ v 31 ∨ ¬ v 29 := h.g9.c1210
theorem i1211 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 27 ∨ v 33 := h.g9.c1211
theorem i1212 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 27 ∨ ¬ v 29 := h.g9.c1212
theorem i1213 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ v 32 ∨ v 33 := h.g9.c1213
theorem i1214 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ v 32 ∨ ¬ v 29 := h.g9.c1214
theorem i1215 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 28 ∨ v 33 := h.g9.c1215
theorem i1216 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 110 ∨ ¬ v 28 ∨ ¬ v 29 := h.g9.c1216
theorem i1219 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 110 ∨ v 31 := h.g9.c1219
theorem i1220 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 110 ∨ ¬ v 27 := h.g9.c1220
theorem i1221 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 110 ∨ v 32 := h.g9.c1221
theorem i1223 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 110 ∨ v 33 := h.g9.c1223
theorem i1224 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 110 ∨ ¬ v 29 := h.g9.c1224
theorem i1226 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 43 ∨ v 112 := h.g9.c1226
theorem i1227 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 44 ∨ v 112 := h.g9.c1227
theorem i1228 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 45 ∨ v 112 := h.g9.c1228
theorem i1235 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 112 ∨ ¬ v 42 ∨ v 48 := h.g9.c1235
theorem i1237 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 112 ∨ v 46 ∨ v 49 := h.g9.c1237
theorem i1239 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 42 ∨ v 49 := h.g9.c1239
theorem i1240 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 42 ∨ ¬ v 45 := h.g9.c1240
theorem i1241 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 112 ∨ v 47 ∨ v 48 := h.g9.c1241
theorem i1242 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 112 ∨ v 47 ∨ ¬ v 44 := h.g9.c1242
theorem i1243 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 112 ∨ ¬ v 43 ∨ v 48 := h.g9.c1243
theorem i1245 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ v 47 ∨ v 49 := h.g9.c1245
theorem i1246 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ v 47 ∨ ¬ v 45 := h.g9.c1246
theorem i1247 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 43 ∨ v 49 := h.g9.c1247
theorem i1248 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 43 ∨ ¬ v 45 := h.g9.c1248
theorem i1249 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 112 ∨ v 48 ∨ v 49 := h.g9.c1249
theorem i1250 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 112 ∨ v 48 ∨ ¬ v 45 := h.g9.c1250
theorem i1251 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 112 ∨ ¬ v 44 ∨ v 49 := h.g9.c1251
theorem i1254 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 36 ∨ v 37 ∨ v 112 ∨ ¬ v 42 := h.g9.c1254
theorem i1255 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 112 ∨ v 47 := h.g9.c1255
theorem i1256 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 112 ∨ ¬ v 43 := h.g9.c1256
theorem i1257 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 112 ∨ v 48 := h.g9.c1257
theorem i1258 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 112 ∨ ¬ v 44 := h.g9.c1258
theorem i1259 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 112 ∨ v 49 := h.g9.c1259
theorem i1260 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 112 ∨ ¬ v 45 := h.g9.c1260
theorem i1262 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 51 ∨ v 113 := h.g9.c1262
theorem i1263 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 52 ∨ v 113 := h.g9.c1263
theorem i1264 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 53 ∨ v 113 := h.g9.c1264
theorem i1269 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 113 ∨ v 54 ∨ v 56 := h.g9.c1269
theorem i1270 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 113 ∨ v 54 ∨ ¬ v 52 := h.g9.c1270
theorem i1271 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 113 ∨ ¬ v 50 ∨ v 56 := h.g9.c1271
theorem i1273 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 113 ∨ v 54 ∨ v 57 := h.g9.c1273
theorem i1275 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 50 ∨ v 57 := h.g9.c1275
theorem i1278 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 113 ∨ v 55 ∨ ¬ v 52 := h.g9.c1278
theorem i1279 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 113 ∨ ¬ v 51 ∨ v 56 := h.g9.c1279
theorem i1280 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 113 ∨ ¬ v 51 ∨ ¬ v 52 := h.g9.c1280
theorem i1281 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ v 55 ∨ v 57 := h.g9.c1281
theorem i1282 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ v 55 ∨ ¬ v 53 := h.g9.c1282
theorem i1283 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 51 ∨ v 57 := h.g9.c1283
theorem i1284 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 51 ∨ ¬ v 53 := h.g9.c1284
theorem i1285 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ v 56 ∨ v 57 := h.g9.c1285
theorem i1286 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ v 56 ∨ ¬ v 53 := h.g9.c1286
theorem i1287 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 52 ∨ v 57 := h.g9.c1287
theorem i1288 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 113 ∨ ¬ v 52 ∨ ¬ v 53 := h.g9.c1288
theorem i1291 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 113 ∨ v 55 := h.g9.c1291
theorem i1292 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 113 ∨ ¬ v 51 := h.g9.c1292
theorem i1293 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 113 ∨ v 56 := h.g9.c1293
theorem i1294 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 113 ∨ ¬ v 52 := h.g9.c1294
theorem i1295 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 113 ∨ v 57 := h.g9.c1295
theorem i1296 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 113 ∨ ¬ v 53 := h.g9.c1296
theorem i1298 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 59 ∨ v 114 := h.g9.c1298
theorem i1299 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 60 ∨ v 114 := h.g9.c1299
theorem i1300 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 61 ∨ v 114 := h.g9.c1300
theorem i1305 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 114 ∨ v 62 ∨ v 64 := h.g9.c1305
theorem i1309 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 114 ∨ v 62 ∨ v 65 := h.g9.c1309
theorem i1311 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 58 ∨ v 65 := h.g9.c1311
theorem i1314 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 114 ∨ v 63 ∨ ¬ v 60 := h.g9.c1314
theorem i1315 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 114 ∨ ¬ v 59 ∨ v 64 := h.g9.c1315
theorem i1317 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ v 63 ∨ v 65 := h.g9.c1317
theorem i1318 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ v 63 ∨ ¬ v 61 := h.g10.c1318
theorem i1319 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 59 ∨ v 65 := h.g10.c1319
theorem i1320 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 59 ∨ ¬ v 61 := h.g10.c1320
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ v 64 ∨ v 65 := h.g10.c1321
theorem i1322 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ v 64 ∨ ¬ v 61 := h.g10.c1322
theorem i1323 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 60 ∨ v 65 := h.g10.c1323
theorem i1324 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 114 ∨ ¬ v 60 ∨ ¬ v 61 := h.g10.c1324
theorem i1327 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 114 ∨ v 63 := h.g10.c1327
theorem i1329 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 114 ∨ v 64 := h.g10.c1329
theorem i1330 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 114 ∨ ¬ v 60 := h.g10.c1330
theorem i1331 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 114 ∨ v 65 := h.g10.c1331
theorem i1332 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 114 ∨ ¬ v 61 := h.g10.c1332
theorem i1334 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 67 ∨ v 115 := h.g10.c1334
theorem i1335 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 68 ∨ v 115 := h.g10.c1335
theorem i1336 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 69 ∨ v 115 := h.g10.c1336
theorem i1342 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 115 ∨ v 70 ∨ ¬ v 68 := h.g10.c1342
theorem i1343 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ v 115 ∨ ¬ v 66 ∨ v 72 := h.g10.c1343
theorem i1345 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 115 ∨ v 70 ∨ v 73 := h.g10.c1345
theorem i1347 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 66 ∨ v 73 := h.g10.c1347
theorem i1350 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 115 ∨ v 71 ∨ ¬ v 68 := h.g10.c1350
theorem i1351 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 36 ∨ v 115 ∨ ¬ v 67 ∨ v 72 := h.g10.c1351
theorem i1353 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 115 ∨ v 71 ∨ v 73 := h.g10.c1353
theorem i1354 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 115 ∨ v 71 ∨ ¬ v 69 := h.g10.c1354
theorem i1355 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 67 ∨ v 73 := h.g10.c1355
theorem i1357 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ v 72 ∨ v 73 := h.g10.c1357
theorem i1358 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ v 72 ∨ ¬ v 69 := h.g10.c1358
theorem i1359 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 68 ∨ v 73 := h.g10.c1359
theorem i1360 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 37 ∨ v 115 ∨ ¬ v 68 ∨ ¬ v 69 := h.g10.c1360
theorem i1363 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 36 ∨ v 37 ∨ v 115 ∨ v 71 := h.g10.c1363
theorem i1365 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 115 ∨ v 72 := h.g10.c1365
theorem i1366 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 37 ∨ v 115 ∨ ¬ v 68 := h.g10.c1366
theorem i1367 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 115 ∨ v 73 := h.g10.c1367
theorem i1368 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 35 ∨ v 36 ∨ v 115 ∨ ¬ v 69 := h.g10.c1368
theorem i1369 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 44 ∨ v 45 := h.g10.c1369
theorem i1370 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 44 := h.g10.c1370
theorem i1371 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 := h.g10.c1371
theorem i1372 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 := h.g10.c1372
theorem i1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 45 := h.g10.c1373
theorem i1374 (v : Nat → Prop) (h : Inputs v) : v 117 ∨ v 118 ∨ v 119 ∨ v 120 := h.g10.c1374
theorem i1375 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 118 := h.g10.c1375
theorem i1376 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 119 := h.g10.c1376
theorem i1377 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 120 := h.g10.c1377
theorem i1378 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 119 := h.g10.c1378
theorem i1379 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 120 := h.g10.c1379
theorem i1381 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ v 42 := h.g10.c1381
theorem i1382 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 43 := h.g10.c1382
theorem i1383 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ v 44 := h.g10.c1383
theorem i1384 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ v 45 := h.g10.c1384
theorem i1385 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 := h.g10.c1385
theorem i1386 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 := h.g10.c1386
theorem i1387 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 127 := h.g10.c1387
theorem i1388 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 128 := h.g10.c1388
theorem i1389 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 := h.g10.c1389
theorem i1390 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 127 := h.g10.c1390
theorem i1391 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 128 := h.g10.c1391
theorem i1392 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 127 := h.g10.c1392
theorem i1393 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 128 := h.g10.c1393
theorem i1394 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1394
theorem i1395 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 := h.g10.c1395
theorem i1396 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 127 := h.g10.c1396
theorem i1397 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 128 := h.g10.c1397
theorem i1398 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 := h.g10.c1398
theorem i1399 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 128 := h.g10.c1399
theorem i1400 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1400
theorem i1401 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 := h.g10.c1401
theorem i1402 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128 := h.g10.c1402
theorem i1403 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1403
theorem i1404 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 122 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1404
theorem i1405 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 := h.g10.c1405
theorem i1407 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 128 := h.g10.c1407
theorem i1408 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 := h.g10.c1408
theorem i1409 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 128 := h.g10.c1409
theorem i1410 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1410
theorem i1411 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 := h.g10.c1411
theorem i1412 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128 := h.g10.c1412
theorem i1414 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1414
theorem i1415 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 := h.g10.c1415
theorem i1416 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128 := h.g10.c1416
theorem i1418 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1418
theorem i1419 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g10.c1419
theorem i1420 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 := h.g11.c1420
theorem i1421 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 127 := h.g11.c1421
theorem i1423 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 := h.g11.c1423
theorem i1424 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 128 := h.g11.c1424
theorem i1425 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1425
theorem i1426 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 := h.g11.c1426
theorem i1427 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128 := h.g11.c1427
theorem i1429 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1429
theorem i1430 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 := h.g11.c1430
theorem i1431 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128 := h.g11.c1431
theorem i1433 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1433
theorem i1434 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1434
theorem i1435 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 := h.g11.c1435
theorem i1436 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 128 := h.g11.c1436
theorem i1438 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 124 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1438
theorem i1439 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1439
theorem i1440 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 125 ∨ ¬ v 126 ∨ ¬ v 127 ∨ ¬ v 128 := h.g11.c1440
theorem i1441 (v : Nat → Prop) (h : Inputs v) : v 129 ∨ v 43 ∨ v 44 ∨ v 45 := h.g11.c1441
theorem i1442 (v : Nat → Prop) (h : Inputs v) : v 129 ∨ v 42 ∨ v 44 ∨ v 45 := h.g11.c1442
theorem i1443 (v : Nat → Prop) (h : Inputs v) : v 129 ∨ v 42 ∨ v 43 ∨ v 45 := h.g11.c1443
theorem i1444 (v : Nat → Prop) (h : Inputs v) : v 129 ∨ v 42 ∨ v 43 ∨ v 44 := h.g11.c1444
theorem i1445 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 1 ∨ v 121 := h.g11.c1445
theorem i1446 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 2 ∨ v 121 := h.g11.c1446
theorem i1452 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 121 ∨ ¬ v 1 ∨ ¬ v 2 := h.g11.c1452
theorem i1455 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 121 ∨ ¬ v 1 ∨ v 89 := h.g11.c1455
theorem i1463 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 121 ∨ ¬ v 2 ∨ v 89 := h.g11.c1463
theorem i1474 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 121 ∨ ¬ v 1 := h.g11.c1474
theorem i1476 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 121 ∨ ¬ v 2 := h.g11.c1476
theorem i1477 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 121 ∨ v 89 := h.g11.c1477
theorem i1481 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 18 ∨ v 122 := h.g11.c1481
theorem i1482 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 19 ∨ v 122 := h.g11.c1482
theorem i1483 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 20 ∨ v 122 := h.g11.c1483
theorem i1485 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ v 22 ∨ v 23 := h.g11.c1485
theorem i1486 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ v 22 ∨ ¬ v 19 := h.g11.c1486
theorem i1487 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ ¬ v 18 ∨ v 23 := h.g11.c1487
theorem i1488 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 122 ∨ ¬ v 18 ∨ ¬ v 19 := h.g11.c1488
theorem i1489 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 122 ∨ v 22 ∨ v 24 := h.g11.c1489
theorem i1490 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 122 ∨ v 22 ∨ ¬ v 20 := h.g11.c1490
theorem i1491 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 122 ∨ ¬ v 18 ∨ v 24 := h.g11.c1491
theorem i1493 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 122 ∨ v 22 ∨ v 25 := h.g11.c1493
theorem i1494 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 122 ∨ v 22 ∨ ¬ v 21 := h.g11.c1494
theorem i1497 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ v 23 ∨ v 24 := h.g11.c1497
theorem i1498 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ v 23 ∨ ¬ v 20 := h.g11.c1498
theorem i1499 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ ¬ v 19 ∨ v 24 := h.g11.c1499
theorem i1500 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 122 ∨ ¬ v 19 ∨ ¬ v 20 := h.g11.c1500
theorem i1501 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 122 ∨ v 23 ∨ v 25 := h.g11.c1501
theorem i1502 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 122 ∨ v 23 ∨ ¬ v 21 := h.g11.c1502
theorem i1505 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 122 ∨ v 24 ∨ v 25 := h.g11.c1505
theorem i1506 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 122 ∨ v 24 ∨ ¬ v 21 := h.g11.c1506
theorem i1509 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 122 ∨ v 22 := h.g11.c1509
theorem i1510 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 122 ∨ ¬ v 18 := h.g11.c1510
theorem i1511 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 122 ∨ v 23 := h.g11.c1511
theorem i1512 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 122 ∨ ¬ v 19 := h.g11.c1512
theorem i1513 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 122 ∨ v 24 := h.g11.c1513
theorem i1514 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 122 ∨ ¬ v 20 := h.g11.c1514
theorem i1517 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 26 ∨ v 123 := h.g11.c1517
theorem i1518 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 27 ∨ v 123 := h.g11.c1518
theorem i1519 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 28 ∨ v 123 := h.g11.c1519
theorem i1520 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 29 ∨ v 123 := h.g11.c1520
theorem i1521 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 123 ∨ v 30 ∨ v 31 := h.g11.c1521
theorem i1522 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 123 ∨ v 30 ∨ ¬ v 27 := h.g11.c1522
theorem i1523 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 123 ∨ ¬ v 26 ∨ v 31 := h.g11.c1523
theorem i1525 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 123 ∨ v 30 ∨ v 32 := h.g11.c1525
theorem i1526 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 123 ∨ v 30 ∨ ¬ v 28 := h.g11.c1526
theorem i1528 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 123 ∨ ¬ v 26 ∨ ¬ v 28 := h.g11.c1528
theorem i1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 123 ∨ v 30 ∨ v 33 := h.g11.c1529
theorem i1530 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 123 ∨ v 30 ∨ ¬ v 29 := h.g11.c1530
theorem i1533 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ v 31 ∨ v 32 := h.g11.c1533
theorem i1534 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ v 31 ∨ ¬ v 28 := h.g11.c1534
theorem i1535 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ ¬ v 27 ∨ v 32 := h.g11.c1535
theorem i1536 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 123 ∨ ¬ v 27 ∨ ¬ v 28 := h.g11.c1536
theorem i1537 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 123 ∨ v 31 ∨ v 33 := h.g11.c1537
theorem i1538 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 123 ∨ v 31 ∨ ¬ v 29 := h.g11.c1538
theorem i1540 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 123 ∨ ¬ v 27 ∨ ¬ v 29 := h.g11.c1540
theorem i1542 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 123 ∨ v 32 ∨ ¬ v 29 := h.g11.c1542
theorem i1545 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 123 ∨ v 30 := h.g11.c1545
theorem i1546 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 123 ∨ ¬ v 26 := h.g11.c1546
theorem i1547 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 123 ∨ v 31 := h.g11.c1547
theorem i1548 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 123 ∨ ¬ v 27 := h.g11.c1548
theorem i1549 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 123 ∨ v 32 := h.g11.c1549
theorem i1550 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 123 ∨ ¬ v 28 := h.g12.c1550
theorem i1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 34 ∨ v 124 := h.g12.c1553
theorem i1554 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 35 ∨ v 124 := h.g12.c1554
theorem i1555 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 36 ∨ v 124 := h.g12.c1555
theorem i1557 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 124 ∨ v 38 ∨ v 39 := h.g12.c1557
theorem i1558 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 124 ∨ v 38 ∨ ¬ v 35 := h.g12.c1558
theorem i1561 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 124 ∨ v 38 ∨ v 40 := h.g12.c1561
theorem i1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 124 ∨ v 38 ∨ ¬ v 36 := h.g12.c1562
theorem i1566 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 124 ∨ v 38 ∨ ¬ v 37 := h.g12.c1566
theorem i1569 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 124 ∨ v 39 ∨ v 40 := h.g12.c1569
theorem i1570 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 124 ∨ v 39 ∨ ¬ v 36 := h.g12.c1570
theorem i1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 124 ∨ v 39 ∨ ¬ v 37 := h.g12.c1574
theorem i1576 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 124 ∨ ¬ v 35 ∨ ¬ v 37 := h.g12.c1576
theorem i1578 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 124 ∨ v 40 ∨ ¬ v 37 := h.g12.c1578
theorem i1581 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 124 ∨ v 38 := h.g12.c1581
theorem i1582 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 124 ∨ ¬ v 34 := h.g12.c1582
theorem i1583 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 124 ∨ v 39 := h.g12.c1583
theorem i1584 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 124 ∨ ¬ v 35 := h.g12.c1584
theorem i1585 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 124 ∨ v 40 := h.g12.c1585
theorem i1586 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 124 ∨ ¬ v 36 := h.g12.c1586
theorem i1588 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 44 ∨ v 124 ∨ ¬ v 37 := h.g12.c1588
theorem i1589 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 50 ∨ v 126 := h.g12.c1589
theorem i1590 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 51 ∨ v 126 := h.g12.c1590
theorem i1591 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 52 ∨ v 126 := h.g12.c1591
theorem i1593 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ v 54 ∨ v 55 := h.g12.c1593
theorem i1594 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ v 54 ∨ ¬ v 51 := h.g12.c1594
theorem i1595 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ ¬ v 50 ∨ v 55 := h.g12.c1595
theorem i1596 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 126 ∨ ¬ v 50 ∨ ¬ v 51 := h.g12.c1596
theorem i1597 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 126 ∨ v 54 ∨ v 56 := h.g12.c1597
theorem i1598 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 126 ∨ v 54 ∨ ¬ v 52 := h.g12.c1598
theorem i1600 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 126 ∨ ¬ v 50 ∨ ¬ v 52 := h.g12.c1600
theorem i1601 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 126 ∨ v 54 ∨ v 57 := h.g12.c1601
theorem i1602 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 126 ∨ v 54 ∨ ¬ v 53 := h.g12.c1602
theorem i1604 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 126 ∨ ¬ v 50 ∨ ¬ v 53 := h.g12.c1604
theorem i1605 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ v 55 ∨ v 56 := h.g12.c1605
theorem i1606 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ v 55 ∨ ¬ v 52 := h.g12.c1606
theorem i1607 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ ¬ v 51 ∨ v 56 := h.g12.c1607
theorem i1608 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 126 ∨ ¬ v 51 ∨ ¬ v 52 := h.g12.c1608
theorem i1610 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 126 ∨ v 55 ∨ ¬ v 53 := h.g12.c1610
theorem i1612 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 126 ∨ ¬ v 51 ∨ ¬ v 53 := h.g12.c1612
theorem i1614 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 126 ∨ v 56 ∨ ¬ v 53 := h.g12.c1614
theorem i1616 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 126 ∨ ¬ v 52 ∨ ¬ v 53 := h.g12.c1616
theorem i1617 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 126 ∨ v 54 := h.g12.c1617
theorem i1618 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 126 ∨ ¬ v 50 := h.g12.c1618
theorem i1619 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 126 ∨ v 55 := h.g12.c1619
theorem i1620 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 126 ∨ ¬ v 51 := h.g12.c1620
theorem i1621 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 126 ∨ v 56 := h.g12.c1621
theorem i1622 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 126 ∨ ¬ v 52 := h.g12.c1622
theorem i1625 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 58 ∨ v 127 := h.g12.c1625
theorem i1626 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 59 ∨ v 127 := h.g12.c1626
theorem i1627 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 60 ∨ v 127 := h.g12.c1627
theorem i1629 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 127 ∨ v 62 ∨ v 63 := h.g12.c1629
theorem i1630 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 127 ∨ v 62 ∨ ¬ v 59 := h.g12.c1630
theorem i1631 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 127 ∨ ¬ v 58 ∨ v 63 := h.g12.c1631
theorem i1633 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ v 62 ∨ v 64 := h.g12.c1633
theorem i1634 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ v 62 ∨ ¬ v 60 := h.g12.c1634
theorem i1635 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 58 ∨ v 64 := h.g12.c1635
theorem i1636 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 58 ∨ ¬ v 60 := h.g12.c1636
theorem i1637 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 127 ∨ v 62 ∨ v 65 := h.g12.c1637
theorem i1638 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 127 ∨ v 62 ∨ ¬ v 61 := h.g12.c1638
theorem i1640 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 127 ∨ ¬ v 58 ∨ ¬ v 61 := h.g12.c1640
theorem i1641 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ v 63 ∨ v 64 := h.g12.c1641
theorem i1642 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ v 63 ∨ ¬ v 60 := h.g12.c1642
theorem i1643 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 59 ∨ v 64 := h.g12.c1643
theorem i1644 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 127 ∨ ¬ v 59 ∨ ¬ v 60 := h.g12.c1644
theorem i1646 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 127 ∨ v 63 ∨ ¬ v 61 := h.g12.c1646
theorem i1648 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 127 ∨ ¬ v 59 ∨ ¬ v 61 := h.g12.c1648
theorem i1650 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 127 ∨ v 64 ∨ ¬ v 61 := h.g12.c1650
theorem i1652 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 127 ∨ ¬ v 60 ∨ ¬ v 61 := h.g12.c1652
theorem i1653 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 127 ∨ v 62 := h.g12.c1653
theorem i1654 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 127 ∨ ¬ v 58 := h.g12.c1654
theorem i1655 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 127 ∨ v 63 := h.g12.c1655
theorem i1656 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 127 ∨ ¬ v 59 := h.g12.c1656
theorem i1657 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 127 ∨ v 64 := h.g12.c1657
theorem i1658 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 127 ∨ ¬ v 60 := h.g12.c1658
theorem i1661 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 66 ∨ v 128 := h.g12.c1661
theorem i1662 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 67 ∨ v 128 := h.g12.c1662
theorem i1663 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 68 ∨ v 128 := h.g12.c1663
theorem i1665 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 128 ∨ v 70 ∨ v 71 := h.g12.c1665
theorem i1666 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 128 ∨ v 70 ∨ ¬ v 67 := h.g12.c1666
theorem i1667 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 43 ∨ v 128 ∨ ¬ v 66 ∨ v 71 := h.g13.c1667
theorem i1669 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 128 ∨ v 70 ∨ v 72 := h.g13.c1669
theorem i1670 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ v 128 ∨ v 70 ∨ ¬ v 68 := h.g13.c1670
theorem i1673 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 128 ∨ v 70 ∨ v 73 := h.g13.c1673
theorem i1674 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 45 ∨ v 128 ∨ v 70 ∨ ¬ v 69 := h.g13.c1674
theorem i1677 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 128 ∨ v 71 ∨ v 72 := h.g13.c1677
theorem i1678 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 128 ∨ v 71 ∨ ¬ v 68 := h.g13.c1678
theorem i1679 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 44 ∨ v 128 ∨ ¬ v 67 ∨ v 72 := h.g13.c1679
theorem i1681 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 128 ∨ v 71 ∨ v 73 := h.g13.c1681
theorem i1682 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 128 ∨ v 71 ∨ ¬ v 69 := h.g13.c1682
theorem i1684 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 45 ∨ v 128 ∨ ¬ v 67 ∨ ¬ v 69 := h.g13.c1684
theorem i1686 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 45 ∨ v 128 ∨ v 72 ∨ ¬ v 69 := h.g13.c1686
theorem i1689 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 128 ∨ v 70 := h.g13.c1689
theorem i1690 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 44 ∨ v 45 ∨ v 128 ∨ ¬ v 66 := h.g13.c1690
theorem i1691 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 128 ∨ v 71 := h.g13.c1691
theorem i1692 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 44 ∨ v 45 ∨ v 128 ∨ ¬ v 67 := h.g13.c1692
theorem i1693 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 128 ∨ v 72 := h.g13.c1693
theorem i1694 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 43 ∨ v 45 ∨ v 128 ∨ ¬ v 68 := h.g13.c1694
theorem i1697 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 53 := h.g13.c1697
theorem i1698 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 52 := h.g13.c1698
theorem i1699 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53 := h.g13.c1699
theorem i1700 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53 := h.g13.c1700
theorem i1701 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 53 := h.g13.c1701
theorem i1702 (v : Nat → Prop) (h : Inputs v) : v 130 ∨ v 131 ∨ v 132 ∨ v 133 := h.g13.c1702
theorem i1703 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 131 := h.g13.c1703
theorem i1704 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 132 := h.g13.c1704
theorem i1705 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 133 := h.g13.c1705
theorem i1706 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 132 := h.g13.c1706
theorem i1707 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 133 := h.g13.c1707
theorem i1708 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 133 := h.g13.c1708
theorem i1709 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ v 50 := h.g13.c1709
theorem i1710 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ v 51 := h.g13.c1710
theorem i1711 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 52 := h.g13.c1711
theorem i1712 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ v 53 := h.g13.c1712
theorem i1713 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 := h.g13.c1713
theorem i1714 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 := h.g13.c1714
theorem i1715 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 140 := h.g13.c1715
theorem i1716 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 141 := h.g13.c1716
theorem i1717 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 := h.g13.c1717
theorem i1718 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 140 := h.g13.c1718
theorem i1719 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 141 := h.g13.c1719
theorem i1720 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1720
theorem i1721 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 141 := h.g13.c1721
theorem i1722 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1722
theorem i1723 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 := h.g13.c1723
theorem i1724 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 := h.g13.c1724
theorem i1725 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 141 := h.g13.c1725
theorem i1726 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1726
theorem i1728 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1728
theorem i1729 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1729
theorem i1730 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 141 := h.g13.c1730
theorem i1731 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1731
theorem i1732 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 135 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1732
theorem i1733 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 := h.g13.c1733
theorem i1734 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 := h.g13.c1734
theorem i1735 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 141 := h.g13.c1735
theorem i1736 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1736
theorem i1737 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 141 := h.g13.c1737
theorem i1738 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1738
theorem i1739 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1739
theorem i1740 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 141 := h.g13.c1740
theorem i1741 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1741
theorem i1742 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1742
theorem i1743 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1743
theorem i1744 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 141 := h.g13.c1744
theorem i1745 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1745
theorem i1746 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1746
theorem i1747 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1747
theorem i1748 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 := h.g13.c1748
theorem i1749 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 := h.g13.c1749
theorem i1750 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 141 := h.g13.c1750
theorem i1753 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1753
theorem i1754 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1754
theorem i1756 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1756
theorem i1757 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 136 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1757
theorem i1758 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1758
theorem i1760 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1760
theorem i1761 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1761
theorem i1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 135 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g13.c1762
theorem i1763 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 := h.g13.c1763
theorem i1765 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 140 ∨ ¬ v 141 := h.g14.c1765
theorem i1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 137 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g14.c1766
theorem i1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g14.c1767
theorem i1768 (v : Nat → Prop) (h : Inputs v) : ¬ v 137 ∨ ¬ v 138 ∨ ¬ v 139 ∨ ¬ v 140 ∨ ¬ v 141 := h.g14.c1768
theorem i1769 (v : Nat → Prop) (h : Inputs v) : v 142 ∨ v 51 ∨ v 52 ∨ v 53 := h.g14.c1769
theorem i1770 (v : Nat → Prop) (h : Inputs v) : v 142 ∨ v 50 ∨ v 52 ∨ v 53 := h.g14.c1770
theorem i1771 (v : Nat → Prop) (h : Inputs v) : v 142 ∨ v 50 ∨ v 51 ∨ v 53 := h.g14.c1771
theorem i1772 (v : Nat → Prop) (h : Inputs v) : v 142 ∨ v 50 ∨ v 51 ∨ v 52 := h.g14.c1772
theorem i1773 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 1 ∨ v 134 := h.g14.c1773
theorem i1774 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 2 ∨ v 134 := h.g14.c1774
theorem i1780 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 134 ∨ ¬ v 1 ∨ ¬ v 2 := h.g14.c1780
theorem i1781 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 134 ∨ v 87 ∨ v 89 := h.g14.c1781
theorem i1783 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 134 ∨ ¬ v 1 ∨ v 89 := h.g14.c1783
theorem i1787 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 134 ∨ ¬ v 1 ∨ v 90 := h.g14.c1787
theorem i1789 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 134 ∨ v 88 ∨ v 89 := h.g14.c1789
theorem i1791 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 134 ∨ ¬ v 2 ∨ v 89 := h.g14.c1791
theorem i1795 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 134 ∨ ¬ v 2 ∨ v 90 := h.g14.c1795
theorem i1797 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 134 ∨ v 89 ∨ v 90 := h.g14.c1797
theorem i1802 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 134 ∨ ¬ v 1 := h.g14.c1802
theorem i1804 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 134 ∨ ¬ v 2 := h.g14.c1804
theorem i1805 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 134 ∨ v 89 := h.g14.c1805
theorem i1807 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 134 ∨ v 90 := h.g14.c1807
theorem i1809 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 18 ∨ v 135 := h.g14.c1809
theorem i1810 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 19 ∨ v 135 := h.g14.c1810
theorem i1811 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 20 ∨ v 135 := h.g14.c1811
theorem i1812 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 21 ∨ v 135 := h.g14.c1812
theorem i1813 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 135 ∨ v 22 ∨ v 23 := h.g14.c1813
theorem i1814 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 135 ∨ v 22 ∨ ¬ v 19 := h.g14.c1814
theorem i1815 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 135 ∨ ¬ v 18 ∨ v 23 := h.g14.c1815
theorem i1817 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ v 22 ∨ v 24 := h.g14.c1817
theorem i1818 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ v 22 ∨ ¬ v 20 := h.g14.c1818
theorem i1819 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 18 ∨ v 24 := h.g14.c1819
theorem i1820 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 18 ∨ ¬ v 20 := h.g14.c1820
theorem i1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 135 ∨ v 22 ∨ v 25 := h.g14.c1821
theorem i1822 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 135 ∨ v 22 ∨ ¬ v 21 := h.g14.c1822
theorem i1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 135 ∨ ¬ v 18 ∨ v 25 := h.g14.c1823
theorem i1825 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ v 23 ∨ v 24 := h.g14.c1825
theorem i1826 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ v 23 ∨ ¬ v 20 := h.g14.c1826
theorem i1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 19 ∨ v 24 := h.g14.c1827
theorem i1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 135 ∨ ¬ v 19 ∨ ¬ v 20 := h.g14.c1828
theorem i1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 135 ∨ v 23 ∨ v 25 := h.g14.c1829
theorem i1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 135 ∨ v 23 ∨ ¬ v 21 := h.g14.c1830
theorem i1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 135 ∨ ¬ v 19 ∨ v 25 := h.g14.c1831
theorem i1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 135 ∨ v 24 ∨ v 25 := h.g14.c1833
theorem i1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 135 ∨ v 24 ∨ ¬ v 21 := h.g14.c1834
theorem i1837 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 135 ∨ v 22 := h.g14.c1837
theorem i1839 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 135 ∨ v 23 := h.g14.c1839
theorem i1840 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 135 ∨ ¬ v 19 := h.g14.c1840
theorem i1841 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 135 ∨ v 24 := h.g14.c1841
theorem i1842 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 135 ∨ ¬ v 20 := h.g14.c1842
theorem i1843 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 135 ∨ v 25 := h.g14.c1843
theorem i1844 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 135 ∨ ¬ v 21 := h.g14.c1844
theorem i1845 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 26 ∨ v 136 := h.g14.c1845
theorem i1846 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 27 ∨ v 136 := h.g14.c1846
theorem i1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 28 ∨ v 136 := h.g14.c1847
theorem i1848 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 29 ∨ v 136 := h.g14.c1848
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 136 ∨ v 30 ∨ v 31 := h.g14.c1849
theorem i1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 136 ∨ v 30 ∨ ¬ v 27 := h.g14.c1850
theorem i1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 136 ∨ ¬ v 26 ∨ v 31 := h.g14.c1851
theorem i1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 136 ∨ v 30 ∨ v 32 := h.g14.c1853
theorem i1854 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 136 ∨ v 30 ∨ ¬ v 28 := h.g14.c1854
theorem i1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 136 ∨ ¬ v 26 ∨ v 32 := h.g14.c1855
theorem i1857 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 136 ∨ v 30 ∨ v 33 := h.g14.c1857
theorem i1858 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 136 ∨ v 30 ∨ ¬ v 29 := h.g14.c1858
theorem i1859 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 136 ∨ ¬ v 26 ∨ v 33 := h.g14.c1859
theorem i1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ v 31 ∨ v 32 := h.g14.c1861
theorem i1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ v 31 ∨ ¬ v 28 := h.g14.c1862
theorem i1863 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ ¬ v 27 ∨ v 32 := h.g14.c1863
theorem i1864 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 136 ∨ ¬ v 27 ∨ ¬ v 28 := h.g14.c1864
theorem i1865 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 136 ∨ v 31 ∨ v 33 := h.g14.c1865
theorem i1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 136 ∨ v 31 ∨ ¬ v 29 := h.g14.c1866
theorem i1867 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 136 ∨ ¬ v 27 ∨ v 33 := h.g14.c1867
theorem i1869 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 136 ∨ v 32 ∨ v 33 := h.g14.c1869
theorem i1870 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 136 ∨ v 32 ∨ ¬ v 29 := h.g14.c1870
theorem i1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 136 ∨ ¬ v 28 ∨ v 33 := h.g14.c1871
theorem i1873 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 136 ∨ v 30 := h.g14.c1873
theorem i1875 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 136 ∨ v 31 := h.g14.c1875
theorem i1876 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 136 ∨ ¬ v 27 := h.g14.c1876
theorem i1877 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 136 ∨ v 32 := h.g14.c1877
theorem i1878 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 136 ∨ ¬ v 28 := h.g14.c1878
theorem i1879 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 136 ∨ v 33 := h.g15.c1879
theorem i1880 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 136 ∨ ¬ v 29 := h.g15.c1880
theorem i1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 34 ∨ v 137 := h.g15.c1881
theorem i1882 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 35 ∨ v 137 := h.g15.c1882
theorem i1883 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 36 ∨ v 137 := h.g15.c1883
theorem i1884 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 37 ∨ v 137 := h.g15.c1884
theorem i1885 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 137 ∨ v 38 ∨ v 39 := h.g15.c1885
theorem i1886 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 137 ∨ v 38 ∨ ¬ v 35 := h.g15.c1886
theorem i1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 137 ∨ ¬ v 34 ∨ v 39 := h.g15.c1887
theorem i1889 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 137 ∨ v 38 ∨ v 40 := h.g15.c1889
theorem i1890 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 137 ∨ v 38 ∨ ¬ v 36 := h.g15.c1890
theorem i1893 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 137 ∨ v 38 ∨ v 41 := h.g15.c1893
theorem i1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 137 ∨ v 38 ∨ ¬ v 37 := h.g15.c1894
theorem i1897 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ v 39 ∨ v 40 := h.g15.c1897
theorem i1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ v 39 ∨ ¬ v 36 := h.g15.c1898
theorem i1899 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ ¬ v 35 ∨ v 40 := h.g15.c1899
theorem i1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 137 ∨ ¬ v 35 ∨ ¬ v 36 := h.g15.c1900
theorem i1901 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ v 39 ∨ v 41 := h.g15.c1901
theorem i1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ v 39 ∨ ¬ v 37 := h.g15.c1902
theorem i1903 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 35 ∨ v 41 := h.g15.c1903
theorem i1904 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 35 ∨ ¬ v 37 := h.g15.c1904
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ v 40 ∨ v 41 := h.g15.c1905
theorem i1906 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ v 40 ∨ ¬ v 37 := h.g15.c1906
theorem i1907 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 36 ∨ v 41 := h.g15.c1907
theorem i1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 137 ∨ ¬ v 36 ∨ ¬ v 37 := h.g15.c1908
theorem i1909 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 137 ∨ v 38 := h.g15.c1909
theorem i1911 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 137 ∨ v 39 := h.g15.c1911
theorem i1912 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 137 ∨ ¬ v 35 := h.g15.c1912
theorem i1913 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 137 ∨ v 40 := h.g15.c1913
theorem i1914 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 137 ∨ ¬ v 36 := h.g15.c1914
theorem i1915 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 137 ∨ v 41 := h.g15.c1915
theorem i1916 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 137 ∨ ¬ v 37 := h.g15.c1916
theorem i1917 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 42 ∨ v 138 := h.g15.c1917
theorem i1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 43 ∨ v 138 := h.g15.c1918
theorem i1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 44 ∨ v 138 := h.g15.c1919
theorem i1920 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 45 ∨ v 138 := h.g15.c1920
theorem i1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 138 ∨ ¬ v 42 ∨ v 47 := h.g15.c1923
theorem i1924 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 138 ∨ ¬ v 42 ∨ ¬ v 43 := h.g15.c1924
theorem i1925 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 138 ∨ v 46 ∨ v 48 := h.g15.c1925
theorem i1927 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 42 ∨ v 48 := h.g15.c1927
theorem i1928 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 42 ∨ ¬ v 44 := h.g15.c1928
theorem i1929 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 138 ∨ v 46 ∨ v 49 := h.g15.c1929
theorem i1931 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 42 ∨ v 49 := h.g15.c1931
theorem i1932 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 42 ∨ ¬ v 45 := h.g15.c1932
theorem i1933 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ v 47 ∨ v 48 := h.g15.c1933
theorem i1934 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ v 47 ∨ ¬ v 44 := h.g15.c1934
theorem i1935 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 43 ∨ v 48 := h.g15.c1935
theorem i1936 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 138 ∨ ¬ v 43 ∨ ¬ v 44 := h.g15.c1936
theorem i1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ v 47 ∨ v 49 := h.g15.c1937
theorem i1938 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ v 47 ∨ ¬ v 45 := h.g15.c1938
theorem i1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 43 ∨ v 49 := h.g15.c1939
theorem i1940 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 43 ∨ ¬ v 45 := h.g15.c1940
theorem i1941 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ v 48 ∨ v 49 := h.g15.c1941
theorem i1942 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ v 48 ∨ ¬ v 45 := h.g15.c1942
theorem i1943 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 44 ∨ v 49 := h.g15.c1943
theorem i1944 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 138 ∨ ¬ v 44 ∨ ¬ v 45 := h.g15.c1944
theorem i1946 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 138 ∨ ¬ v 42 := h.g15.c1946
theorem i1947 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 138 ∨ v 47 := h.g15.c1947
theorem i1948 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 138 ∨ ¬ v 43 := h.g15.c1948
theorem i1949 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 138 ∨ v 48 := h.g15.c1949
theorem i1950 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 138 ∨ ¬ v 44 := h.g15.c1950
theorem i1951 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 138 ∨ v 49 := h.g15.c1951
theorem i1952 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 138 ∨ ¬ v 45 := h.g15.c1952
theorem i1953 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 58 ∨ v 140 := h.g15.c1953
theorem i1954 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 59 ∨ v 140 := h.g15.c1954
theorem i1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 60 ∨ v 140 := h.g15.c1955
theorem i1956 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 61 ∨ v 140 := h.g15.c1956
theorem i1957 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 140 ∨ v 62 ∨ v 63 := h.g15.c1957
theorem i1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 140 ∨ v 62 ∨ ¬ v 59 := h.g15.c1958
theorem i1959 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 140 ∨ ¬ v 58 ∨ v 63 := h.g15.c1959
theorem i1961 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 140 ∨ v 62 ∨ v 64 := h.g15.c1961
theorem i1962 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 140 ∨ v 62 ∨ ¬ v 60 := h.g15.c1962
theorem i1963 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 140 ∨ ¬ v 58 ∨ v 64 := h.g15.c1963
theorem i1965 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 140 ∨ v 62 ∨ v 65 := h.g15.c1965
theorem i1966 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 140 ∨ v 62 ∨ ¬ v 61 := h.g15.c1966
theorem i1969 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ v 63 ∨ v 64 := h.g15.c1969
theorem i1970 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ v 63 ∨ ¬ v 60 := h.g15.c1970
theorem i1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ ¬ v 59 ∨ v 64 := h.g15.c1971
theorem i1972 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 140 ∨ ¬ v 59 ∨ ¬ v 60 := h.g15.c1972
theorem i1974 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 140 ∨ v 63 ∨ ¬ v 61 := h.g15.c1974
theorem i1976 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 140 ∨ ¬ v 59 ∨ ¬ v 61 := h.g16.c1976
theorem i1978 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 140 ∨ v 64 ∨ ¬ v 61 := h.g16.c1978
theorem i1980 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 140 ∨ ¬ v 60 ∨ ¬ v 61 := h.g16.c1980
theorem i1981 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 140 ∨ v 62 := h.g16.c1981
theorem i1982 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 140 ∨ ¬ v 58 := h.g16.c1982
theorem i1983 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 140 ∨ v 63 := h.g16.c1983
theorem i1984 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 140 ∨ ¬ v 59 := h.g16.c1984
theorem i1985 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 140 ∨ v 64 := h.g16.c1985
theorem i1986 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 140 ∨ ¬ v 60 := h.g16.c1986
theorem i1988 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 140 ∨ ¬ v 61 := h.g16.c1988
theorem i1990 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 67 ∨ v 141 := h.g16.c1990
theorem i1991 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 68 ∨ v 141 := h.g16.c1991
theorem i1992 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 69 ∨ v 141 := h.g16.c1992
theorem i1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 141 ∨ v 70 ∨ v 71 := h.g16.c1993
theorem i1994 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ v 141 ∨ v 70 ∨ ¬ v 67 := h.g16.c1994
theorem i1997 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 141 ∨ v 70 ∨ v 72 := h.g16.c1997
theorem i1998 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 141 ∨ v 70 ∨ ¬ v 68 := h.g16.c1998
theorem i1999 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ v 141 ∨ ¬ v 66 ∨ v 72 := h.g16.c1999
theorem i2002 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ v 141 ∨ v 70 ∨ ¬ v 69 := h.g16.c2002
theorem i2005 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ v 71 ∨ v 72 := h.g16.c2005
theorem i2006 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ v 71 ∨ ¬ v 68 := h.g16.c2006
theorem i2007 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ ¬ v 67 ∨ v 72 := h.g16.c2007
theorem i2008 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ v 141 ∨ ¬ v 67 ∨ ¬ v 68 := h.g16.c2008
theorem i2009 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 141 ∨ v 71 ∨ v 73 := h.g16.c2009
theorem i2010 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 141 ∨ v 71 ∨ ¬ v 69 := h.g16.c2010
theorem i2012 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 53 ∨ v 141 ∨ ¬ v 67 ∨ ¬ v 69 := h.g16.c2012
theorem i2014 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 141 ∨ v 72 ∨ ¬ v 69 := h.g16.c2014
theorem i2016 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ v 141 ∨ ¬ v 68 ∨ ¬ v 69 := h.g16.c2016
theorem i2017 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 52 ∨ v 53 ∨ v 141 ∨ v 70 := h.g16.c2017
theorem i2019 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 141 ∨ v 71 := h.g16.c2019
theorem i2020 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 52 ∨ v 53 ∨ v 141 ∨ ¬ v 67 := h.g16.c2020
theorem i2021 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 141 ∨ v 72 := h.g16.c2021
theorem i2022 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 53 ∨ v 141 ∨ ¬ v 68 := h.g16.c2022
theorem i2023 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 141 ∨ v 73 := h.g16.c2023
theorem i2024 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 51 ∨ v 52 ∨ v 141 ∨ ¬ v 69 := h.g16.c2024
theorem i2025 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 61 := h.g16.c2025
theorem i2026 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 := h.g16.c2026
theorem i2027 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61 := h.g16.c2027
theorem i2028 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61 := h.g16.c2028
theorem i2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 := h.g16.c2029
theorem i2030 (v : Nat → Prop) (h : Inputs v) : v 143 ∨ v 144 ∨ v 145 ∨ v 146 := h.g16.c2030
theorem i2034 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 145 := h.g16.c2034
theorem i2035 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 146 := h.g16.c2035
theorem i2036 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 146 := h.g16.c2036
theorem i2037 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ v 58 := h.g16.c2037
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 59 := h.g16.c2038
theorem i2039 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ v 60 := h.g16.c2039
theorem i2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 61 := h.g16.c2040
theorem i2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 := h.g16.c2041
theorem i2042 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 := h.g16.c2042
theorem i2043 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 153 := h.g16.c2043
theorem i2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 154 := h.g16.c2044
theorem i2047 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 154 := h.g16.c2047
theorem i2048 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 153 := h.g16.c2048
theorem i2049 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 154 := h.g16.c2049
theorem i2050 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2050
theorem i2051 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 := h.g16.c2051
theorem i2053 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 154 := h.g16.c2053
theorem i2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 := h.g16.c2054
theorem i2055 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 154 := h.g16.c2055
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2056
theorem i2057 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 := h.g16.c2057
theorem i2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154 := h.g16.c2058
theorem i2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2059
theorem i2060 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 148 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2060
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 := h.g16.c2061
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 := h.g16.c2062
theorem i2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 154 := h.g16.c2063
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 := h.g16.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 154 := h.g16.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2066
theorem i2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 := h.g16.c2067
theorem i2068 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154 := h.g16.c2068
theorem i2069 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2069
theorem i2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2070
theorem i2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 := h.g16.c2071
theorem i2072 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154 := h.g16.c2072
theorem i2073 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2073
theorem i2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2074
theorem i2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 147 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g16.c2075
theorem i2076 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 := h.g17.c2076
theorem i2077 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 := h.g17.c2077
theorem i2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 154 := h.g17.c2078
theorem i2079 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 := h.g17.c2079
theorem i2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 154 := h.g17.c2080
theorem i2081 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2081
theorem i2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 := h.g17.c2082
theorem i2083 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154 := h.g17.c2083
theorem i2084 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2084
theorem i2085 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 149 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2085
theorem i2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 := h.g17.c2086
theorem i2087 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154 := h.g17.c2087
theorem i2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2088
theorem i2089 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2089
theorem i2090 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2090
theorem i2091 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 := h.g17.c2091
theorem i2092 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 154 := h.g17.c2092
theorem i2093 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2093
theorem i2094 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 150 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2094
theorem i2095 (v : Nat → Prop) (h : Inputs v) : ¬ v 149 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2095
theorem i2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ ¬ v 151 ∨ ¬ v 152 ∨ ¬ v 153 ∨ ¬ v 154 := h.g17.c2096
theorem i2097 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 59 ∨ v 60 ∨ v 61 := h.g17.c2097
theorem i2098 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 58 ∨ v 60 ∨ v 61 := h.g17.c2098
theorem i2099 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 58 ∨ v 59 ∨ v 61 := h.g17.c2099
theorem i2100 (v : Nat → Prop) (h : Inputs v) : v 155 ∨ v 58 ∨ v 59 ∨ v 60 := h.g17.c2100
theorem i2101 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 1 ∨ v 147 := h.g17.c2101
theorem i2102 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 2 ∨ v 147 := h.g17.c2102
theorem i2108 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 147 ∨ ¬ v 1 ∨ ¬ v 2 := h.g17.c2108
theorem i2109 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 147 ∨ v 87 ∨ v 89 := h.g17.c2109
theorem i2111 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 147 ∨ ¬ v 1 ∨ v 89 := h.g17.c2111
theorem i2113 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 147 ∨ v 87 ∨ v 90 := h.g17.c2113
theorem i2115 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 147 ∨ ¬ v 1 ∨ v 90 := h.g17.c2115
theorem i2117 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 147 ∨ v 88 ∨ v 89 := h.g17.c2117
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 147 ∨ ¬ v 2 ∨ v 89 := h.g17.c2119
theorem i2123 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 147 ∨ ¬ v 2 ∨ v 90 := h.g17.c2123
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 147 ∨ v 89 ∨ v 90 := h.g17.c2125
theorem i2130 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 60 ∨ v 61 ∨ v 147 ∨ ¬ v 1 := h.g17.c2130
theorem i2132 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 147 ∨ ¬ v 2 := h.g17.c2132
theorem i2133 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 147 ∨ v 89 := h.g17.c2133
theorem i2135 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 147 ∨ v 90 := h.g17.c2135
theorem i2138 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 19 ∨ v 148 := h.g17.c2138
theorem i2139 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 20 ∨ v 148 := h.g17.c2139
theorem i2140 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 21 ∨ v 148 := h.g17.c2140
theorem i2145 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 148 ∨ v 22 ∨ v 24 := h.g17.c2145
theorem i2147 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 148 ∨ ¬ v 18 ∨ v 24 := h.g17.c2147
theorem i2149 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 148 ∨ v 22 ∨ v 25 := h.g17.c2149
theorem i2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 18 ∨ v 25 := h.g17.c2151
theorem i2153 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ v 23 ∨ v 24 := h.g17.c2153
theorem i2154 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ v 23 ∨ ¬ v 20 := h.g17.c2154
theorem i2155 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ ¬ v 19 ∨ v 24 := h.g17.c2155
theorem i2156 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 148 ∨ ¬ v 19 ∨ ¬ v 20 := h.g17.c2156
theorem i2157 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ v 23 ∨ v 25 := h.g17.c2157
theorem i2158 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ v 23 ∨ ¬ v 21 := h.g17.c2158
theorem i2159 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 19 ∨ v 25 := h.g17.c2159
theorem i2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 19 ∨ ¬ v 21 := h.g17.c2160
theorem i2161 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 148 ∨ v 24 ∨ v 25 := h.g17.c2161
theorem i2162 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 148 ∨ v 24 ∨ ¬ v 21 := h.g17.c2162
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 148 ∨ ¬ v 20 ∨ v 25 := h.g17.c2163
theorem i2167 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 148 ∨ v 23 := h.g17.c2167
theorem i2168 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 148 ∨ ¬ v 19 := h.g17.c2168
theorem i2169 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 148 ∨ v 24 := h.g17.c2169
theorem i2170 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 148 ∨ ¬ v 20 := h.g17.c2170
theorem i2171 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 148 ∨ v 25 := h.g17.c2171
theorem i2172 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 148 ∨ ¬ v 21 := h.g17.c2172
theorem i2174 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 27 ∨ v 149 := h.g17.c2174
theorem i2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 28 ∨ v 149 := h.g17.c2175
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 29 ∨ v 149 := h.g17.c2176
theorem i2177 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 149 ∨ v 30 ∨ v 31 := h.g17.c2177
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 149 ∨ ¬ v 26 ∨ v 31 := h.g17.c2179
theorem i2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 149 ∨ v 30 ∨ v 32 := h.g17.c2181
theorem i2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 149 ∨ ¬ v 26 ∨ v 32 := h.g17.c2183
theorem i2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 26 ∨ v 33 := h.g17.c2187
theorem i2189 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 149 ∨ v 31 ∨ v 32 := h.g17.c2189
theorem i2190 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 149 ∨ v 31 ∨ ¬ v 28 := h.g17.c2190
theorem i2191 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 149 ∨ ¬ v 27 ∨ v 32 := h.g17.c2191
theorem i2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ v 31 ∨ v 33 := h.g17.c2193
theorem i2194 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ v 31 ∨ ¬ v 29 := h.g17.c2194
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 27 ∨ v 33 := h.g17.c2195
theorem i2196 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 27 ∨ ¬ v 29 := h.g17.c2196
theorem i2197 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 149 ∨ v 32 ∨ v 33 := h.g17.c2197
theorem i2198 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 149 ∨ v 32 ∨ ¬ v 29 := h.g18.c2198
theorem i2199 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 149 ∨ ¬ v 28 ∨ v 33 := h.g18.c2199
theorem i2203 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 149 ∨ v 31 := h.g18.c2203
theorem i2204 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 149 ∨ ¬ v 27 := h.g18.c2204
theorem i2205 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 149 ∨ v 32 := h.g18.c2205
theorem i2206 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 149 ∨ ¬ v 28 := h.g18.c2206
theorem i2207 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 149 ∨ v 33 := h.g18.c2207
theorem i2208 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 149 ∨ ¬ v 29 := h.g18.c2208
theorem i2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 35 ∨ v 150 := h.g18.c2210
theorem i2211 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 36 ∨ v 150 := h.g18.c2211
theorem i2212 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 37 ∨ v 150 := h.g18.c2212
theorem i2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 150 ∨ v 38 ∨ v 40 := h.g18.c2217
theorem i2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 150 ∨ ¬ v 34 ∨ v 40 := h.g18.c2219
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 150 ∨ v 38 ∨ v 41 := h.g18.c2221
theorem i2223 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 34 ∨ v 41 := h.g18.c2223
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 150 ∨ v 39 ∨ v 40 := h.g18.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 150 ∨ v 39 ∨ ¬ v 36 := h.g18.c2226
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 150 ∨ ¬ v 35 ∨ v 40 := h.g18.c2227
theorem i2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ v 39 ∨ v 41 := h.g18.c2229
theorem i2230 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ v 39 ∨ ¬ v 37 := h.g18.c2230
theorem i2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 35 ∨ v 41 := h.g18.c2231
theorem i2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 35 ∨ ¬ v 37 := h.g18.c2232
theorem i2233 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ v 40 ∨ v 41 := h.g18.c2233
theorem i2234 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ v 40 ∨ ¬ v 37 := h.g18.c2234
theorem i2235 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 36 ∨ v 41 := h.g18.c2235
theorem i2236 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 150 ∨ ¬ v 36 ∨ ¬ v 37 := h.g18.c2236
theorem i2239 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 150 ∨ v 39 := h.g18.c2239
theorem i2241 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 150 ∨ v 40 := h.g18.c2241
theorem i2242 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 150 ∨ ¬ v 36 := h.g18.c2242
theorem i2243 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 150 ∨ v 41 := h.g18.c2243
theorem i2244 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 150 ∨ ¬ v 37 := h.g18.c2244
theorem i2246 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 43 ∨ v 151 := h.g18.c2246
theorem i2247 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 44 ∨ v 151 := h.g18.c2247
theorem i2248 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 45 ∨ v 151 := h.g18.c2248
theorem i2249 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 151 ∨ v 46 ∨ v 47 := h.g18.c2249
theorem i2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 151 ∨ ¬ v 42 ∨ v 47 := h.g18.c2251
theorem i2252 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 151 ∨ ¬ v 42 ∨ ¬ v 43 := h.g18.c2252
theorem i2254 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 151 ∨ v 46 ∨ ¬ v 44 := h.g18.c2254
theorem i2255 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 151 ∨ ¬ v 42 ∨ v 48 := h.g18.c2255
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 151 ∨ v 46 ∨ v 49 := h.g18.c2257
theorem i2259 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 42 ∨ v 49 := h.g18.c2259
theorem i2260 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 42 ∨ ¬ v 45 := h.g18.c2260
theorem i2261 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ v 47 ∨ v 48 := h.g18.c2261
theorem i2262 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ v 47 ∨ ¬ v 44 := h.g18.c2262
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ ¬ v 43 ∨ v 48 := h.g18.c2263
theorem i2264 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 151 ∨ ¬ v 43 ∨ ¬ v 44 := h.g18.c2264
theorem i2265 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ v 47 ∨ v 49 := h.g18.c2265
theorem i2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ v 47 ∨ ¬ v 45 := h.g18.c2266
theorem i2267 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 43 ∨ v 49 := h.g18.c2267
theorem i2268 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 43 ∨ ¬ v 45 := h.g18.c2268
theorem i2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ v 48 ∨ v 49 := h.g18.c2269
theorem i2270 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ v 48 ∨ ¬ v 45 := h.g18.c2270
theorem i2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 44 ∨ v 49 := h.g18.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 151 ∨ ¬ v 44 ∨ ¬ v 45 := h.g18.c2272
theorem i2275 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 151 ∨ v 47 := h.g18.c2275
theorem i2276 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 151 ∨ ¬ v 43 := h.g18.c2276
theorem i2277 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 151 ∨ v 48 := h.g18.c2277
theorem i2278 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 151 ∨ ¬ v 44 := h.g18.c2278
theorem i2279 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 151 ∨ v 49 := h.g18.c2279
theorem i2280 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 151 ∨ ¬ v 45 := h.g18.c2280
theorem i2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 51 ∨ v 152 := h.g18.c2282
theorem i2283 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 52 ∨ v 152 := h.g18.c2283
theorem i2284 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 53 ∨ v 152 := h.g18.c2284
theorem i2289 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 152 ∨ v 54 ∨ v 56 := h.g18.c2289
theorem i2290 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ v 152 ∨ v 54 ∨ ¬ v 52 := h.g18.c2290
theorem i2293 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 152 ∨ v 54 ∨ v 57 := h.g18.c2293
theorem i2294 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 152 ∨ v 54 ∨ ¬ v 53 := h.g18.c2294
theorem i2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 50 ∨ v 57 := h.g18.c2295
theorem i2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ v 55 ∨ v 56 := h.g18.c2297
theorem i2298 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ v 55 ∨ ¬ v 52 := h.g18.c2298
theorem i2299 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ ¬ v 51 ∨ v 56 := h.g18.c2299
theorem i2300 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 152 ∨ ¬ v 51 ∨ ¬ v 52 := h.g18.c2300
theorem i2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ v 55 ∨ v 57 := h.g18.c2301
theorem i2302 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ v 55 ∨ ¬ v 53 := h.g18.c2302
theorem i2303 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 51 ∨ v 57 := h.g18.c2303
theorem i2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 51 ∨ ¬ v 53 := h.g18.c2304
theorem i2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ v 56 ∨ v 57 := h.g18.c2305
theorem i2306 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ v 56 ∨ ¬ v 53 := h.g18.c2306
theorem i2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 52 ∨ v 57 := h.g18.c2307
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 152 ∨ ¬ v 52 ∨ ¬ v 53 := h.g18.c2308
theorem i2311 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 152 ∨ v 55 := h.g19.c2311
theorem i2312 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 152 ∨ ¬ v 51 := h.g19.c2312
theorem i2313 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 152 ∨ v 56 := h.g19.c2313
theorem i2314 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 152 ∨ ¬ v 52 := h.g19.c2314
theorem i2315 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 152 ∨ v 57 := h.g19.c2315
theorem i2316 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 152 ∨ ¬ v 53 := h.g19.c2316
theorem i2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 67 ∨ v 154 := h.g19.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 68 ∨ v 154 := h.g19.c2319
theorem i2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 69 ∨ v 154 := h.g19.c2320
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ v 154 ∨ v 70 ∨ v 71 := h.g19.c2321
theorem i2333 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 154 ∨ v 71 ∨ v 72 := h.g19.c2333
theorem i2334 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 154 ∨ v 71 ∨ ¬ v 68 := h.g19.c2334
theorem i2335 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ v 154 ∨ ¬ v 67 ∨ v 72 := h.g19.c2335
theorem i2338 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 154 ∨ v 71 ∨ ¬ v 69 := h.g19.c2338
theorem i2340 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ v 154 ∨ ¬ v 67 ∨ ¬ v 69 := h.g19.c2340
theorem i2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 154 ∨ v 72 ∨ ¬ v 69 := h.g19.c2342
theorem i2344 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ v 154 ∨ ¬ v 68 ∨ ¬ v 69 := h.g19.c2344
theorem i2345 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 60 ∨ v 61 ∨ v 154 ∨ v 70 := h.g19.c2345
theorem i2347 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 60 ∨ v 61 ∨ v 154 ∨ v 71 := h.g19.c2347
theorem i2349 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 154 ∨ v 72 := h.g19.c2349
theorem i2350 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 61 ∨ v 154 ∨ ¬ v 68 := h.g19.c2350
theorem i2351 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 154 ∨ v 73 := h.g19.c2351
theorem i2352 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 59 ∨ v 60 ∨ v 154 ∨ ¬ v 69 := h.g19.c2352
theorem i2353 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 69 := h.g19.c2353
theorem i2354 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 68 := h.g19.c2354
theorem i2355 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 69 := h.g19.c2355
theorem i2356 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ ¬ v 69 := h.g19.c2356
theorem i2357 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ ¬ v 69 := h.g19.c2357
theorem i2358 (v : Nat → Prop) (h : Inputs v) : v 156 ∨ v 157 ∨ v 158 ∨ v 159 := h.g19.c2358
theorem i2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 159 := h.g19.c2361
theorem i2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 158 := h.g19.c2362
theorem i2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 159 := h.g19.c2363
theorem i2364 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 159 := h.g19.c2364
theorem i2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ v 66 := h.g19.c2365
theorem i2366 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ v 67 := h.g19.c2366
theorem i2367 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 68 := h.g19.c2367
theorem i2368 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ v 69 := h.g19.c2368
theorem i2369 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 := h.g19.c2369
theorem i2370 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 := h.g19.c2370
theorem i2376 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2376
theorem i2378 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2378
theorem i2379 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 := h.g19.c2379
theorem i2380 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 := h.g19.c2380
theorem i2382 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2382
theorem i2384 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2384
theorem i2385 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2385
theorem i2387 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2387
theorem i2388 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 161 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2388
theorem i2389 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 := h.g19.c2389
theorem i2390 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 := h.g19.c2390
theorem i2392 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2392
theorem i2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2394
theorem i2395 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2395
theorem i2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2397
theorem i2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 162 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2398
theorem i2399 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2399
theorem i2401 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2401
theorem i2402 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2402
theorem i2403 (v : Nat → Prop) (h : Inputs v) : ¬ v 160 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2403
theorem i2404 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 := h.g19.c2404
theorem i2405 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 := h.g19.c2405
theorem i2407 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2407
theorem i2408 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 167 := h.g19.c2408
theorem i2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2409
theorem i2410 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2410
theorem i2411 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 167 := h.g19.c2411
theorem i2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2412
theorem i2413 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 162 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2413
theorem i2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2414
theorem i2416 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2416
theorem i2417 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2417
theorem i2418 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2418
theorem i2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 := h.g19.c2419
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 167 := h.g19.c2420
theorem i2421 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2421
theorem i2422 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2422
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 162 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2423
theorem i2424 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 164 ∨ ¬ v 165 ∨ ¬ v 166 ∨ ¬ v 167 := h.g19.c2424
theorem i2425 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 67 ∨ v 68 ∨ v 69 := h.g19.c2425
theorem i2426 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 66 ∨ v 68 ∨ v 69 := h.g19.c2426
theorem i2427 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 66 ∨ v 67 ∨ v 69 := h.g20.c2427
theorem i2428 (v : Nat → Prop) (h : Inputs v) : v 168 ∨ v 66 ∨ v 67 ∨ v 68 := h.g20.c2428
theorem i2429 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 1 ∨ v 160 := h.g20.c2429
theorem i2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 2 ∨ v 160 := h.g20.c2430
theorem i2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 67 ∨ v 160 ∨ ¬ v 1 ∨ ¬ v 2 := h.g20.c2436
theorem i2439 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ v 160 ∨ ¬ v 1 ∨ v 89 := h.g20.c2439
theorem i2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 160 ∨ ¬ v 1 ∨ v 90 := h.g20.c2443
theorem i2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 160 ∨ ¬ v 2 ∨ v 89 := h.g20.c2447
theorem i2449 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 160 ∨ v 88 ∨ v 90 := h.g20.c2449
theorem i2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 160 ∨ ¬ v 2 ∨ v 90 := h.g20.c2451
theorem i2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 160 ∨ v 89 ∨ v 90 := h.g20.c2453
theorem i2460 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 160 ∨ ¬ v 2 := h.g20.c2460
theorem i2461 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 160 ∨ v 89 := h.g20.c2461
theorem i2463 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 160 ∨ v 90 := h.g20.c2463
theorem i2466 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 19 ∨ v 161 := h.g20.c2466
theorem i2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 20 ∨ v 161 := h.g20.c2467
theorem i2468 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 21 ∨ v 161 := h.g20.c2468
theorem i2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ v 161 ∨ ¬ v 18 ∨ v 24 := h.g20.c2475
theorem i2477 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 161 ∨ v 22 ∨ v 25 := h.g20.c2477
theorem i2479 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 161 ∨ ¬ v 18 ∨ v 25 := h.g20.c2479
theorem i2481 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 161 ∨ v 23 ∨ v 24 := h.g20.c2481
theorem i2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 161 ∨ ¬ v 19 ∨ v 24 := h.g20.c2483
theorem i2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 161 ∨ v 23 ∨ v 25 := h.g20.c2485
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 161 ∨ ¬ v 19 ∨ v 25 := h.g20.c2487
theorem i2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 161 ∨ v 24 ∨ v 25 := h.g20.c2489
theorem i2490 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 161 ∨ v 24 ∨ ¬ v 21 := h.g20.c2490
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 161 ∨ ¬ v 20 ∨ v 25 := h.g20.c2491
theorem i2495 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 161 ∨ v 23 := h.g20.c2495
theorem i2497 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 161 ∨ v 24 := h.g20.c2497
theorem i2498 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 161 ∨ ¬ v 20 := h.g20.c2498
theorem i2499 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 161 ∨ v 25 := h.g20.c2499
theorem i2500 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 161 ∨ ¬ v 21 := h.g20.c2500
theorem i2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 27 ∨ v 162 := h.g20.c2502
theorem i2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 28 ∨ v 162 := h.g20.c2503
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 29 ∨ v 162 := h.g20.c2504
theorem i2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ v 162 ∨ v 30 ∨ v 32 := h.g20.c2509
theorem i2511 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ v 162 ∨ ¬ v 26 ∨ v 32 := h.g20.c2511
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 26 ∨ v 33 := h.g20.c2515
theorem i2517 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 162 ∨ v 31 ∨ v 32 := h.g20.c2517
theorem i2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 162 ∨ v 31 ∨ ¬ v 28 := h.g20.c2518
theorem i2519 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 162 ∨ ¬ v 27 ∨ v 32 := h.g20.c2519
theorem i2521 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 162 ∨ v 31 ∨ v 33 := h.g20.c2521
theorem i2522 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 162 ∨ v 31 ∨ ¬ v 29 := h.g20.c2522
theorem i2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 27 ∨ v 33 := h.g20.c2523
theorem i2525 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ v 32 ∨ v 33 := h.g20.c2525
theorem i2526 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ v 32 ∨ ¬ v 29 := h.g20.c2526
theorem i2527 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 28 ∨ v 33 := h.g20.c2527
theorem i2528 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 162 ∨ ¬ v 28 ∨ ¬ v 29 := h.g20.c2528
theorem i2532 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 162 ∨ ¬ v 27 := h.g20.c2532
theorem i2533 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 162 ∨ v 32 := h.g20.c2533
theorem i2534 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 162 ∨ ¬ v 28 := h.g20.c2534
theorem i2535 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 162 ∨ v 33 := h.g20.c2535
theorem i2536 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 162 ∨ ¬ v 29 := h.g20.c2536
theorem i2538 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 35 ∨ v 163 := h.g20.c2538
theorem i2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 36 ∨ v 163 := h.g20.c2539
theorem i2540 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 37 ∨ v 163 := h.g20.c2540
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 163 ∨ v 38 ∨ v 41 := h.g20.c2549
theorem i2554 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 163 ∨ v 39 ∨ ¬ v 36 := h.g20.c2554
theorem i2555 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 163 ∨ ¬ v 35 ∨ v 40 := h.g20.c2555
theorem i2557 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 163 ∨ v 39 ∨ v 41 := h.g20.c2557
theorem i2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 163 ∨ v 39 ∨ ¬ v 37 := h.g20.c2558
theorem i2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ v 40 ∨ v 41 := h.g20.c2561
theorem i2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ v 40 ∨ ¬ v 37 := h.g20.c2562
theorem i2563 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ ¬ v 36 ∨ v 41 := h.g20.c2563
theorem i2564 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 163 ∨ ¬ v 36 ∨ ¬ v 37 := h.g20.c2564
theorem i2567 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 163 ∨ v 39 := h.g20.c2567
theorem i2569 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 163 ∨ v 40 := h.g20.c2569
theorem i2570 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 163 ∨ ¬ v 36 := h.g20.c2570
theorem i2571 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 163 ∨ v 41 := h.g20.c2571
theorem i2572 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 163 ∨ ¬ v 37 := h.g20.c2572
theorem i2574 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 43 ∨ v 164 := h.g20.c2574
theorem i2575 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 44 ∨ v 164 := h.g20.c2575
theorem i2576 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 45 ∨ v 164 := h.g20.c2576
theorem i2583 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 68 ∨ v 164 ∨ ¬ v 42 ∨ v 48 := h.g20.c2583
theorem i2587 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 42 ∨ v 49 := h.g20.c2587
theorem i2588 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 42 ∨ ¬ v 45 := h.g20.c2588
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 164 ∨ v 47 ∨ v 48 := h.g20.c2589
theorem i2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 164 ∨ v 47 ∨ ¬ v 44 := h.g20.c2590
theorem i2591 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 164 ∨ ¬ v 43 ∨ v 48 := h.g20.c2591
theorem i2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 164 ∨ v 47 ∨ v 49 := h.g20.c2593
theorem i2595 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 43 ∨ v 49 := h.g21.c2595
theorem i2596 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 43 ∨ ¬ v 45 := h.g21.c2596
theorem i2597 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 164 ∨ v 48 ∨ v 49 := h.g21.c2597
theorem i2598 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 164 ∨ v 48 ∨ ¬ v 45 := h.g21.c2598
theorem i2599 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 164 ∨ ¬ v 44 ∨ v 49 := h.g21.c2599
theorem i2602 (v : Nat → Prop) (h : Inputs v) : v 67 ∨ v 68 ∨ v 69 ∨ v 164 ∨ ¬ v 42 := h.g21.c2602
theorem i2603 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 164 ∨ v 47 := h.g21.c2603
theorem i2605 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 164 ∨ v 48 := h.g21.c2605
theorem i2606 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 164 ∨ ¬ v 44 := h.g21.c2606
theorem i2607 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 164 ∨ v 49 := h.g21.c2607
theorem i2608 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 164 ∨ ¬ v 45 := h.g21.c2608
theorem i2610 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 51 ∨ v 165 := h.g21.c2610
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 52 ∨ v 165 := h.g21.c2611
theorem i2612 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 53 ∨ v 165 := h.g21.c2612
theorem i2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 67 ∨ v 165 ∨ ¬ v 50 ∨ ¬ v 51 := h.g21.c2616
theorem i2621 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 165 ∨ v 54 ∨ v 57 := h.g21.c2621
theorem i2623 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 50 ∨ v 57 := h.g21.c2623
theorem i2627 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 165 ∨ ¬ v 51 ∨ v 56 := h.g21.c2627
theorem i2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 51 ∨ v 57 := h.g21.c2631
theorem i2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 51 ∨ ¬ v 53 := h.g21.c2632
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ v 56 ∨ v 57 := h.g21.c2633
theorem i2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ v 56 ∨ ¬ v 53 := h.g21.c2634
theorem i2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 52 ∨ v 57 := h.g21.c2635
theorem i2636 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 165 ∨ ¬ v 52 ∨ ¬ v 53 := h.g21.c2636
theorem i2639 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 165 ∨ v 55 := h.g21.c2639
theorem i2640 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 165 ∨ ¬ v 51 := h.g21.c2640
theorem i2641 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 165 ∨ v 56 := h.g21.c2641
theorem i2642 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 165 ∨ ¬ v 52 := h.g21.c2642
theorem i2643 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 165 ∨ v 57 := h.g21.c2643
theorem i2644 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 165 ∨ ¬ v 53 := h.g21.c2644
theorem i2646 (v : Nat → Prop) (h : Inputs v) : ¬ v 157 ∨ ¬ v 59 ∨ v 166 := h.g21.c2646
theorem i2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ ¬ v 60 ∨ v 166 := h.g21.c2647
theorem i2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 159 ∨ ¬ v 61 ∨ v 166 := h.g21.c2648
theorem i2657 (v : Nat → Prop) (h : Inputs v) : ¬ v 66 ∨ ¬ v 69 ∨ v 166 ∨ v 62 ∨ v 65 := h.g21.c2657
theorem i2663 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 68 ∨ v 166 ∨ ¬ v 59 ∨ v 64 := h.g21.c2663
theorem i2667 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 59 ∨ v 65 := h.g21.c2667
theorem i2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 67 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 59 ∨ ¬ v 61 := h.g21.c2668
theorem i2670 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 166 ∨ v 64 ∨ ¬ v 61 := h.g21.c2670
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 60 ∨ v 65 := h.g21.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 68 ∨ ¬ v 69 ∨ v 166 ∨ ¬ v 60 ∨ ¬ v 61 := h.g21.c2672
theorem i2676 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 68 ∨ v 69 ∨ v 166 ∨ ¬ v 59 := h.g21.c2676
theorem i2677 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 166 ∨ v 64 := h.g21.c2677
theorem i2678 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 69 ∨ v 166 ∨ ¬ v 60 := h.g21.c2678
theorem i2679 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 166 ∨ v 65 := h.g21.c2679
theorem i2680 (v : Nat → Prop) (h : Inputs v) : v 66 ∨ v 67 ∨ v 68 ∨ v 166 ∨ ¬ v 61 := h.g21.c2680
theorem i2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 103 := h.g21.c2688
theorem i2689 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 116 := h.g21.c2689
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 129 := h.g21.c2690
theorem i2691 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 142 := h.g21.c2691
theorem i2692 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 155 := h.g21.c2692
theorem i2693 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 168 := h.g21.c2693
theorem i2694 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 116 := h.g21.c2694
theorem i2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 129 := h.g21.c2695
theorem i2696 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 142 := h.g21.c2696
theorem i2697 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 155 := h.g21.c2697
theorem i2698 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 168 := h.g21.c2698
theorem i2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 129 := h.g21.c2699
theorem i2700 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 142 := h.g21.c2700
theorem i2701 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 155 := h.g21.c2701
theorem i2702 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 168 := h.g21.c2702
theorem i2703 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 142 := h.g21.c2703
theorem i2704 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 155 := h.g21.c2704
theorem i2705 (v : Nat → Prop) (h : Inputs v) : ¬ v 129 ∨ ¬ v 168 := h.g21.c2705
theorem i2706 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 155 := h.g21.c2706
theorem i2707 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ ¬ v 168 := h.g21.c2707
theorem i2708 (v : Nat → Prop) (h : Inputs v) : ¬ v 155 ∨ ¬ v 168 := h.g21.c2708
theorem i2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 104 := h.g21.c2709
theorem i2710 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 117 := h.g21.c2710
theorem i2711 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 130 := h.g21.c2711
theorem i2713 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 156 := h.g21.c2713
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 74 ∨ ¬ v 117 ∨ ¬ v 130 := h.g21.c2718
theorem i2728 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 91 ∨ ¬ v 117 ∨ ¬ v 130 := h.g21.c2728
theorem i2740 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 143 := h.g21.c2740
theorem i2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 156 := h.g21.c2741
theorem i2743 (v : Nat → Prop) (h : Inputs v) : ¬ v 5 ∨ ¬ v 130 ∨ ¬ v 143 ∨ ¬ v 156 := h.g21.c2743
theorem i2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 := h.g21.c2780
theorem i2782 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 70 := h.g21.c2782
theorem i2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 := h.g21.c2783
theorem i2786 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62 := h.g21.c2786
theorem i2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 := h.g21.c2789
theorem i2792 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2792
theorem i2796 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 70 := h.g22.c2796
theorem i2798 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 22 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2798
theorem i2799 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 := h.g22.c2799
theorem i2800 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62 := h.g22.c2800
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 70 := h.g22.c2801
theorem i2802 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2802
theorem i2804 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2804
theorem i2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2805
theorem i2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 70 := h.g22.c2806
theorem i2807 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2807
theorem i2808 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2808
theorem i2809 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2809
theorem i2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2812
theorem i2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2813
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62 := h.g22.c2815
theorem i2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 70 := h.g22.c2818
theorem i2819 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2819
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2820
theorem i2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2824
theorem i2826 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2826
theorem i2828 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2828
theorem i2829 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 := h.g22.c2829
theorem i2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 70 := h.g22.c2830
theorem i2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2831
theorem i2832 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2832
theorem i2833 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2833
theorem i2834 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 46 ∨ ¬ v 54 ∨ ¬ v 62 ∨ ¬ v 70 := h.g22.c2834
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 157 := h.g22.c2889
theorem i2900 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 144 := h.g22.c2900
theorem i2904 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 157 := h.g22.c2904
theorem i2942 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 71 := h.g22.c2942
theorem i2944 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 71 := h.g22.c2944
theorem i2949 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 31 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71 := h.g22.c2949
theorem i2953 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 39 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71 := h.g22.c2953
theorem i2954 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 47 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71 := h.g22.c2954
theorem i2955 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 55 ∨ ¬ v 63 := h.g22.c2955
theorem i2957 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 63 ∨ ¬ v 71 := h.g22.c2957
theorem i2960 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 55 ∨ ¬ v 63 ∨ ¬ v 71 := h.g22.c2960
theorem i2996 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 119 := h.g22.c2996
theorem i2997 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 132 := h.g22.c2997
theorem i2998 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 145 := h.g22.c2998
theorem i2999 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 158 := h.g22.c2999
theorem i3000 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 119 ∨ ¬ v 132 := h.g22.c3000
theorem i3001 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 119 ∨ ¬ v 145 := h.g22.c3001
theorem i3003 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 132 ∨ ¬ v 145 := h.g22.c3003
theorem i3005 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 145 ∨ ¬ v 158 := h.g22.c3005
theorem i3012 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145 := h.g22.c3012
theorem i3015 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158 := h.g22.c3015
theorem i3016 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 119 ∨ ¬ v 132 := h.g22.c3016
theorem i3017 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 119 ∨ ¬ v 145 := h.g22.c3017
theorem i3019 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 132 ∨ ¬ v 145 := h.g22.c3019
theorem i3020 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 132 ∨ ¬ v 158 := h.g22.c3020
theorem i3021 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 145 ∨ ¬ v 158 := h.g22.c3021
theorem i3022 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145 := h.g22.c3022
theorem i3025 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158 := h.g22.c3025
theorem i3026 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145 := h.g22.c3026
theorem i3029 (v : Nat → Prop) (h : Inputs v) : ¬ v 106 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158 := h.g22.c3029
theorem i3030 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 158 := h.g22.c3030
theorem i3033 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 64 := h.g22.c3033
theorem i3036 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 48 ∨ ¬ v 64 := h.g22.c3036
theorem i3042 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 64 := h.g22.c3042
theorem i3043 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 72 := h.g22.c3043
theorem i3044 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 := h.g22.c3044
theorem i3046 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3046
theorem i3047 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 := h.g22.c3047
theorem i3048 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 72 := h.g22.c3048
theorem i3049 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3049
theorem i3050 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 24 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3050
theorem i3054 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 := h.g22.c3054
theorem i3056 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3056
theorem i3061 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 := h.g22.c3061
theorem i3063 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3063
theorem i3064 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3064
theorem i3065 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3065
theorem i3071 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3071
theorem i3075 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 32 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3075
theorem i3076 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 := h.g22.c3076
theorem i3078 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3078
theorem i3079 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g22.c3079
theorem i3080 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g23.c3080
theorem i3084 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 40 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g23.c3084
theorem i3086 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 48 ∨ ¬ v 56 ∨ ¬ v 64 ∨ ¬ v 72 := h.g23.c3086
theorem i3125 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 159 := h.g23.c3125
theorem i3137 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 107 ∨ ¬ v 146 ∨ ¬ v 159 := h.g23.c3137
theorem i3144 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 120 ∨ ¬ v 159 := h.g23.c3144
theorem i3147 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 146 ∨ ¬ v 159 := h.g23.c3147
theorem i3155 (v : Nat → Prop) (h : Inputs v) : ¬ v 107 ∨ ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 159 := h.g23.c3155
theorem i3156 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 159 := h.g23.c3156
theorem i3171 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 73 := h.g23.c3171
theorem i3173 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 65 := h.g23.c3173
theorem i3175 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 65 ∨ ¬ v 73 := h.g23.c3175
theorem i3189 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 65 ∨ ¬ v 73 := h.g23.c3189
theorem i3191 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 65 ∨ ¬ v 73 := h.g23.c3191
theorem i3220 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 30 ∨ ¬ v 31 := h.g23.c3220
theorem i3221 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 38 ∨ ¬ v 39 := h.g23.c3221
theorem i3223 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 54 ∨ ¬ v 55 := h.g23.c3223
theorem i3224 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 62 ∨ ¬ v 63 := h.g23.c3224
theorem i3225 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 70 ∨ ¬ v 71 := h.g23.c3225
theorem i3226 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 38 ∨ ¬ v 39 := h.g23.c3226
theorem i3228 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 54 ∨ ¬ v 55 := h.g23.c3228
theorem i3229 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 62 ∨ ¬ v 63 := h.g23.c3229
theorem i3230 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 70 ∨ ¬ v 71 := h.g23.c3230
theorem i3231 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 46 ∨ ¬ v 47 := h.g23.c3231
theorem i3232 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 54 ∨ ¬ v 55 := h.g23.c3232
theorem i3233 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 62 ∨ ¬ v 63 := h.g23.c3233
theorem i3234 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 70 ∨ ¬ v 71 := h.g23.c3234
theorem i3235 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 54 ∨ ¬ v 55 := h.g23.c3235
theorem i3236 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 62 ∨ ¬ v 63 := h.g23.c3236
theorem i3237 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 70 ∨ ¬ v 71 := h.g23.c3237
theorem i3238 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 62 ∨ ¬ v 63 := h.g23.c3238
theorem i3239 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 55 ∨ ¬ v 70 ∨ ¬ v 71 := h.g23.c3239
theorem i3240 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 63 ∨ ¬ v 70 ∨ ¬ v 71 := h.g23.c3240
theorem i3241 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 22 ∨ ¬ v 24 := h.g23.c3241
theorem i3242 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 30 ∨ ¬ v 32 := h.g23.c3242
theorem i3243 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 38 ∨ ¬ v 40 := h.g23.c3243
theorem i3244 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 46 ∨ ¬ v 48 := h.g23.c3244
theorem i3245 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 54 ∨ ¬ v 56 := h.g23.c3245
theorem i3246 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 62 ∨ ¬ v 64 := h.g23.c3246
theorem i3247 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 89 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3247
theorem i3248 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 32 := h.g23.c3248
theorem i3249 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 38 ∨ ¬ v 40 := h.g23.c3249
theorem i3250 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 46 ∨ ¬ v 48 := h.g23.c3250
theorem i3251 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 54 ∨ ¬ v 56 := h.g23.c3251
theorem i3252 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 62 ∨ ¬ v 64 := h.g23.c3252
theorem i3253 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3253
theorem i3254 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 40 := h.g23.c3254
theorem i3255 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 46 ∨ ¬ v 48 := h.g23.c3255
theorem i3256 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 54 ∨ ¬ v 56 := h.g23.c3256
theorem i3257 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 62 ∨ ¬ v 64 := h.g23.c3257
theorem i3258 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3258
theorem i3259 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 48 := h.g23.c3259
theorem i3260 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 54 ∨ ¬ v 56 := h.g23.c3260
theorem i3261 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 62 ∨ ¬ v 64 := h.g23.c3261
theorem i3262 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3262
theorem i3263 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 56 := h.g23.c3263
theorem i3264 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 62 ∨ ¬ v 64 := h.g23.c3264
theorem i3265 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3265
theorem i3266 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 62 ∨ ¬ v 64 := h.g23.c3266
theorem i3267 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 56 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3267
theorem i3268 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 64 ∨ ¬ v 70 ∨ ¬ v 72 := h.g23.c3268
theorem i3269 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 22 ∨ ¬ v 25 := h.g23.c3269
theorem i3270 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 30 ∨ ¬ v 33 := h.g23.c3270
theorem i3272 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 46 ∨ ¬ v 49 := h.g23.c3272
theorem i3273 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 54 ∨ ¬ v 57 := h.g23.c3273
theorem i3274 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 62 ∨ ¬ v 65 := h.g23.c3274
theorem i3275 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 90 ∨ ¬ v 70 ∨ ¬ v 73 := h.g23.c3275
theorem i3276 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 30 ∨ ¬ v 33 := h.g23.c3276
theorem i3277 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 38 ∨ ¬ v 41 := h.g23.c3277
theorem i3278 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 46 ∨ ¬ v 49 := h.g23.c3278
theorem i3279 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 54 ∨ ¬ v 57 := h.g23.c3279
theorem i3280 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 62 ∨ ¬ v 65 := h.g23.c3280
theorem i3281 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 25 ∨ ¬ v 70 ∨ ¬ v 73 := h.g23.c3281
theorem i3282 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 41 := h.g23.c3282
theorem i3283 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 49 := h.g23.c3283
theorem i3284 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 54 ∨ ¬ v 57 := h.g23.c3284
theorem i3285 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 62 ∨ ¬ v 65 := h.g23.c3285
theorem i3286 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 33 ∨ ¬ v 70 ∨ ¬ v 73 := h.g23.c3286
theorem i3287 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 49 := h.g23.c3287
theorem i3288 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 54 ∨ ¬ v 57 := h.g23.c3288
theorem i3289 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 62 ∨ ¬ v 65 := h.g24.c3289
theorem i3290 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 70 ∨ ¬ v 73 := h.g24.c3290
theorem i3291 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 57 := h.g24.c3291
theorem i3292 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 62 ∨ ¬ v 65 := h.g24.c3292
theorem i3293 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 70 ∨ ¬ v 73 := h.g24.c3293
theorem i3294 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 57 ∨ ¬ v 62 ∨ ¬ v 65 := h.g24.c3294
theorem i3295 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 57 ∨ ¬ v 70 ∨ ¬ v 73 := h.g24.c3295
theorem i3296 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 65 ∨ ¬ v 70 ∨ ¬ v 73 := h.g24.c3296
theorem i3298 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 30 ∨ ¬ v 11 := h.g24.c3298
theorem i3300 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 46 ∨ ¬ v 13 := h.g24.c3300
theorem i3301 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 54 ∨ ¬ v 14 := h.g24.c3301
theorem i3302 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 9 ∨ ¬ v 62 ∨ ¬ v 15 := h.g24.c3302
theorem i3304 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 30 ∨ ¬ v 11 := h.g24.c3304
theorem i3306 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 46 ∨ ¬ v 13 := h.g24.c3306
theorem i3307 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 54 ∨ ¬ v 14 := h.g24.c3307
theorem i3308 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 10 ∨ ¬ v 62 ∨ ¬ v 15 := h.g24.c3308
theorem i3311 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 13 := h.g24.c3311
theorem i3320 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 13 ∨ ¬ v 62 ∨ ¬ v 15 := h.g24.c3320
theorem i3321 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 13 ∨ ¬ v 70 ∨ ¬ v 16 := h.g24.c3321
theorem i3322 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 62 ∨ ¬ v 15 := h.g24.c3322
theorem i3323 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 14 ∨ ¬ v 70 ∨ ¬ v 16 := h.g24.c3323
theorem i3324 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 15 ∨ ¬ v 70 ∨ ¬ v 16 := h.g24.c3324
theorem i3326 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 30 ∨ ¬ v 80 := h.g24.c3326
theorem i3327 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 38 ∨ ¬ v 81 := h.g24.c3327
theorem i3328 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 46 ∨ ¬ v 82 := h.g24.c3328
theorem i3329 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 54 ∨ ¬ v 83 := h.g24.c3329
theorem i3330 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 62 ∨ ¬ v 84 := h.g24.c3330
theorem i3331 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 78 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3331
theorem i3334 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 46 ∨ ¬ v 82 := h.g24.c3334
theorem i3335 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 54 ∨ ¬ v 83 := h.g24.c3335
theorem i3336 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 62 ∨ ¬ v 84 := h.g24.c3336
theorem i3337 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 79 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3337
theorem i3338 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 38 ∨ ¬ v 81 := h.g24.c3338
theorem i3339 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 46 ∨ ¬ v 82 := h.g24.c3339
theorem i3340 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 54 ∨ ¬ v 83 := h.g24.c3340
theorem i3341 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 62 ∨ ¬ v 84 := h.g24.c3341
theorem i3342 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 80 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3342
theorem i3343 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 46 ∨ ¬ v 82 := h.g24.c3343
theorem i3344 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 54 ∨ ¬ v 83 := h.g24.c3344
theorem i3345 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 62 ∨ ¬ v 84 := h.g24.c3345
theorem i3346 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 81 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3346
theorem i3347 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 82 ∨ ¬ v 54 ∨ ¬ v 83 := h.g24.c3347
theorem i3348 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 82 ∨ ¬ v 62 ∨ ¬ v 84 := h.g24.c3348
theorem i3349 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 82 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3349
theorem i3350 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 83 ∨ ¬ v 62 ∨ ¬ v 84 := h.g24.c3350
theorem i3351 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 83 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3351
theorem i3352 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 84 ∨ ¬ v 70 ∨ ¬ v 85 := h.g24.c3352
theorem i3353 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 22 ∨ ¬ v 96 := h.g24.c3353
theorem i3355 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 38 ∨ ¬ v 98 := h.g24.c3355
theorem i3356 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 46 ∨ ¬ v 99 := h.g24.c3356
theorem i3357 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 54 ∨ ¬ v 100 := h.g24.c3357
theorem i3358 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 62 ∨ ¬ v 101 := h.g24.c3358
theorem i3359 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 95 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3359
theorem i3360 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 30 ∨ ¬ v 97 := h.g24.c3360
theorem i3361 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 38 ∨ ¬ v 98 := h.g24.c3361
theorem i3362 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 46 ∨ ¬ v 99 := h.g24.c3362
theorem i3363 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 54 ∨ ¬ v 100 := h.g24.c3363
theorem i3364 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 62 ∨ ¬ v 101 := h.g24.c3364
theorem i3365 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 96 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3365
theorem i3366 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 38 ∨ ¬ v 98 := h.g24.c3366
theorem i3367 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 46 ∨ ¬ v 99 := h.g24.c3367
theorem i3368 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 54 ∨ ¬ v 100 := h.g24.c3368
theorem i3369 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 62 ∨ ¬ v 101 := h.g24.c3369
theorem i3370 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 97 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3370
theorem i3371 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 46 ∨ ¬ v 99 := h.g24.c3371
theorem i3372 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 54 ∨ ¬ v 100 := h.g24.c3372
theorem i3373 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 62 ∨ ¬ v 101 := h.g24.c3373
theorem i3374 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 98 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3374
theorem i3375 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 99 ∨ ¬ v 54 ∨ ¬ v 100 := h.g24.c3375
theorem i3376 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 99 ∨ ¬ v 62 ∨ ¬ v 101 := h.g24.c3376
theorem i3377 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 99 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3377
theorem i3378 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 100 ∨ ¬ v 62 ∨ ¬ v 101 := h.g24.c3378
theorem i3379 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 100 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3379
theorem i3380 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 101 ∨ ¬ v 70 ∨ ¬ v 102 := h.g24.c3380
theorem i3382 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 30 ∨ ¬ v 110 := h.g24.c3382
theorem i3384 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 46 ∨ ¬ v 112 := h.g24.c3384
theorem i3385 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 54 ∨ ¬ v 113 := h.g24.c3385
theorem i3386 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 62 ∨ ¬ v 114 := h.g24.c3386
theorem i3387 (v : Nat → Prop) (h : Inputs v) : ¬ v 87 ∨ ¬ v 108 ∨ ¬ v 70 ∨ ¬ v 115 := h.g24.c3387
theorem i3388 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 30 ∨ ¬ v 110 := h.g24.c3388
theorem i3390 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 46 ∨ ¬ v 112 := h.g25.c3390
theorem i3391 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 54 ∨ ¬ v 113 := h.g25.c3391
theorem i3392 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 62 ∨ ¬ v 114 := h.g25.c3392
theorem i3393 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 109 ∨ ¬ v 70 ∨ ¬ v 115 := h.g25.c3393
theorem i3394 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 38 ∨ ¬ v 111 := h.g25.c3394
theorem i3395 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 46 ∨ ¬ v 112 := h.g25.c3395
theorem i3396 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 54 ∨ ¬ v 113 := h.g25.c3396
theorem i3397 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 62 ∨ ¬ v 114 := h.g25.c3397
theorem i3398 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 110 ∨ ¬ v 70 ∨ ¬ v 115 := h.g25.c3398
theorem i3399 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 111 ∨ ¬ v 46 ∨ ¬ v 112 := h.g25.c3399
theorem i3400 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 111 ∨ ¬ v 54 ∨ ¬ v 113 := h.g25.c3400
theorem i3401 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 111 ∨ ¬ v 62 ∨ ¬ v 114 := h.g25.c3401
theorem i3403 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 112 ∨ ¬ v 54 ∨ ¬ v 113 := h.g25.c3403
theorem i3404 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 112 ∨ ¬ v 62 ∨ ¬ v 114 := h.g25.c3404
theorem i3405 (v : Nat → Prop) (h : Inputs v) : ¬ v 46 ∨ ¬ v 112 ∨ ¬ v 70 ∨ ¬ v 115 := h.g25.c3405
theorem i3406 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 113 ∨ ¬ v 62 ∨ ¬ v 114 := h.g25.c3406
theorem i3407 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 113 ∨ ¬ v 70 ∨ ¬ v 115 := h.g25.c3407
theorem i3408 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 114 ∨ ¬ v 70 ∨ ¬ v 115 := h.g25.c3408
theorem i3410 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 87 ∨ ¬ v 121 := h.g25.c3410
theorem i3411 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 22 ∨ v 122 := h.g25.c3411
theorem i3412 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 22 ∨ ¬ v 122 := h.g25.c3412
theorem i3413 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 30 ∨ v 123 := h.g25.c3413
theorem i3414 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 30 ∨ ¬ v 123 := h.g25.c3414
theorem i3415 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 38 ∨ v 124 := h.g25.c3415
theorem i3416 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 38 ∨ ¬ v 124 := h.g25.c3416
theorem i3417 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 46 ∨ v 125 := h.g25.c3417
theorem i3418 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 46 ∨ ¬ v 125 := h.g25.c3418
theorem i3419 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 54 ∨ v 126 := h.g25.c3419
theorem i3420 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 54 ∨ ¬ v 126 := h.g25.c3420
theorem i3421 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 62 ∨ v 127 := h.g25.c3421
theorem i3422 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 62 ∨ ¬ v 127 := h.g25.c3422
theorem i3423 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ ¬ v 70 ∨ v 128 := h.g25.c3423
theorem i3424 (v : Nat → Prop) (h : Inputs v) : ¬ v 169 ∨ v 70 ∨ ¬ v 128 := h.g25.c3424
theorem i3430 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 87 ∨ ¬ v 121 ∨ ¬ v 62 ∨ ¬ v 127 := h.g25.c3430
theorem i3432 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 30 ∨ ¬ v 123 := h.g25.c3432
theorem i3434 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 46 ∨ ¬ v 125 := h.g25.c3434
theorem i3435 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 54 ∨ ¬ v 126 := h.g25.c3435
theorem i3436 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 62 ∨ ¬ v 127 := h.g25.c3436
theorem i3437 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 22 ∨ ¬ v 122 ∨ ¬ v 70 ∨ ¬ v 128 := h.g25.c3437
theorem i3438 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 38 ∨ ¬ v 124 := h.g25.c3438
theorem i3439 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 46 ∨ ¬ v 125 := h.g25.c3439
theorem i3440 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 54 ∨ ¬ v 126 := h.g25.c3440
theorem i3441 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 62 ∨ ¬ v 127 := h.g25.c3441
theorem i3442 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 30 ∨ ¬ v 123 ∨ ¬ v 70 ∨ ¬ v 128 := h.g25.c3442
theorem i3444 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 38 ∨ ¬ v 124 ∨ ¬ v 54 ∨ ¬ v 126 := h.g25.c3444
theorem i3445 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 38 ∨ ¬ v 124 ∨ ¬ v 62 ∨ ¬ v 127 := h.g25.c3445
theorem i3446 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 38 ∨ ¬ v 124 ∨ ¬ v 70 ∨ ¬ v 128 := h.g25.c3446
theorem i3447 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 46 ∨ ¬ v 125 ∨ ¬ v 54 ∨ ¬ v 126 := h.g25.c3447
theorem i3448 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 46 ∨ ¬ v 125 ∨ ¬ v 62 ∨ ¬ v 127 := h.g25.c3448
theorem i3450 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 54 ∨ ¬ v 126 ∨ ¬ v 62 ∨ ¬ v 127 := h.g25.c3450
theorem i3451 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 54 ∨ ¬ v 126 ∨ ¬ v 70 ∨ ¬ v 128 := h.g25.c3451
theorem i3452 (v : Nat → Prop) (h : Inputs v) : v 169 ∨ ¬ v 62 ∨ ¬ v 127 ∨ ¬ v 70 ∨ ¬ v 128 := h.g25.c3452
theorem i3454 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 87 ∨ ¬ v 134 := h.g25.c3454
theorem i3455 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 22 ∨ v 135 := h.g25.c3455
theorem i3456 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 22 ∨ ¬ v 135 := h.g25.c3456
theorem i3457 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 30 ∨ v 136 := h.g25.c3457
theorem i3458 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 30 ∨ ¬ v 136 := h.g25.c3458
theorem i3459 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 38 ∨ v 137 := h.g25.c3459
theorem i3460 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 38 ∨ ¬ v 137 := h.g25.c3460
theorem i3461 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 46 ∨ v 138 := h.g25.c3461
theorem i3462 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 46 ∨ ¬ v 138 := h.g25.c3462
theorem i3463 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 54 ∨ v 139 := h.g25.c3463
theorem i3464 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 54 ∨ ¬ v 139 := h.g25.c3464
theorem i3465 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 62 ∨ v 140 := h.g25.c3465
theorem i3466 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 62 ∨ ¬ v 140 := h.g25.c3466
theorem i3467 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ ¬ v 70 ∨ v 141 := h.g25.c3467
theorem i3468 (v : Nat → Prop) (h : Inputs v) : ¬ v 170 ∨ v 70 ∨ ¬ v 141 := h.g25.c3468
theorem i3469 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 22 ∨ ¬ v 135 := h.g25.c3469
theorem i3470 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 30 ∨ ¬ v 136 := h.g25.c3470
theorem i3472 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 46 ∨ ¬ v 138 := h.g25.c3472
theorem i3475 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 87 ∨ ¬ v 134 ∨ ¬ v 70 ∨ ¬ v 141 := h.g25.c3475
theorem i3476 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 30 ∨ ¬ v 136 := h.g25.c3476
theorem i3477 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 38 ∨ ¬ v 137 := h.g25.c3477
theorem i3478 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 46 ∨ ¬ v 138 := h.g25.c3478
theorem i3479 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 54 ∨ ¬ v 139 := h.g25.c3479
theorem i3480 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 62 ∨ ¬ v 140 := h.g25.c3480
theorem i3481 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 22 ∨ ¬ v 135 ∨ ¬ v 70 ∨ ¬ v 141 := h.g25.c3481
theorem i3482 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 38 ∨ ¬ v 137 := h.g25.c3482
theorem i3483 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 46 ∨ ¬ v 138 := h.g25.c3483
theorem i3484 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 54 ∨ ¬ v 139 := h.g25.c3484
theorem i3485 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 62 ∨ ¬ v 140 := h.g26.c3485
theorem i3486 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 30 ∨ ¬ v 136 ∨ ¬ v 70 ∨ ¬ v 141 := h.g26.c3486
theorem i3487 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 46 ∨ ¬ v 138 := h.g26.c3487
theorem i3488 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 54 ∨ ¬ v 139 := h.g26.c3488
theorem i3489 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 62 ∨ ¬ v 140 := h.g26.c3489
theorem i3490 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 38 ∨ ¬ v 137 ∨ ¬ v 70 ∨ ¬ v 141 := h.g26.c3490
theorem i3491 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 46 ∨ ¬ v 138 ∨ ¬ v 54 ∨ ¬ v 139 := h.g26.c3491
theorem i3492 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 46 ∨ ¬ v 138 ∨ ¬ v 62 ∨ ¬ v 140 := h.g26.c3492
theorem i3493 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 46 ∨ ¬ v 138 ∨ ¬ v 70 ∨ ¬ v 141 := h.g26.c3493
theorem i3494 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 54 ∨ ¬ v 139 ∨ ¬ v 62 ∨ ¬ v 140 := h.g26.c3494
theorem i3495 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 54 ∨ ¬ v 139 ∨ ¬ v 70 ∨ ¬ v 141 := h.g26.c3495
theorem i3496 (v : Nat → Prop) (h : Inputs v) : v 170 ∨ ¬ v 62 ∨ ¬ v 140 ∨ ¬ v 70 ∨ ¬ v 141 := h.g26.c3496
theorem i3497 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 87 ∨ v 147 := h.g26.c3497
theorem i3498 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 87 ∨ ¬ v 147 := h.g26.c3498
theorem i3499 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 22 ∨ v 148 := h.g26.c3499
theorem i3500 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 22 ∨ ¬ v 148 := h.g26.c3500
theorem i3501 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 30 ∨ v 149 := h.g26.c3501
theorem i3502 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 30 ∨ ¬ v 149 := h.g26.c3502
theorem i3503 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 38 ∨ v 150 := h.g26.c3503
theorem i3504 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 38 ∨ ¬ v 150 := h.g26.c3504
theorem i3505 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 46 ∨ v 151 := h.g26.c3505
theorem i3506 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 46 ∨ ¬ v 151 := h.g26.c3506
theorem i3507 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 54 ∨ v 152 := h.g26.c3507
theorem i3508 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 54 ∨ ¬ v 152 := h.g26.c3508
theorem i3509 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 62 ∨ v 153 := h.g26.c3509
theorem i3510 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 62 ∨ ¬ v 153 := h.g26.c3510
theorem i3511 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 70 ∨ v 154 := h.g26.c3511
theorem i3512 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 70 ∨ ¬ v 154 := h.g26.c3512
theorem i3517 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 87 ∨ ¬ v 147 ∨ ¬ v 54 ∨ ¬ v 152 := h.g26.c3517
theorem i3518 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 87 ∨ ¬ v 147 ∨ ¬ v 62 ∨ ¬ v 153 := h.g26.c3518
theorem i3519 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 87 ∨ ¬ v 147 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3519
theorem i3520 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 30 ∨ ¬ v 149 := h.g26.c3520
theorem i3521 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 38 ∨ ¬ v 150 := h.g26.c3521
theorem i3522 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 46 ∨ ¬ v 151 := h.g26.c3522
theorem i3523 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 54 ∨ ¬ v 152 := h.g26.c3523
theorem i3524 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 62 ∨ ¬ v 153 := h.g26.c3524
theorem i3525 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 22 ∨ ¬ v 148 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3525
theorem i3526 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 38 ∨ ¬ v 150 := h.g26.c3526
theorem i3527 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 46 ∨ ¬ v 151 := h.g26.c3527
theorem i3528 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 54 ∨ ¬ v 152 := h.g26.c3528
theorem i3529 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 62 ∨ ¬ v 153 := h.g26.c3529
theorem i3530 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 30 ∨ ¬ v 149 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3530
theorem i3531 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 46 ∨ ¬ v 151 := h.g26.c3531
theorem i3532 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 54 ∨ ¬ v 152 := h.g26.c3532
theorem i3533 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 62 ∨ ¬ v 153 := h.g26.c3533
theorem i3534 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 38 ∨ ¬ v 150 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3534
theorem i3535 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 46 ∨ ¬ v 151 ∨ ¬ v 54 ∨ ¬ v 152 := h.g26.c3535
theorem i3536 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 46 ∨ ¬ v 151 ∨ ¬ v 62 ∨ ¬ v 153 := h.g26.c3536
theorem i3537 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 46 ∨ ¬ v 151 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3537
theorem i3538 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 54 ∨ ¬ v 152 ∨ ¬ v 62 ∨ ¬ v 153 := h.g26.c3538
theorem i3539 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 54 ∨ ¬ v 152 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3539
theorem i3540 (v : Nat → Prop) (h : Inputs v) : v 171 ∨ ¬ v 62 ∨ ¬ v 153 ∨ ¬ v 70 ∨ ¬ v 154 := h.g26.c3540
theorem i3542 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 87 ∨ ¬ v 160 := h.g26.c3542
theorem i3543 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 22 ∨ v 161 := h.g26.c3543
theorem i3544 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 22 ∨ ¬ v 161 := h.g26.c3544
theorem i3545 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 30 ∨ v 162 := h.g26.c3545
theorem i3546 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 30 ∨ ¬ v 162 := h.g26.c3546
theorem i3547 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 38 ∨ v 163 := h.g26.c3547
theorem i3548 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 38 ∨ ¬ v 163 := h.g26.c3548
theorem i3549 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 46 ∨ v 164 := h.g26.c3549
theorem i3550 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 46 ∨ ¬ v 164 := h.g26.c3550
theorem i3551 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 54 ∨ v 165 := h.g26.c3551
theorem i3552 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 54 ∨ ¬ v 165 := h.g26.c3552
theorem i3553 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 62 ∨ v 166 := h.g26.c3553
theorem i3554 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 62 ∨ ¬ v 166 := h.g26.c3554
theorem i3555 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ ¬ v 70 ∨ v 167 := h.g26.c3555
theorem i3556 (v : Nat → Prop) (h : Inputs v) : ¬ v 172 ∨ v 70 ∨ ¬ v 167 := h.g26.c3556
theorem i3564 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 30 ∨ ¬ v 162 := h.g26.c3564
theorem i3565 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 38 ∨ ¬ v 163 := h.g26.c3565
theorem i3567 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 54 ∨ ¬ v 165 := h.g26.c3567
theorem i3568 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 62 ∨ ¬ v 166 := h.g26.c3568
theorem i3569 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 22 ∨ ¬ v 161 ∨ ¬ v 70 ∨ ¬ v 167 := h.g26.c3569
theorem i3570 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 38 ∨ ¬ v 163 := h.g26.c3570
theorem i3571 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 46 ∨ ¬ v 164 := h.g26.c3571
theorem i3572 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 54 ∨ ¬ v 165 := h.g26.c3572
theorem i3573 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 62 ∨ ¬ v 166 := h.g26.c3573
theorem i3574 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 30 ∨ ¬ v 162 ∨ ¬ v 70 ∨ ¬ v 167 := h.g26.c3574
theorem i3576 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 38 ∨ ¬ v 163 ∨ ¬ v 54 ∨ ¬ v 165 := h.g26.c3576
theorem i3577 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 38 ∨ ¬ v 163 ∨ ¬ v 62 ∨ ¬ v 166 := h.g26.c3577
theorem i3578 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 38 ∨ ¬ v 163 ∨ ¬ v 70 ∨ ¬ v 167 := h.g26.c3578
theorem i3579 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 46 ∨ ¬ v 164 ∨ ¬ v 54 ∨ ¬ v 165 := h.g27.c3579
theorem i3580 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 46 ∨ ¬ v 164 ∨ ¬ v 62 ∨ ¬ v 166 := h.g27.c3580
theorem i3581 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 46 ∨ ¬ v 164 ∨ ¬ v 70 ∨ ¬ v 167 := h.g27.c3581
theorem i3582 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 54 ∨ ¬ v 165 ∨ ¬ v 62 ∨ ¬ v 166 := h.g27.c3582
theorem i3583 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 54 ∨ ¬ v 165 ∨ ¬ v 70 ∨ ¬ v 167 := h.g27.c3583
theorem i3584 (v : Nat → Prop) (h : Inputs v) : v 172 ∨ ¬ v 62 ∨ ¬ v 166 ∨ ¬ v 70 ∨ ¬ v 167 := h.g27.c3584
theorem i3590 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 89 ∨ ¬ v 63 ∨ ¬ v 64 := h.g27.c3590
theorem i3592 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 31 ∨ ¬ v 32 := h.g27.c3592
theorem i3593 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 39 ∨ ¬ v 40 := h.g27.c3593
theorem i3594 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 47 ∨ ¬ v 48 := h.g27.c3594
theorem i3598 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 39 ∨ ¬ v 40 := h.g27.c3598
theorem i3599 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 47 ∨ ¬ v 48 := h.g27.c3599
theorem i3600 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 55 ∨ ¬ v 56 := h.g27.c3600
theorem i3602 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 71 ∨ ¬ v 72 := h.g27.c3602
theorem i3603 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 47 ∨ ¬ v 48 := h.g27.c3603
theorem i3604 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 55 ∨ ¬ v 56 := h.g27.c3604
theorem i3605 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 63 ∨ ¬ v 64 := h.g27.c3605
theorem i3608 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 63 ∨ ¬ v 64 := h.g27.c3608
theorem i3609 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 71 ∨ ¬ v 72 := h.g27.c3609
theorem i3610 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 63 ∨ ¬ v 64 := h.g27.c3610
theorem i3611 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 56 ∨ ¬ v 71 ∨ ¬ v 72 := h.g27.c3611
theorem i3612 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 71 ∨ ¬ v 72 := h.g27.c3612
theorem i3615 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 90 ∨ ¬ v 39 ∨ ¬ v 41 := h.g27.c3615
theorem i3620 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 31 ∨ ¬ v 33 := h.g27.c3620
theorem i3621 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 39 ∨ ¬ v 41 := h.g27.c3621
theorem i3623 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 25 ∨ ¬ v 55 ∨ ¬ v 57 := h.g27.c3623
theorem i3627 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 47 ∨ ¬ v 49 := h.g27.c3627
theorem i3631 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 49 := h.g27.c3631
theorem i3632 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 55 ∨ ¬ v 57 := h.g27.c3632
theorem i3634 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 71 ∨ ¬ v 73 := h.g27.c3634
theorem i3635 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 55 ∨ ¬ v 57 := h.g27.c3635
theorem i3636 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 63 ∨ ¬ v 65 := h.g27.c3636
theorem i3638 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 63 ∨ ¬ v 65 := h.g27.c3638
theorem i3639 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 57 ∨ ¬ v 71 ∨ ¬ v 73 := h.g27.c3639
theorem i3641 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 10 := h.g27.c3641
theorem i3643 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 9 ∨ ¬ v 39 ∨ ¬ v 12 := h.g27.c3643
theorem i3644 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 9 ∨ ¬ v 47 ∨ ¬ v 13 := h.g27.c3644
theorem i3648 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 31 ∨ ¬ v 11 := h.g27.c3648
theorem i3649 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 12 := h.g27.c3649
theorem i3650 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 47 ∨ ¬ v 13 := h.g27.c3650
theorem i3651 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 55 ∨ ¬ v 14 := h.g27.c3651
theorem i3652 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 63 ∨ ¬ v 15 := h.g27.c3652
theorem i3653 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 10 ∨ ¬ v 71 ∨ ¬ v 16 := h.g27.c3653
theorem i3654 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 12 := h.g27.c3654
theorem i3655 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 47 ∨ ¬ v 13 := h.g27.c3655
theorem i3656 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 55 ∨ ¬ v 14 := h.g27.c3656
theorem i3657 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 63 ∨ ¬ v 15 := h.g27.c3657
theorem i3658 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 11 ∨ ¬ v 71 ∨ ¬ v 16 := h.g27.c3658
theorem i3659 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 13 := h.g27.c3659
theorem i3660 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 55 ∨ ¬ v 14 := h.g27.c3660
theorem i3661 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 63 ∨ ¬ v 15 := h.g27.c3661
theorem i3662 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 12 ∨ ¬ v 71 ∨ ¬ v 16 := h.g27.c3662
theorem i3663 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 55 ∨ ¬ v 14 := h.g27.c3663
theorem i3664 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 63 ∨ ¬ v 15 := h.g27.c3664
theorem i3665 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 13 ∨ ¬ v 71 ∨ ¬ v 16 := h.g27.c3665
theorem i3666 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 14 ∨ ¬ v 63 ∨ ¬ v 15 := h.g27.c3666
theorem i3667 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 14 ∨ ¬ v 71 ∨ ¬ v 16 := h.g27.c3667
theorem i3668 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 15 ∨ ¬ v 71 ∨ ¬ v 16 := h.g27.c3668
theorem i3671 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 39 ∨ ¬ v 81 := h.g27.c3671
theorem i3672 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 47 ∨ ¬ v 82 := h.g27.c3672
theorem i3673 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 78 ∨ ¬ v 55 ∨ ¬ v 83 := h.g27.c3673
theorem i3682 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 39 ∨ ¬ v 81 := h.g27.c3682
theorem i3683 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 47 ∨ ¬ v 82 := h.g27.c3683
theorem i3684 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 55 ∨ ¬ v 83 := h.g27.c3684
theorem i3685 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 63 ∨ ¬ v 84 := h.g27.c3685
theorem i3686 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 80 ∨ ¬ v 71 ∨ ¬ v 85 := h.g27.c3686
theorem i3687 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 47 ∨ ¬ v 82 := h.g27.c3687
theorem i3688 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 55 ∨ ¬ v 83 := h.g27.c3688
theorem i3689 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 63 ∨ ¬ v 84 := h.g27.c3689
theorem i3690 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 81 ∨ ¬ v 71 ∨ ¬ v 85 := h.g27.c3690
theorem i3691 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 82 ∨ ¬ v 55 ∨ ¬ v 83 := h.g27.c3691
theorem i3692 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 82 ∨ ¬ v 63 ∨ ¬ v 84 := h.g27.c3692
theorem i3693 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 82 ∨ ¬ v 71 ∨ ¬ v 85 := h.g27.c3693
theorem i3694 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 83 ∨ ¬ v 63 ∨ ¬ v 84 := h.g27.c3694
theorem i3695 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 83 ∨ ¬ v 71 ∨ ¬ v 85 := h.g27.c3695
theorem i3696 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 84 ∨ ¬ v 71 ∨ ¬ v 85 := h.g27.c3696
theorem i3699 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 95 ∨ ¬ v 39 ∨ ¬ v 98 := h.g27.c3699
theorem i3705 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 39 ∨ ¬ v 98 := h.g27.c3705
theorem i3706 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 47 ∨ ¬ v 99 := h.g27.c3706
theorem i3707 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 55 ∨ ¬ v 100 := h.g27.c3707
theorem i3708 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 63 ∨ ¬ v 101 := h.g28.c3708
theorem i3709 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 96 ∨ ¬ v 71 ∨ ¬ v 102 := h.g28.c3709
theorem i3715 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 47 ∨ ¬ v 99 := h.g28.c3715
theorem i3716 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 55 ∨ ¬ v 100 := h.g28.c3716
theorem i3717 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 63 ∨ ¬ v 101 := h.g28.c3717
theorem i3718 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 98 ∨ ¬ v 71 ∨ ¬ v 102 := h.g28.c3718
theorem i3719 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 55 ∨ ¬ v 100 := h.g28.c3719
theorem i3720 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 63 ∨ ¬ v 101 := h.g28.c3720
theorem i3721 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 99 ∨ ¬ v 71 ∨ ¬ v 102 := h.g28.c3721
theorem i3722 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 100 ∨ ¬ v 63 ∨ ¬ v 101 := h.g28.c3722
theorem i3723 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 100 ∨ ¬ v 71 ∨ ¬ v 102 := h.g28.c3723
theorem i3724 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 101 ∨ ¬ v 71 ∨ ¬ v 102 := h.g28.c3724
theorem i3731 (v : Nat → Prop) (h : Inputs v) : ¬ v 88 ∨ ¬ v 108 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3731
theorem i3732 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 31 ∨ ¬ v 110 := h.g28.c3732
theorem i3734 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 47 ∨ ¬ v 112 := h.g28.c3734
theorem i3735 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 55 ∨ ¬ v 113 := h.g28.c3735
theorem i3736 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 63 ∨ ¬ v 114 := h.g28.c3736
theorem i3737 (v : Nat → Prop) (h : Inputs v) : ¬ v 23 ∨ ¬ v 109 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3737
theorem i3738 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 39 ∨ ¬ v 111 := h.g28.c3738
theorem i3739 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 47 ∨ ¬ v 112 := h.g28.c3739
theorem i3740 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 55 ∨ ¬ v 113 := h.g28.c3740
theorem i3741 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 63 ∨ ¬ v 114 := h.g28.c3741
theorem i3742 (v : Nat → Prop) (h : Inputs v) : ¬ v 31 ∨ ¬ v 110 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3742
theorem i3744 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 111 ∨ ¬ v 55 ∨ ¬ v 113 := h.g28.c3744
theorem i3745 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 111 ∨ ¬ v 63 ∨ ¬ v 114 := h.g28.c3745
theorem i3746 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 111 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3746
theorem i3747 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 112 ∨ ¬ v 55 ∨ ¬ v 113 := h.g28.c3747
theorem i3748 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 112 ∨ ¬ v 63 ∨ ¬ v 114 := h.g28.c3748
theorem i3749 (v : Nat → Prop) (h : Inputs v) : ¬ v 47 ∨ ¬ v 112 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3749
theorem i3750 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 113 ∨ ¬ v 63 ∨ ¬ v 114 := h.g28.c3750
theorem i3751 (v : Nat → Prop) (h : Inputs v) : ¬ v 55 ∨ ¬ v 113 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3751
theorem i3752 (v : Nat → Prop) (h : Inputs v) : ¬ v 63 ∨ ¬ v 114 ∨ ¬ v 71 ∨ ¬ v 115 := h.g28.c3752
theorem i3754 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ v 88 ∨ ¬ v 121 := h.g28.c3754
theorem i3755 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 23 ∨ v 122 := h.g28.c3755
theorem i3757 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 31 ∨ v 123 := h.g28.c3757
theorem i3759 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 39 ∨ v 124 := h.g28.c3759
theorem i3761 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 47 ∨ v 125 := h.g28.c3761
theorem i3765 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 63 ∨ v 127 := h.g28.c3765
theorem i3767 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 71 ∨ v 128 := h.g28.c3767
theorem i3777 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 23 ∨ ¬ v 122 ∨ ¬ v 39 ∨ ¬ v 124 := h.g28.c3777
theorem i3780 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 23 ∨ ¬ v 122 ∨ ¬ v 63 ∨ ¬ v 127 := h.g28.c3780
theorem i3782 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 31 ∨ ¬ v 123 ∨ ¬ v 39 ∨ ¬ v 124 := h.g28.c3782
theorem i3786 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 31 ∨ ¬ v 123 ∨ ¬ v 71 ∨ ¬ v 128 := h.g28.c3786
theorem i3788 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 39 ∨ ¬ v 124 ∨ ¬ v 55 ∨ ¬ v 126 := h.g28.c3788
theorem i3790 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 39 ∨ ¬ v 124 ∨ ¬ v 71 ∨ ¬ v 128 := h.g28.c3790
theorem i3794 (v : Nat → Prop) (h : Inputs v) : v 173 ∨ ¬ v 55 ∨ ¬ v 126 ∨ ¬ v 63 ∨ ¬ v 127 := h.g28.c3794
theorem i3798 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 88 ∨ ¬ v 134 := h.g28.c3798
theorem i3799 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 23 ∨ v 135 := h.g28.c3799
theorem i3800 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 23 ∨ ¬ v 135 := h.g28.c3800
theorem i3801 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 31 ∨ v 136 := h.g28.c3801
theorem i3802 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 31 ∨ ¬ v 136 := h.g28.c3802
theorem i3805 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 47 ∨ v 138 := h.g28.c3805
theorem i3807 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ ¬ v 55 ∨ v 139 := h.g28.c3807
theorem i3810 (v : Nat → Prop) (h : Inputs v) : ¬ v 174 ∨ v 63 ∨ ¬ v 140 := h.g28.c3810
theorem i3826 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 31 ∨ ¬ v 136 ∨ ¬ v 39 ∨ ¬ v 137 := h.g28.c3826
theorem i3830 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 31 ∨ ¬ v 136 ∨ ¬ v 71 ∨ ¬ v 141 := h.g28.c3830
theorem i3831 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 47 ∨ ¬ v 138 := h.g28.c3831
theorem i3832 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 55 ∨ ¬ v 139 := h.g28.c3832
theorem i3833 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 63 ∨ ¬ v 140 := h.g28.c3833
theorem i3834 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 39 ∨ ¬ v 137 ∨ ¬ v 71 ∨ ¬ v 141 := h.g28.c3834
theorem i3837 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 47 ∨ ¬ v 138 ∨ ¬ v 71 ∨ ¬ v 141 := h.g28.c3837
theorem i3838 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 55 ∨ ¬ v 139 ∨ ¬ v 63 ∨ ¬ v 140 := h.g28.c3838
theorem i3840 (v : Nat → Prop) (h : Inputs v) : v 174 ∨ ¬ v 63 ∨ ¬ v 140 ∨ ¬ v 71 ∨ ¬ v 141 := h.g28.c3840
theorem i3842 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 88 ∨ ¬ v 147 := h.g28.c3842
theorem i3843 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 23 ∨ v 148 := h.g28.c3843
theorem i3844 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 23 ∨ ¬ v 148 := h.g28.c3844
theorem i3845 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 31 ∨ v 149 := h.g28.c3845
theorem i3846 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 31 ∨ ¬ v 149 := h.g28.c3846
theorem i3847 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 39 ∨ v 150 := h.g28.c3847
theorem i3848 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 39 ∨ ¬ v 150 := h.g28.c3848
theorem i3849 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 47 ∨ v 151 := h.g28.c3849
theorem i3850 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 47 ∨ ¬ v 151 := h.g28.c3850
theorem i3851 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 55 ∨ v 152 := h.g28.c3851
theorem i3852 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 55 ∨ ¬ v 152 := h.g28.c3852
theorem i3853 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 63 ∨ v 153 := h.g28.c3853
theorem i3854 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 63 ∨ ¬ v 153 := h.g28.c3854
theorem i3855 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 71 ∨ v 154 := h.g28.c3855
theorem i3856 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ v 71 ∨ ¬ v 154 := h.g28.c3856
theorem i3864 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 23 ∨ ¬ v 148 ∨ ¬ v 31 ∨ ¬ v 149 := h.g28.c3864
theorem i3865 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 23 ∨ ¬ v 148 ∨ ¬ v 39 ∨ ¬ v 150 := h.g28.c3865
theorem i3867 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 23 ∨ ¬ v 148 ∨ ¬ v 55 ∨ ¬ v 152 := h.g29.c3867
theorem i3870 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 31 ∨ ¬ v 149 ∨ ¬ v 39 ∨ ¬ v 150 := h.g29.c3870
theorem i3872 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 31 ∨ ¬ v 149 ∨ ¬ v 55 ∨ ¬ v 152 := h.g29.c3872
theorem i3874 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 31 ∨ ¬ v 149 ∨ ¬ v 71 ∨ ¬ v 154 := h.g29.c3874
theorem i3875 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 47 ∨ ¬ v 151 := h.g29.c3875
theorem i3876 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 55 ∨ ¬ v 152 := h.g29.c3876
theorem i3877 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 63 ∨ ¬ v 153 := h.g29.c3877
theorem i3878 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 39 ∨ ¬ v 150 ∨ ¬ v 71 ∨ ¬ v 154 := h.g29.c3878
theorem i3879 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 47 ∨ ¬ v 151 ∨ ¬ v 55 ∨ ¬ v 152 := h.g29.c3879
theorem i3880 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 47 ∨ ¬ v 151 ∨ ¬ v 63 ∨ ¬ v 153 := h.g29.c3880
theorem i3881 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 47 ∨ ¬ v 151 ∨ ¬ v 71 ∨ ¬ v 154 := h.g29.c3881
theorem i3883 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 55 ∨ ¬ v 152 ∨ ¬ v 71 ∨ ¬ v 154 := h.g29.c3883
theorem i3884 (v : Nat → Prop) (h : Inputs v) : v 175 ∨ ¬ v 63 ∨ ¬ v 153 ∨ ¬ v 71 ∨ ¬ v 154 := h.g29.c3884
theorem i3886 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 88 ∨ ¬ v 160 := h.g29.c3886
theorem i3887 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 23 ∨ v 161 := h.g29.c3887
theorem i3888 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 23 ∨ ¬ v 161 := h.g29.c3888
theorem i3889 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 31 ∨ v 162 := h.g29.c3889
theorem i3890 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 31 ∨ ¬ v 162 := h.g29.c3890
theorem i3891 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 39 ∨ v 163 := h.g29.c3891
theorem i3892 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 39 ∨ ¬ v 163 := h.g29.c3892
theorem i3893 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 47 ∨ v 164 := h.g29.c3893
theorem i3894 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 47 ∨ ¬ v 164 := h.g29.c3894
theorem i3895 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 55 ∨ v 165 := h.g29.c3895
theorem i3896 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 55 ∨ ¬ v 165 := h.g29.c3896
theorem i3897 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 63 ∨ v 166 := h.g29.c3897
theorem i3898 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ v 63 ∨ ¬ v 166 := h.g29.c3898
theorem i3899 (v : Nat → Prop) (h : Inputs v) : ¬ v 176 ∨ ¬ v 71 ∨ v 167 := h.g29.c3899
theorem i3909 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 23 ∨ ¬ v 161 ∨ ¬ v 39 ∨ ¬ v 163 := h.g29.c3909
theorem i3910 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 23 ∨ ¬ v 161 ∨ ¬ v 47 ∨ ¬ v 164 := h.g29.c3910
theorem i3911 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 23 ∨ ¬ v 161 ∨ ¬ v 55 ∨ ¬ v 165 := h.g29.c3911
theorem i3914 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 31 ∨ ¬ v 162 ∨ ¬ v 39 ∨ ¬ v 163 := h.g29.c3914
theorem i3915 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 31 ∨ ¬ v 162 ∨ ¬ v 47 ∨ ¬ v 164 := h.g29.c3915
theorem i3916 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 31 ∨ ¬ v 162 ∨ ¬ v 55 ∨ ¬ v 165 := h.g29.c3916
theorem i3919 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 47 ∨ ¬ v 164 := h.g29.c3919
theorem i3920 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 55 ∨ ¬ v 165 := h.g29.c3920
theorem i3921 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 63 ∨ ¬ v 166 := h.g29.c3921
theorem i3922 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 39 ∨ ¬ v 163 ∨ ¬ v 71 ∨ ¬ v 167 := h.g29.c3922
theorem i3924 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 47 ∨ ¬ v 164 ∨ ¬ v 63 ∨ ¬ v 166 := h.g29.c3924
theorem i3926 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 55 ∨ ¬ v 165 ∨ ¬ v 63 ∨ ¬ v 166 := h.g29.c3926
theorem i3927 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 55 ∨ ¬ v 165 ∨ ¬ v 71 ∨ ¬ v 167 := h.g29.c3927
theorem i3928 (v : Nat → Prop) (h : Inputs v) : v 176 ∨ ¬ v 63 ∨ ¬ v 166 ∨ ¬ v 71 ∨ ¬ v 167 := h.g29.c3928
theorem i3929 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 24 ∨ ¬ v 25 := h.g29.c3929
theorem i3931 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 40 ∨ ¬ v 41 := h.g29.c3931
theorem i3932 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 48 ∨ ¬ v 49 := h.g29.c3932
theorem i3933 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 56 ∨ ¬ v 57 := h.g29.c3933
theorem i3934 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 64 ∨ ¬ v 65 := h.g29.c3934
theorem i3935 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 ∨ ¬ v 72 ∨ ¬ v 73 := h.g29.c3935
theorem i3957 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 10 := h.g29.c3957
theorem i3958 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 32 ∨ ¬ v 11 := h.g29.c3958
theorem i3959 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 40 ∨ ¬ v 12 := h.g29.c3959
theorem i3960 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 48 ∨ ¬ v 13 := h.g29.c3960
theorem i3961 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 56 ∨ ¬ v 14 := h.g29.c3961
theorem i3962 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 64 ∨ ¬ v 15 := h.g29.c3962
theorem i3963 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 9 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3963
theorem i3964 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 32 ∨ ¬ v 11 := h.g29.c3964
theorem i3965 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 40 ∨ ¬ v 12 := h.g29.c3965
theorem i3966 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 48 ∨ ¬ v 13 := h.g29.c3966
theorem i3967 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 56 ∨ ¬ v 14 := h.g29.c3967
theorem i3968 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 64 ∨ ¬ v 15 := h.g29.c3968
theorem i3969 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 10 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3969
theorem i3970 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 12 := h.g29.c3970
theorem i3971 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 48 ∨ ¬ v 13 := h.g29.c3971
theorem i3972 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 56 ∨ ¬ v 14 := h.g29.c3972
theorem i3973 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 64 ∨ ¬ v 15 := h.g29.c3973
theorem i3974 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 11 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3974
theorem i3975 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 48 ∨ ¬ v 13 := h.g29.c3975
theorem i3976 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 56 ∨ ¬ v 14 := h.g29.c3976
theorem i3977 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 64 ∨ ¬ v 15 := h.g29.c3977
theorem i3978 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 12 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3978
theorem i3979 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 13 ∨ ¬ v 56 ∨ ¬ v 14 := h.g29.c3979
theorem i3980 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 13 ∨ ¬ v 64 ∨ ¬ v 15 := h.g29.c3980
theorem i3981 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 13 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3981
theorem i3982 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 14 ∨ ¬ v 64 ∨ ¬ v 15 := h.g29.c3982
theorem i3983 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 14 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3983
theorem i3984 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 15 ∨ ¬ v 72 ∨ ¬ v 16 := h.g29.c3984
theorem i3986 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 32 ∨ ¬ v 80 := h.g29.c3986
theorem i3987 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 40 ∨ ¬ v 81 := h.g29.c3987
theorem i3988 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 48 ∨ ¬ v 82 := h.g29.c3988
theorem i3989 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 56 ∨ ¬ v 83 := h.g29.c3989
theorem i3990 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 64 ∨ ¬ v 84 := h.g29.c3990
theorem i3991 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 78 ∨ ¬ v 72 ∨ ¬ v 85 := h.g30.c3991
theorem i3998 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 40 ∨ ¬ v 81 := h.g30.c3998
theorem i3999 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 48 ∨ ¬ v 82 := h.g30.c3999
theorem i4001 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 80 ∨ ¬ v 64 ∨ ¬ v 84 := h.g30.c4001
theorem i4007 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 82 ∨ ¬ v 56 ∨ ¬ v 83 := h.g30.c4007
theorem i4008 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 82 ∨ ¬ v 64 ∨ ¬ v 84 := h.g30.c4008
theorem i4012 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 84 ∨ ¬ v 72 ∨ ¬ v 85 := h.g30.c4012
theorem i4013 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 24 ∨ ¬ v 96 := h.g30.c4013
theorem i4015 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 40 ∨ ¬ v 98 := h.g30.c4015
theorem i4016 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 48 ∨ ¬ v 99 := h.g30.c4016
theorem i4017 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 56 ∨ ¬ v 100 := h.g30.c4017
theorem i4018 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 64 ∨ ¬ v 101 := h.g30.c4018
theorem i4019 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 ∨ ¬ v 72 ∨ ¬ v 102 := h.g30.c4019
theorem i4021 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 40 ∨ ¬ v 98 := h.g30.c4021
theorem i4022 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 48 ∨ ¬ v 99 := h.g30.c4022
theorem i4023 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 56 ∨ ¬ v 100 := h.g30.c4023
theorem i4024 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 64 ∨ ¬ v 101 := h.g30.c4024
theorem i4025 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 96 ∨ ¬ v 72 ∨ ¬ v 102 := h.g30.c4025
theorem i4031 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 48 ∨ ¬ v 99 := h.g30.c4031
theorem i4032 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 56 ∨ ¬ v 100 := h.g30.c4032
theorem i4033 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 64 ∨ ¬ v 101 := h.g30.c4033
theorem i4034 (v : Nat → Prop) (h : Inputs v) : ¬ v 40 ∨ ¬ v 98 ∨ ¬ v 72 ∨ ¬ v 102 := h.g30.c4034
theorem i4036 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 99 ∨ ¬ v 64 ∨ ¬ v 101 := h.g30.c4036
theorem i4037 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 99 ∨ ¬ v 72 ∨ ¬ v 102 := h.g30.c4037
theorem i4038 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 100 ∨ ¬ v 64 ∨ ¬ v 101 := h.g30.c4038
theorem i4039 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 100 ∨ ¬ v 72 ∨ ¬ v 102 := h.g30.c4039
theorem i4040 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 101 ∨ ¬ v 72 ∨ ¬ v 102 := h.g30.c4040
theorem i4041 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 24 ∨ ¬ v 109 := h.g30.c4041
theorem i4042 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 32 ∨ ¬ v 110 := h.g30.c4042
theorem i4045 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 56 ∨ ¬ v 113 := h.g30.c4045
theorem i4046 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 64 ∨ ¬ v 114 := h.g30.c4046
theorem i4047 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 108 ∨ ¬ v 72 ∨ ¬ v 115 := h.g30.c4047
theorem i4048 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 32 ∨ ¬ v 110 := h.g30.c4048
theorem i4050 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 48 ∨ ¬ v 112 := h.g30.c4050
theorem i4051 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 56 ∨ ¬ v 113 := h.g30.c4051
theorem i4052 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 64 ∨ ¬ v 114 := h.g30.c4052
theorem i4053 (v : Nat → Prop) (h : Inputs v) : ¬ v 24 ∨ ¬ v 109 ∨ ¬ v 72 ∨ ¬ v 115 := h.g30.c4053
theorem i4055 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 48 ∨ ¬ v 112 := h.g30.c4055
theorem i4056 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 56 ∨ ¬ v 113 := h.g30.c4056
theorem i4057 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 64 ∨ ¬ v 114 := h.g30.c4057
theorem i4058 (v : Nat → Prop) (h : Inputs v) : ¬ v 32 ∨ ¬ v 110 ∨ ¬ v 72 ∨ ¬ v 115 := h.g30.c4058
theorem i4063 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 112 ∨ ¬ v 56 ∨ ¬ v 113 := h.g30.c4063
theorem i4064 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 112 ∨ ¬ v 64 ∨ ¬ v 114 := h.g30.c4064
theorem i4065 (v : Nat → Prop) (h : Inputs v) : ¬ v 48 ∨ ¬ v 112 ∨ ¬ v 72 ∨ ¬ v 115 := h.g30.c4065
theorem i4066 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 113 ∨ ¬ v 64 ∨ ¬ v 114 := h.g30.c4066
theorem i4067 (v : Nat → Prop) (h : Inputs v) : ¬ v 56 ∨ ¬ v 113 ∨ ¬ v 72 ∨ ¬ v 115 := h.g30.c4067
theorem i4068 (v : Nat → Prop) (h : Inputs v) : ¬ v 64 ∨ ¬ v 114 ∨ ¬ v 72 ∨ ¬ v 115 := h.g30.c4068
theorem i4069 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 89 ∨ v 121 := h.g30.c4069
theorem i4070 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 89 ∨ ¬ v 121 := h.g30.c4070
theorem i4071 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 24 ∨ v 122 := h.g30.c4071
theorem i4072 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 24 ∨ ¬ v 122 := h.g30.c4072
theorem i4074 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 32 ∨ ¬ v 123 := h.g30.c4074
theorem i4075 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 40 ∨ v 124 := h.g30.c4075
theorem i4076 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 40 ∨ ¬ v 124 := h.g30.c4076
theorem i4077 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 48 ∨ v 125 := h.g30.c4077
theorem i4079 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 56 ∨ v 126 := h.g30.c4079
theorem i4080 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 56 ∨ ¬ v 126 := h.g30.c4080
theorem i4081 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 64 ∨ v 127 := h.g30.c4081
theorem i4082 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 64 ∨ ¬ v 127 := h.g30.c4082
theorem i4083 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ ¬ v 72 ∨ v 128 := h.g30.c4083
theorem i4084 (v : Nat → Prop) (h : Inputs v) : ¬ v 177 ∨ v 72 ∨ ¬ v 128 := h.g30.c4084
theorem i4085 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 24 ∨ ¬ v 122 := h.g30.c4085
theorem i4086 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 32 ∨ ¬ v 123 := h.g30.c4086
theorem i4087 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 40 ∨ ¬ v 124 := h.g30.c4087
theorem i4088 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 48 ∨ ¬ v 125 := h.g30.c4088
theorem i4089 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 56 ∨ ¬ v 126 := h.g30.c4089
theorem i4090 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 64 ∨ ¬ v 127 := h.g30.c4090
theorem i4091 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 89 ∨ ¬ v 121 ∨ ¬ v 72 ∨ ¬ v 128 := h.g30.c4091
theorem i4096 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 24 ∨ ¬ v 122 ∨ ¬ v 64 ∨ ¬ v 127 := h.g30.c4096
theorem i4105 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 40 ∨ ¬ v 124 ∨ ¬ v 64 ∨ ¬ v 127 := h.g30.c4105
theorem i4106 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 40 ∨ ¬ v 124 ∨ ¬ v 72 ∨ ¬ v 128 := h.g30.c4106
theorem i4112 (v : Nat → Prop) (h : Inputs v) : v 177 ∨ ¬ v 64 ∨ ¬ v 127 ∨ ¬ v 72 ∨ ¬ v 128 := h.g30.c4112
theorem i4113 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 89 ∨ v 134 := h.g30.c4113
theorem i4115 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 24 ∨ v 135 := h.g30.c4115
theorem i4116 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 24 ∨ ¬ v 135 := h.g30.c4116
theorem i4117 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 32 ∨ v 136 := h.g30.c4117
theorem i4118 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 32 ∨ ¬ v 136 := h.g30.c4118
theorem i4119 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 40 ∨ v 137 := h.g30.c4119
theorem i4120 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 40 ∨ ¬ v 137 := h.g30.c4120
theorem i4121 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 48 ∨ v 138 := h.g30.c4121
theorem i4122 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 48 ∨ ¬ v 138 := h.g31.c4122
theorem i4123 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 56 ∨ v 139 := h.g31.c4123
theorem i4126 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 64 ∨ ¬ v 140 := h.g31.c4126
theorem i4127 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ ¬ v 72 ∨ v 141 := h.g31.c4127
theorem i4128 (v : Nat → Prop) (h : Inputs v) : ¬ v 178 ∨ v 72 ∨ ¬ v 141 := h.g31.c4128
theorem i4129 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 24 ∨ ¬ v 135 := h.g31.c4129
theorem i4130 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 32 ∨ ¬ v 136 := h.g31.c4130
theorem i4131 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 40 ∨ ¬ v 137 := h.g31.c4131
theorem i4132 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 48 ∨ ¬ v 138 := h.g31.c4132
theorem i4134 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 64 ∨ ¬ v 140 := h.g31.c4134
theorem i4135 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 89 ∨ ¬ v 134 ∨ ¬ v 72 ∨ ¬ v 141 := h.g31.c4135
theorem i4140 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 24 ∨ ¬ v 135 ∨ ¬ v 64 ∨ ¬ v 140 := h.g31.c4140
theorem i4143 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 32 ∨ ¬ v 136 ∨ ¬ v 48 ∨ ¬ v 138 := h.g31.c4143
theorem i4150 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 40 ∨ ¬ v 137 ∨ ¬ v 72 ∨ ¬ v 141 := h.g31.c4150
theorem i4151 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 48 ∨ ¬ v 138 ∨ ¬ v 56 ∨ ¬ v 139 := h.g31.c4151
theorem i4153 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 48 ∨ ¬ v 138 ∨ ¬ v 72 ∨ ¬ v 141 := h.g31.c4153
theorem i4154 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 56 ∨ ¬ v 139 ∨ ¬ v 64 ∨ ¬ v 140 := h.g31.c4154
theorem i4155 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 56 ∨ ¬ v 139 ∨ ¬ v 72 ∨ ¬ v 141 := h.g31.c4155
theorem i4156 (v : Nat → Prop) (h : Inputs v) : v 178 ∨ ¬ v 64 ∨ ¬ v 140 ∨ ¬ v 72 ∨ ¬ v 141 := h.g31.c4156
theorem i4157 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 89 ∨ v 147 := h.g31.c4157
theorem i4158 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 89 ∨ ¬ v 147 := h.g31.c4158
theorem i4159 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 24 ∨ v 148 := h.g31.c4159
theorem i4160 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 24 ∨ ¬ v 148 := h.g31.c4160
theorem i4161 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 32 ∨ v 149 := h.g31.c4161
theorem i4162 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 32 ∨ ¬ v 149 := h.g31.c4162
theorem i4163 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 40 ∨ v 150 := h.g31.c4163
theorem i4165 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 48 ∨ v 151 := h.g31.c4165
theorem i4166 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 48 ∨ ¬ v 151 := h.g31.c4166
theorem i4167 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 56 ∨ v 152 := h.g31.c4167
theorem i4168 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 56 ∨ ¬ v 152 := h.g31.c4168
theorem i4169 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 64 ∨ v 153 := h.g31.c4169
theorem i4170 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 64 ∨ ¬ v 153 := h.g31.c4170
theorem i4171 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ ¬ v 72 ∨ v 154 := h.g31.c4171
theorem i4172 (v : Nat → Prop) (h : Inputs v) : ¬ v 179 ∨ v 72 ∨ ¬ v 154 := h.g31.c4172
theorem i4173 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 24 ∨ ¬ v 148 := h.g31.c4173
theorem i4174 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 32 ∨ ¬ v 149 := h.g31.c4174
theorem i4175 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 40 ∨ ¬ v 150 := h.g31.c4175
theorem i4176 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 48 ∨ ¬ v 151 := h.g31.c4176
theorem i4177 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 56 ∨ ¬ v 152 := h.g31.c4177
theorem i4178 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 64 ∨ ¬ v 153 := h.g31.c4178
theorem i4179 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 89 ∨ ¬ v 147 ∨ ¬ v 72 ∨ ¬ v 154 := h.g31.c4179
theorem i4180 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 32 ∨ ¬ v 149 := h.g31.c4180
theorem i4181 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 40 ∨ ¬ v 150 := h.g31.c4181
theorem i4182 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 48 ∨ ¬ v 151 := h.g31.c4182
theorem i4183 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 56 ∨ ¬ v 152 := h.g31.c4183
theorem i4185 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 24 ∨ ¬ v 148 ∨ ¬ v 72 ∨ ¬ v 154 := h.g31.c4185
theorem i4186 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 32 ∨ ¬ v 149 ∨ ¬ v 40 ∨ ¬ v 150 := h.g31.c4186
theorem i4188 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 32 ∨ ¬ v 149 ∨ ¬ v 56 ∨ ¬ v 152 := h.g31.c4188
theorem i4190 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 32 ∨ ¬ v 149 ∨ ¬ v 72 ∨ ¬ v 154 := h.g31.c4190
theorem i4192 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 40 ∨ ¬ v 150 ∨ ¬ v 56 ∨ ¬ v 152 := h.g31.c4192
theorem i4195 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 48 ∨ ¬ v 151 ∨ ¬ v 56 ∨ ¬ v 152 := h.g31.c4195
theorem i4198 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 56 ∨ ¬ v 152 ∨ ¬ v 64 ∨ ¬ v 153 := h.g31.c4198
theorem i4199 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 56 ∨ ¬ v 152 ∨ ¬ v 72 ∨ ¬ v 154 := h.g31.c4199
theorem i4200 (v : Nat → Prop) (h : Inputs v) : v 179 ∨ ¬ v 64 ∨ ¬ v 153 ∨ ¬ v 72 ∨ ¬ v 154 := h.g31.c4200
theorem i4201 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 89 ∨ v 160 := h.g31.c4201
theorem i4202 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 89 ∨ ¬ v 160 := h.g31.c4202
theorem i4203 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 24 ∨ v 161 := h.g31.c4203
theorem i4204 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 24 ∨ ¬ v 161 := h.g31.c4204
theorem i4205 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 32 ∨ v 162 := h.g31.c4205
theorem i4206 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 32 ∨ ¬ v 162 := h.g31.c4206
theorem i4207 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 40 ∨ v 163 := h.g31.c4207
theorem i4208 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 40 ∨ ¬ v 163 := h.g31.c4208
theorem i4209 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 48 ∨ v 164 := h.g31.c4209
theorem i4210 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 48 ∨ ¬ v 164 := h.g31.c4210
theorem i4211 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 56 ∨ v 165 := h.g31.c4211
theorem i4212 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 56 ∨ ¬ v 165 := h.g31.c4212
theorem i4214 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 64 ∨ ¬ v 166 := h.g31.c4214
theorem i4215 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 72 ∨ v 167 := h.g31.c4215
theorem i4216 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ v 72 ∨ ¬ v 167 := h.g31.c4216
theorem i4222 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 89 ∨ ¬ v 160 ∨ ¬ v 64 ∨ ¬ v 166 := h.g31.c4222
theorem i4224 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 32 ∨ ¬ v 162 := h.g31.c4224
theorem i4225 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 40 ∨ ¬ v 163 := h.g31.c4225
theorem i4226 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 48 ∨ ¬ v 164 := h.g31.c4226
theorem i4227 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 56 ∨ ¬ v 165 := h.g31.c4227
theorem i4228 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 64 ∨ ¬ v 166 := h.g31.c4228
theorem i4229 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 24 ∨ ¬ v 161 ∨ ¬ v 72 ∨ ¬ v 167 := h.g31.c4229
theorem i4230 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 40 ∨ ¬ v 163 := h.g31.c4230
theorem i4231 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 48 ∨ ¬ v 164 := h.g31.c4231
theorem i4232 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 56 ∨ ¬ v 165 := h.g31.c4232
theorem i4233 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 64 ∨ ¬ v 166 := h.g31.c4233
theorem i4234 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 32 ∨ ¬ v 162 ∨ ¬ v 72 ∨ ¬ v 167 := h.g32.c4234
theorem i4236 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 40 ∨ ¬ v 163 ∨ ¬ v 56 ∨ ¬ v 165 := h.g32.c4236
theorem i4237 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 40 ∨ ¬ v 163 ∨ ¬ v 64 ∨ ¬ v 166 := h.g32.c4237
theorem i4239 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 48 ∨ ¬ v 164 ∨ ¬ v 56 ∨ ¬ v 165 := h.g32.c4239
theorem i4240 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 48 ∨ ¬ v 164 ∨ ¬ v 64 ∨ ¬ v 166 := h.g32.c4240
theorem i4242 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 56 ∨ ¬ v 165 ∨ ¬ v 64 ∨ ¬ v 166 := h.g32.c4242
theorem i4243 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 56 ∨ ¬ v 165 ∨ ¬ v 72 ∨ ¬ v 167 := h.g32.c4243
theorem i4244 (v : Nat → Prop) (h : Inputs v) : v 180 ∨ ¬ v 64 ∨ ¬ v 166 ∨ ¬ v 72 ∨ ¬ v 167 := h.g32.c4244
theorem i4245 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 10 := h.g32.c4245
theorem i4246 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 11 := h.g32.c4246
theorem i4247 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 41 ∨ ¬ v 12 := h.g32.c4247
theorem i4248 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 49 ∨ ¬ v 13 := h.g32.c4248
theorem i4249 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 14 := h.g32.c4249
theorem i4250 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 65 ∨ ¬ v 15 := h.g32.c4250
theorem i4251 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 9 ∨ ¬ v 73 ∨ ¬ v 16 := h.g32.c4251
theorem i4252 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 33 ∨ ¬ v 11 := h.g32.c4252
theorem i4253 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 41 ∨ ¬ v 12 := h.g32.c4253
theorem i4254 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 49 ∨ ¬ v 13 := h.g32.c4254
theorem i4255 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 57 ∨ ¬ v 14 := h.g32.c4255
theorem i4256 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 65 ∨ ¬ v 15 := h.g32.c4256
theorem i4257 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 10 ∨ ¬ v 73 ∨ ¬ v 16 := h.g32.c4257
theorem i4258 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 41 ∨ ¬ v 12 := h.g32.c4258
theorem i4259 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 49 ∨ ¬ v 13 := h.g32.c4259
theorem i4260 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 57 ∨ ¬ v 14 := h.g32.c4260
theorem i4261 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 65 ∨ ¬ v 15 := h.g32.c4261
theorem i4262 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 73 ∨ ¬ v 16 := h.g32.c4262
theorem i4263 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 49 ∨ ¬ v 13 := h.g32.c4263
theorem i4264 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 57 ∨ ¬ v 14 := h.g32.c4264
theorem i4265 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 12 ∨ ¬ v 65 ∨ ¬ v 15 := h.g32.c4265
theorem i4267 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 57 ∨ ¬ v 14 := h.g32.c4267
theorem i4268 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 65 ∨ ¬ v 15 := h.g32.c4268
theorem i4269 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 13 ∨ ¬ v 73 ∨ ¬ v 16 := h.g32.c4269
theorem i4270 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 65 ∨ ¬ v 15 := h.g32.c4270
theorem i4271 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 14 ∨ ¬ v 73 ∨ ¬ v 16 := h.g32.c4271
theorem i4272 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 15 ∨ ¬ v 73 ∨ ¬ v 16 := h.g32.c4272
theorem i4274 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 33 ∨ ¬ v 80 := h.g32.c4274
theorem i4275 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 41 ∨ ¬ v 81 := h.g32.c4275
theorem i4276 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 49 ∨ ¬ v 82 := h.g32.c4276
theorem i4277 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 57 ∨ ¬ v 83 := h.g32.c4277
theorem i4278 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 65 ∨ ¬ v 84 := h.g32.c4278
theorem i4279 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 78 ∨ ¬ v 73 ∨ ¬ v 85 := h.g32.c4279
theorem i4286 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 41 ∨ ¬ v 81 := h.g32.c4286
theorem i4287 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 49 ∨ ¬ v 82 := h.g32.c4287
theorem i4288 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 57 ∨ ¬ v 83 := h.g32.c4288
theorem i4289 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 80 ∨ ¬ v 65 ∨ ¬ v 84 := h.g32.c4289
theorem i4293 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 81 ∨ ¬ v 65 ∨ ¬ v 84 := h.g32.c4293
theorem i4295 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 82 ∨ ¬ v 57 ∨ ¬ v 83 := h.g32.c4295
theorem i4296 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 82 ∨ ¬ v 65 ∨ ¬ v 84 := h.g32.c4296
theorem i4297 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 82 ∨ ¬ v 73 ∨ ¬ v 85 := h.g32.c4297
theorem i4298 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 83 ∨ ¬ v 65 ∨ ¬ v 84 := h.g32.c4298
theorem i4299 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 83 ∨ ¬ v 73 ∨ ¬ v 85 := h.g32.c4299
theorem i4300 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 84 ∨ ¬ v 73 ∨ ¬ v 85 := h.g32.c4300
theorem i4301 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 25 ∨ ¬ v 96 := h.g32.c4301
theorem i4303 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 41 ∨ ¬ v 98 := h.g32.c4303
theorem i4304 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 49 ∨ ¬ v 99 := h.g32.c4304
theorem i4305 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 57 ∨ ¬ v 100 := h.g32.c4305
theorem i4306 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 65 ∨ ¬ v 101 := h.g32.c4306
theorem i4307 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 ∨ ¬ v 73 ∨ ¬ v 102 := h.g32.c4307
theorem i4309 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 41 ∨ ¬ v 98 := h.g32.c4309
theorem i4310 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 49 ∨ ¬ v 99 := h.g32.c4310
theorem i4311 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 57 ∨ ¬ v 100 := h.g32.c4311
theorem i4312 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 65 ∨ ¬ v 101 := h.g32.c4312
theorem i4313 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 96 ∨ ¬ v 73 ∨ ¬ v 102 := h.g32.c4313
theorem i4314 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 97 ∨ ¬ v 41 ∨ ¬ v 98 := h.g32.c4314
theorem i4319 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 98 ∨ ¬ v 49 ∨ ¬ v 99 := h.g32.c4319
theorem i4320 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 98 ∨ ¬ v 57 ∨ ¬ v 100 := h.g32.c4320
theorem i4321 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 98 ∨ ¬ v 65 ∨ ¬ v 101 := h.g32.c4321
theorem i4323 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 99 ∨ ¬ v 57 ∨ ¬ v 100 := h.g32.c4323
theorem i4324 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 99 ∨ ¬ v 65 ∨ ¬ v 101 := h.g32.c4324
theorem i4325 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 99 ∨ ¬ v 73 ∨ ¬ v 102 := h.g32.c4325
theorem i4326 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 100 ∨ ¬ v 65 ∨ ¬ v 101 := h.g32.c4326
theorem i4327 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 100 ∨ ¬ v 73 ∨ ¬ v 102 := h.g32.c4327
theorem i4328 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 101 ∨ ¬ v 73 ∨ ¬ v 102 := h.g32.c4328
theorem i4329 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 25 ∨ ¬ v 109 := h.g32.c4329
theorem i4330 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 33 ∨ ¬ v 110 := h.g32.c4330
theorem i4332 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 49 ∨ ¬ v 112 := h.g32.c4332
theorem i4333 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 57 ∨ ¬ v 113 := h.g32.c4333
theorem i4334 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 108 ∨ ¬ v 65 ∨ ¬ v 114 := h.g32.c4334
theorem i4336 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 109 ∨ ¬ v 33 ∨ ¬ v 110 := h.g32.c4336
theorem i4338 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 109 ∨ ¬ v 49 ∨ ¬ v 112 := h.g32.c4338
theorem i4341 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 109 ∨ ¬ v 73 ∨ ¬ v 115 := h.g33.c4341
theorem i4343 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 49 ∨ ¬ v 112 := h.g33.c4343
theorem i4344 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 57 ∨ ¬ v 113 := h.g33.c4344
theorem i4345 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 65 ∨ ¬ v 114 := h.g33.c4345
theorem i4346 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 110 ∨ ¬ v 73 ∨ ¬ v 115 := h.g33.c4346
theorem i4351 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 112 ∨ ¬ v 57 ∨ ¬ v 113 := h.g33.c4351
theorem i4352 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 112 ∨ ¬ v 65 ∨ ¬ v 114 := h.g33.c4352
theorem i4353 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 112 ∨ ¬ v 73 ∨ ¬ v 115 := h.g33.c4353
theorem i4355 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 113 ∨ ¬ v 73 ∨ ¬ v 115 := h.g33.c4355
theorem i4356 (v : Nat → Prop) (h : Inputs v) : ¬ v 65 ∨ ¬ v 114 ∨ ¬ v 73 ∨ ¬ v 115 := h.g33.c4356
theorem i4357 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 90 ∨ v 121 := h.g33.c4357
theorem i4359 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 25 ∨ v 122 := h.g33.c4359
theorem i4360 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 25 ∨ ¬ v 122 := h.g33.c4360
theorem i4361 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 33 ∨ v 123 := h.g33.c4361
theorem i4362 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 33 ∨ ¬ v 123 := h.g33.c4362
theorem i4364 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 41 ∨ ¬ v 124 := h.g33.c4364
theorem i4365 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 49 ∨ v 125 := h.g33.c4365
theorem i4366 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 49 ∨ ¬ v 125 := h.g33.c4366
theorem i4367 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 57 ∨ v 126 := h.g33.c4367
theorem i4368 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 57 ∨ ¬ v 126 := h.g33.c4368
theorem i4370 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 65 ∨ ¬ v 127 := h.g33.c4370
theorem i4372 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 73 ∨ ¬ v 128 := h.g33.c4372
theorem i4373 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 25 ∨ ¬ v 122 := h.g33.c4373
theorem i4374 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 33 ∨ ¬ v 123 := h.g33.c4374
theorem i4375 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 41 ∨ ¬ v 124 := h.g33.c4375
theorem i4376 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 49 ∨ ¬ v 125 := h.g33.c4376
theorem i4377 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 57 ∨ ¬ v 126 := h.g33.c4377
theorem i4378 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 90 ∨ ¬ v 121 ∨ ¬ v 65 ∨ ¬ v 127 := h.g33.c4378
theorem i4383 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 25 ∨ ¬ v 122 ∨ ¬ v 57 ∨ ¬ v 126 := h.g33.c4383
theorem i4386 (v : Nat → Prop) (h : Inputs v) : v 181 ∨ ¬ v 33 ∨ ¬ v 123 ∨ ¬ v 41 ∨ ¬ v 124 := h.g33.c4386
theorem i4401 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 90 ∨ v 134 := h.g33.c4401
theorem i4402 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 90 ∨ ¬ v 134 := h.g33.c4402
theorem i4403 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 25 ∨ v 135 := h.g33.c4403
theorem i4404 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 25 ∨ ¬ v 135 := h.g33.c4404
theorem i4406 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 33 ∨ ¬ v 136 := h.g33.c4406
theorem i4408 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 41 ∨ ¬ v 137 := h.g33.c4408
theorem i4409 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 49 ∨ v 138 := h.g33.c4409
theorem i4410 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 49 ∨ ¬ v 138 := h.g33.c4410
theorem i4411 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 57 ∨ v 139 := h.g33.c4411
theorem i4412 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 57 ∨ ¬ v 139 := h.g33.c4412
theorem i4414 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 65 ∨ ¬ v 140 := h.g33.c4414
theorem i4416 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 73 ∨ ¬ v 141 := h.g33.c4416
theorem i4417 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 25 ∨ ¬ v 135 := h.g33.c4417
theorem i4418 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 33 ∨ ¬ v 136 := h.g33.c4418
theorem i4419 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 41 ∨ ¬ v 137 := h.g33.c4419
theorem i4420 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 49 ∨ ¬ v 138 := h.g33.c4420
theorem i4421 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 57 ∨ ¬ v 139 := h.g33.c4421
theorem i4422 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 65 ∨ ¬ v 140 := h.g33.c4422
theorem i4423 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 90 ∨ ¬ v 134 ∨ ¬ v 73 ∨ ¬ v 141 := h.g33.c4423
theorem i4425 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 41 ∨ ¬ v 137 := h.g33.c4425
theorem i4426 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 49 ∨ ¬ v 138 := h.g33.c4426
theorem i4427 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 57 ∨ ¬ v 139 := h.g33.c4427
theorem i4428 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 25 ∨ ¬ v 135 ∨ ¬ v 65 ∨ ¬ v 140 := h.g33.c4428
theorem i4430 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 33 ∨ ¬ v 136 ∨ ¬ v 41 ∨ ¬ v 137 := h.g33.c4430
theorem i4431 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 33 ∨ ¬ v 136 ∨ ¬ v 49 ∨ ¬ v 138 := h.g33.c4431
theorem i4439 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 57 ∨ ¬ v 139 := h.g33.c4439
theorem i4440 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 65 ∨ ¬ v 140 := h.g33.c4440
theorem i4441 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 49 ∨ ¬ v 138 ∨ ¬ v 73 ∨ ¬ v 141 := h.g33.c4441
theorem i4442 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 57 ∨ ¬ v 139 ∨ ¬ v 65 ∨ ¬ v 140 := h.g33.c4442
theorem i4444 (v : Nat → Prop) (h : Inputs v) : v 182 ∨ ¬ v 65 ∨ ¬ v 140 ∨ ¬ v 73 ∨ ¬ v 141 := h.g33.c4444
theorem i4445 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 90 ∨ v 147 := h.g33.c4445
theorem i4446 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 90 ∨ ¬ v 147 := h.g33.c4446
theorem i4447 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 25 ∨ v 148 := h.g33.c4447
theorem i4448 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 25 ∨ ¬ v 148 := h.g33.c4448
theorem i4449 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 33 ∨ v 149 := h.g33.c4449
theorem i4450 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 33 ∨ ¬ v 149 := h.g33.c4450
theorem i4452 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 41 ∨ ¬ v 150 := h.g33.c4452
theorem i4453 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 49 ∨ v 151 := h.g33.c4453
theorem i4454 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 49 ∨ ¬ v 151 := h.g33.c4454
theorem i4455 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 57 ∨ v 152 := h.g33.c4455
theorem i4456 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 57 ∨ ¬ v 152 := h.g33.c4456
theorem i4457 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ ¬ v 65 ∨ v 153 := h.g33.c4457
theorem i4458 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 65 ∨ ¬ v 153 := h.g33.c4458
theorem i4460 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 73 ∨ ¬ v 154 := h.g33.c4460
theorem i4461 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 25 ∨ ¬ v 148 := h.g33.c4461
theorem i4464 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 49 ∨ ¬ v 151 := h.g33.c4464
theorem i4465 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 57 ∨ ¬ v 152 := h.g33.c4465
theorem i4467 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 90 ∨ ¬ v 147 ∨ ¬ v 73 ∨ ¬ v 154 := h.g33.c4467
theorem i4475 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 33 ∨ ¬ v 149 ∨ ¬ v 49 ∨ ¬ v 151 := h.g33.c4475
theorem i4483 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 49 ∨ ¬ v 151 ∨ ¬ v 57 ∨ ¬ v 152 := h.g33.c4483
theorem i4484 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 49 ∨ ¬ v 151 ∨ ¬ v 65 ∨ ¬ v 153 := h.g34.c4484
theorem i4486 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 57 ∨ ¬ v 152 ∨ ¬ v 65 ∨ ¬ v 153 := h.g34.c4486
theorem i4487 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 57 ∨ ¬ v 152 ∨ ¬ v 73 ∨ ¬ v 154 := h.g34.c4487
theorem i4488 (v : Nat → Prop) (h : Inputs v) : v 183 ∨ ¬ v 65 ∨ ¬ v 153 ∨ ¬ v 73 ∨ ¬ v 154 := h.g34.c4488
theorem i4489 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 90 ∨ v 160 := h.g34.c4489
theorem i4490 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 90 ∨ ¬ v 160 := h.g34.c4490
theorem i4491 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 25 ∨ v 161 := h.g34.c4491
theorem i4493 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 33 ∨ v 162 := h.g34.c4493
theorem i4494 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 33 ∨ ¬ v 162 := h.g34.c4494
theorem i4496 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 41 ∨ ¬ v 163 := h.g34.c4496
theorem i4497 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 49 ∨ v 164 := h.g34.c4497
theorem i4499 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 57 ∨ v 165 := h.g34.c4499
theorem i4503 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ ¬ v 73 ∨ v 167 := h.g34.c4503
theorem i4510 (v : Nat → Prop) (h : Inputs v) : v 184 ∨ ¬ v 90 ∨ ¬ v 160 ∨ ¬ v 65 ∨ ¬ v 166 := h.g34.c4510
theorem i4516 (v : Nat → Prop) (h : Inputs v) : v 184 ∨ ¬ v 25 ∨ ¬ v 161 ∨ ¬ v 65 ∨ ¬ v 166 := h.g34.c4516
theorem i4530 (v : Nat → Prop) (h : Inputs v) : v 184 ∨ ¬ v 57 ∨ ¬ v 165 ∨ ¬ v 65 ∨ ¬ v 166 := h.g34.c4530
theorem i4532 (v : Nat → Prop) (h : Inputs v) : v 184 ∨ ¬ v 65 ∨ ¬ v 166 ∨ ¬ v 73 ∨ ¬ v 167 := h.g34.c4532
theorem i4534 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 11 ∨ ¬ v 80 := h.g34.c4534
theorem i4535 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 12 ∨ ¬ v 81 := h.g34.c4535
theorem i4536 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 13 ∨ ¬ v 82 := h.g34.c4536
theorem i4537 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 14 ∨ ¬ v 83 := h.g34.c4537
theorem i4538 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 78 ∨ ¬ v 15 ∨ ¬ v 84 := h.g34.c4538
theorem i4542 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 13 ∨ ¬ v 82 := h.g34.c4542
theorem i4543 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 14 ∨ ¬ v 83 := h.g34.c4543
theorem i4544 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 79 ∨ ¬ v 15 ∨ ¬ v 84 := h.g34.c4544
theorem i4546 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 12 ∨ ¬ v 81 := h.g34.c4546
theorem i4547 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 13 ∨ ¬ v 82 := h.g34.c4547
theorem i4548 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 14 ∨ ¬ v 83 := h.g34.c4548
theorem i4549 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 15 ∨ ¬ v 84 := h.g34.c4549
theorem i4550 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 80 ∨ ¬ v 16 ∨ ¬ v 85 := h.g34.c4550
theorem i4551 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 13 ∨ ¬ v 82 := h.g34.c4551
theorem i4552 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 14 ∨ ¬ v 83 := h.g34.c4552
theorem i4553 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 15 ∨ ¬ v 84 := h.g34.c4553
theorem i4554 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 81 ∨ ¬ v 16 ∨ ¬ v 85 := h.g34.c4554
theorem i4555 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 82 ∨ ¬ v 14 ∨ ¬ v 83 := h.g34.c4555
theorem i4556 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 82 ∨ ¬ v 15 ∨ ¬ v 84 := h.g34.c4556
theorem i4557 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 82 ∨ ¬ v 16 ∨ ¬ v 85 := h.g34.c4557
theorem i4558 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 83 ∨ ¬ v 15 ∨ ¬ v 84 := h.g34.c4558
theorem i4559 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 83 ∨ ¬ v 16 ∨ ¬ v 85 := h.g34.c4559
theorem i4560 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 84 ∨ ¬ v 16 ∨ ¬ v 85 := h.g34.c4560
theorem i4561 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 10 ∨ ¬ v 96 := h.g34.c4561
theorem i4562 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 11 ∨ ¬ v 97 := h.g34.c4562
theorem i4563 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 12 ∨ ¬ v 98 := h.g34.c4563
theorem i4564 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 13 ∨ ¬ v 99 := h.g34.c4564
theorem i4565 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 14 ∨ ¬ v 100 := h.g34.c4565
theorem i4566 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 15 ∨ ¬ v 101 := h.g34.c4566
theorem i4567 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 95 ∨ ¬ v 16 ∨ ¬ v 102 := h.g34.c4567
theorem i4568 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 11 ∨ ¬ v 97 := h.g34.c4568
theorem i4569 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 12 ∨ ¬ v 98 := h.g34.c4569
theorem i4570 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 13 ∨ ¬ v 99 := h.g34.c4570
theorem i4571 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 14 ∨ ¬ v 100 := h.g34.c4571
theorem i4572 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 15 ∨ ¬ v 101 := h.g34.c4572
theorem i4573 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 96 ∨ ¬ v 16 ∨ ¬ v 102 := h.g34.c4573
theorem i4579 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 13 ∨ ¬ v 99 := h.g34.c4579
theorem i4580 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 14 ∨ ¬ v 100 := h.g34.c4580
theorem i4581 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 15 ∨ ¬ v 101 := h.g34.c4581
theorem i4582 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 98 ∨ ¬ v 16 ∨ ¬ v 102 := h.g34.c4582
theorem i4583 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 99 ∨ ¬ v 14 ∨ ¬ v 100 := h.g34.c4583
theorem i4584 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 99 ∨ ¬ v 15 ∨ ¬ v 101 := h.g34.c4584
theorem i4585 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 99 ∨ ¬ v 16 ∨ ¬ v 102 := h.g34.c4585
theorem i4586 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 100 ∨ ¬ v 15 ∨ ¬ v 101 := h.g34.c4586
theorem i4587 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 100 ∨ ¬ v 16 ∨ ¬ v 102 := h.g34.c4587
theorem i4588 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 101 ∨ ¬ v 16 ∨ ¬ v 102 := h.g34.c4588
theorem i4589 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 10 ∨ ¬ v 109 := h.g34.c4589
theorem i4590 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 11 ∨ ¬ v 110 := h.g34.c4590
theorem i4592 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 13 ∨ ¬ v 112 := h.g34.c4592
theorem i4593 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 14 ∨ ¬ v 113 := h.g34.c4593
theorem i4594 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 15 ∨ ¬ v 114 := h.g34.c4594
theorem i4595 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 108 ∨ ¬ v 16 ∨ ¬ v 115 := h.g34.c4595
theorem i4596 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 11 ∨ ¬ v 110 := h.g34.c4596
theorem i4598 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 13 ∨ ¬ v 112 := h.g34.c4598
theorem i4599 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 14 ∨ ¬ v 113 := h.g34.c4599
theorem i4600 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 15 ∨ ¬ v 114 := h.g34.c4600
theorem i4601 (v : Nat → Prop) (h : Inputs v) : ¬ v 10 ∨ ¬ v 109 ∨ ¬ v 16 ∨ ¬ v 115 := h.g34.c4601
theorem i4603 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 13 ∨ ¬ v 112 := h.g34.c4603
theorem i4604 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 14 ∨ ¬ v 113 := h.g34.c4604
theorem i4605 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 15 ∨ ¬ v 114 := h.g34.c4605
theorem i4606 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 110 ∨ ¬ v 16 ∨ ¬ v 115 := h.g34.c4606
theorem i4610 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 111 ∨ ¬ v 16 ∨ ¬ v 115 := h.g34.c4610
theorem i4611 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 112 ∨ ¬ v 14 ∨ ¬ v 113 := h.g34.c4611
theorem i4612 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 112 ∨ ¬ v 15 ∨ ¬ v 114 := h.g35.c4612
theorem i4613 (v : Nat → Prop) (h : Inputs v) : ¬ v 13 ∨ ¬ v 112 ∨ ¬ v 16 ∨ ¬ v 115 := h.g35.c4613
theorem i4614 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 113 ∨ ¬ v 15 ∨ ¬ v 114 := h.g35.c4614
theorem i4615 (v : Nat → Prop) (h : Inputs v) : ¬ v 14 ∨ ¬ v 113 ∨ ¬ v 16 ∨ ¬ v 115 := h.g35.c4615
theorem i4616 (v : Nat → Prop) (h : Inputs v) : ¬ v 15 ∨ ¬ v 114 ∨ ¬ v 16 ∨ ¬ v 115 := h.g35.c4616
theorem i4618 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 9 ∨ ¬ v 121 := h.g35.c4618
theorem i4619 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 10 ∨ v 122 := h.g35.c4619
theorem i4620 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 10 ∨ ¬ v 122 := h.g35.c4620
theorem i4622 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 11 ∨ ¬ v 123 := h.g35.c4622
theorem i4623 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 12 ∨ v 124 := h.g35.c4623
theorem i4624 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 12 ∨ ¬ v 124 := h.g35.c4624
theorem i4625 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 13 ∨ v 125 := h.g35.c4625
theorem i4626 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 13 ∨ ¬ v 125 := h.g35.c4626
theorem i4627 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 14 ∨ v 126 := h.g35.c4627
theorem i4628 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 14 ∨ ¬ v 126 := h.g35.c4628
theorem i4629 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 15 ∨ v 127 := h.g35.c4629
theorem i4630 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 15 ∨ ¬ v 127 := h.g35.c4630
theorem i4631 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 16 ∨ v 128 := h.g35.c4631
theorem i4632 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ v 16 ∨ ¬ v 128 := h.g35.c4632
theorem i4633 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 10 ∨ ¬ v 122 := h.g35.c4633
theorem i4634 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 11 ∨ ¬ v 123 := h.g35.c4634
theorem i4635 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 12 ∨ ¬ v 124 := h.g35.c4635
theorem i4636 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 13 ∨ ¬ v 125 := h.g35.c4636
theorem i4637 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 14 ∨ ¬ v 126 := h.g35.c4637
theorem i4638 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 15 ∨ ¬ v 127 := h.g35.c4638
theorem i4639 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 9 ∨ ¬ v 121 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4639
theorem i4640 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 11 ∨ ¬ v 123 := h.g35.c4640
theorem i4641 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 12 ∨ ¬ v 124 := h.g35.c4641
theorem i4642 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 13 ∨ ¬ v 125 := h.g35.c4642
theorem i4643 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 14 ∨ ¬ v 126 := h.g35.c4643
theorem i4644 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 15 ∨ ¬ v 127 := h.g35.c4644
theorem i4645 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 10 ∨ ¬ v 122 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4645
theorem i4646 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 12 ∨ ¬ v 124 := h.g35.c4646
theorem i4647 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 13 ∨ ¬ v 125 := h.g35.c4647
theorem i4648 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 14 ∨ ¬ v 126 := h.g35.c4648
theorem i4649 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 15 ∨ ¬ v 127 := h.g35.c4649
theorem i4650 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 11 ∨ ¬ v 123 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4650
theorem i4652 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 12 ∨ ¬ v 124 ∨ ¬ v 14 ∨ ¬ v 126 := h.g35.c4652
theorem i4653 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 12 ∨ ¬ v 124 ∨ ¬ v 15 ∨ ¬ v 127 := h.g35.c4653
theorem i4654 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 12 ∨ ¬ v 124 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4654
theorem i4655 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 13 ∨ ¬ v 125 ∨ ¬ v 14 ∨ ¬ v 126 := h.g35.c4655
theorem i4656 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 13 ∨ ¬ v 125 ∨ ¬ v 15 ∨ ¬ v 127 := h.g35.c4656
theorem i4657 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 13 ∨ ¬ v 125 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4657
theorem i4658 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 14 ∨ ¬ v 126 ∨ ¬ v 15 ∨ ¬ v 127 := h.g35.c4658
theorem i4659 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 14 ∨ ¬ v 126 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4659
theorem i4660 (v : Nat → Prop) (h : Inputs v) : v 185 ∨ ¬ v 15 ∨ ¬ v 127 ∨ ¬ v 16 ∨ ¬ v 128 := h.g35.c4660
theorem i4662 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 9 ∨ ¬ v 134 := h.g35.c4662
theorem i4663 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 10 ∨ v 135 := h.g35.c4663
theorem i4664 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 10 ∨ ¬ v 135 := h.g35.c4664
theorem i4665 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 11 ∨ v 136 := h.g35.c4665
theorem i4666 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 11 ∨ ¬ v 136 := h.g35.c4666
theorem i4667 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 12 ∨ v 137 := h.g35.c4667
theorem i4668 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 12 ∨ ¬ v 137 := h.g35.c4668
theorem i4669 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 13 ∨ v 138 := h.g35.c4669
theorem i4670 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 13 ∨ ¬ v 138 := h.g35.c4670
theorem i4672 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 14 ∨ ¬ v 139 := h.g35.c4672
theorem i4673 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 15 ∨ v 140 := h.g35.c4673
theorem i4674 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 15 ∨ ¬ v 140 := h.g35.c4674
theorem i4676 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 16 ∨ ¬ v 141 := h.g35.c4676
theorem i4677 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 10 ∨ ¬ v 135 := h.g35.c4677
theorem i4678 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 11 ∨ ¬ v 136 := h.g35.c4678
theorem i4679 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 12 ∨ ¬ v 137 := h.g35.c4679
theorem i4680 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 13 ∨ ¬ v 138 := h.g35.c4680
theorem i4681 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 14 ∨ ¬ v 139 := h.g35.c4681
theorem i4682 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 9 ∨ ¬ v 134 ∨ ¬ v 15 ∨ ¬ v 140 := h.g35.c4682
theorem i4684 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 11 ∨ ¬ v 136 := h.g35.c4684
theorem i4685 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 12 ∨ ¬ v 137 := h.g35.c4685
theorem i4686 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 13 ∨ ¬ v 138 := h.g35.c4686
theorem i4687 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 14 ∨ ¬ v 139 := h.g35.c4687
theorem i4688 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 15 ∨ ¬ v 140 := h.g35.c4688
theorem i4689 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 10 ∨ ¬ v 135 ∨ ¬ v 16 ∨ ¬ v 141 := h.g35.c4689
theorem i4690 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 12 ∨ ¬ v 137 := h.g35.c4690
theorem i4691 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 13 ∨ ¬ v 138 := h.g35.c4691
theorem i4692 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 14 ∨ ¬ v 139 := h.g35.c4692
theorem i4693 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 15 ∨ ¬ v 140 := h.g35.c4693
theorem i4694 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 11 ∨ ¬ v 136 ∨ ¬ v 16 ∨ ¬ v 141 := h.g35.c4694
theorem i4695 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 13 ∨ ¬ v 138 := h.g35.c4695
theorem i4696 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 14 ∨ ¬ v 139 := h.g35.c4696
theorem i4697 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 15 ∨ ¬ v 140 := h.g35.c4697
theorem i4698 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 12 ∨ ¬ v 137 ∨ ¬ v 16 ∨ ¬ v 141 := h.g35.c4698
theorem i4699 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 13 ∨ ¬ v 138 ∨ ¬ v 14 ∨ ¬ v 139 := h.g36.c4699
theorem i4700 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 13 ∨ ¬ v 138 ∨ ¬ v 15 ∨ ¬ v 140 := h.g36.c4700
theorem i4701 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 13 ∨ ¬ v 138 ∨ ¬ v 16 ∨ ¬ v 141 := h.g36.c4701
theorem i4702 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 14 ∨ ¬ v 139 ∨ ¬ v 15 ∨ ¬ v 140 := h.g36.c4702
theorem i4704 (v : Nat → Prop) (h : Inputs v) : v 186 ∨ ¬ v 15 ∨ ¬ v 140 ∨ ¬ v 16 ∨ ¬ v 141 := h.g36.c4704
theorem i4706 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 9 ∨ ¬ v 147 := h.g36.c4706
theorem i4707 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 10 ∨ v 148 := h.g36.c4707
theorem i4708 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 10 ∨ ¬ v 148 := h.g36.c4708
theorem i4709 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 11 ∨ v 149 := h.g36.c4709
theorem i4710 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 11 ∨ ¬ v 149 := h.g36.c4710
theorem i4711 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 12 ∨ v 150 := h.g36.c4711
theorem i4712 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 12 ∨ ¬ v 150 := h.g36.c4712
theorem i4713 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 13 ∨ v 151 := h.g36.c4713
theorem i4714 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 13 ∨ ¬ v 151 := h.g36.c4714
theorem i4715 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 14 ∨ v 152 := h.g36.c4715
theorem i4716 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 14 ∨ ¬ v 152 := h.g36.c4716
theorem i4718 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 15 ∨ ¬ v 153 := h.g36.c4718
theorem i4719 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 16 ∨ v 154 := h.g36.c4719
theorem i4720 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 16 ∨ ¬ v 154 := h.g36.c4720
theorem i4721 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 10 ∨ ¬ v 148 := h.g36.c4721
theorem i4722 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 11 ∨ ¬ v 149 := h.g36.c4722
theorem i4723 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 12 ∨ ¬ v 150 := h.g36.c4723
theorem i4724 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 13 ∨ ¬ v 151 := h.g36.c4724
theorem i4725 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 14 ∨ ¬ v 152 := h.g36.c4725
theorem i4726 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 15 ∨ ¬ v 153 := h.g36.c4726
theorem i4727 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 9 ∨ ¬ v 147 ∨ ¬ v 16 ∨ ¬ v 154 := h.g36.c4727
theorem i4728 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 11 ∨ ¬ v 149 := h.g36.c4728
theorem i4729 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 12 ∨ ¬ v 150 := h.g36.c4729
theorem i4730 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 13 ∨ ¬ v 151 := h.g36.c4730
theorem i4731 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 14 ∨ ¬ v 152 := h.g36.c4731
theorem i4732 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 15 ∨ ¬ v 153 := h.g36.c4732
theorem i4733 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 10 ∨ ¬ v 148 ∨ ¬ v 16 ∨ ¬ v 154 := h.g36.c4733
theorem i4734 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 12 ∨ ¬ v 150 := h.g36.c4734
theorem i4735 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 13 ∨ ¬ v 151 := h.g36.c4735
theorem i4736 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 14 ∨ ¬ v 152 := h.g36.c4736
theorem i4737 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 11 ∨ ¬ v 149 ∨ ¬ v 15 ∨ ¬ v 153 := h.g36.c4737
theorem i4739 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 13 ∨ ¬ v 151 := h.g36.c4739
theorem i4740 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 14 ∨ ¬ v 152 := h.g36.c4740
theorem i4741 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 15 ∨ ¬ v 153 := h.g36.c4741
theorem i4742 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 12 ∨ ¬ v 150 ∨ ¬ v 16 ∨ ¬ v 154 := h.g36.c4742
theorem i4743 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 13 ∨ ¬ v 151 ∨ ¬ v 14 ∨ ¬ v 152 := h.g36.c4743
theorem i4744 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 13 ∨ ¬ v 151 ∨ ¬ v 15 ∨ ¬ v 153 := h.g36.c4744
theorem i4745 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 13 ∨ ¬ v 151 ∨ ¬ v 16 ∨ ¬ v 154 := h.g36.c4745
theorem i4746 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 14 ∨ ¬ v 152 ∨ ¬ v 15 ∨ ¬ v 153 := h.g36.c4746
theorem i4747 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 14 ∨ ¬ v 152 ∨ ¬ v 16 ∨ ¬ v 154 := h.g36.c4747
theorem i4748 (v : Nat → Prop) (h : Inputs v) : v 187 ∨ ¬ v 15 ∨ ¬ v 153 ∨ ¬ v 16 ∨ ¬ v 154 := h.g36.c4748
theorem i4749 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 9 ∨ v 160 := h.g36.c4749
theorem i4750 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 9 ∨ ¬ v 160 := h.g36.c4750
theorem i4751 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 10 ∨ v 161 := h.g36.c4751
theorem i4752 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 10 ∨ ¬ v 161 := h.g36.c4752
theorem i4753 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 11 ∨ v 162 := h.g36.c4753
theorem i4754 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 11 ∨ ¬ v 162 := h.g36.c4754
theorem i4755 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 12 ∨ v 163 := h.g36.c4755
theorem i4756 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 12 ∨ ¬ v 163 := h.g36.c4756
theorem i4757 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 13 ∨ v 164 := h.g36.c4757
theorem i4758 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 13 ∨ ¬ v 164 := h.g36.c4758
theorem i4759 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 14 ∨ v 165 := h.g36.c4759
theorem i4760 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 14 ∨ ¬ v 165 := h.g36.c4760
theorem i4761 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 15 ∨ v 166 := h.g36.c4761
theorem i4762 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 15 ∨ ¬ v 166 := h.g36.c4762
theorem i4764 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 16 ∨ ¬ v 167 := h.g36.c4764
theorem i4765 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 10 ∨ ¬ v 161 := h.g36.c4765
theorem i4766 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 11 ∨ ¬ v 162 := h.g36.c4766
theorem i4768 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 13 ∨ ¬ v 164 := h.g36.c4768
theorem i4769 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 14 ∨ ¬ v 165 := h.g36.c4769
theorem i4770 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 9 ∨ ¬ v 160 ∨ ¬ v 15 ∨ ¬ v 166 := h.g36.c4770
theorem i4772 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 11 ∨ ¬ v 162 := h.g36.c4772
theorem i4773 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 12 ∨ ¬ v 163 := h.g36.c4773
theorem i4774 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 13 ∨ ¬ v 164 := h.g36.c4774
theorem i4775 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 14 ∨ ¬ v 165 := h.g36.c4775
theorem i4776 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 15 ∨ ¬ v 166 := h.g36.c4776
theorem i4777 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 10 ∨ ¬ v 161 ∨ ¬ v 16 ∨ ¬ v 167 := h.g36.c4777
theorem i4778 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 12 ∨ ¬ v 163 := h.g36.c4778
theorem i4779 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 13 ∨ ¬ v 164 := h.g36.c4779
theorem i4780 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 14 ∨ ¬ v 165 := h.g36.c4780
theorem i4781 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 15 ∨ ¬ v 166 := h.g36.c4781
theorem i4782 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 11 ∨ ¬ v 162 ∨ ¬ v 16 ∨ ¬ v 167 := h.g36.c4782
theorem i4783 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 13 ∨ ¬ v 164 := h.g36.c4783
theorem i4784 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 14 ∨ ¬ v 165 := h.g36.c4784
theorem i4785 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 15 ∨ ¬ v 166 := h.g36.c4785
theorem i4786 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 12 ∨ ¬ v 163 ∨ ¬ v 16 ∨ ¬ v 167 := h.g37.c4786
theorem i4787 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 13 ∨ ¬ v 164 ∨ ¬ v 14 ∨ ¬ v 165 := h.g37.c4787
theorem i4788 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 13 ∨ ¬ v 164 ∨ ¬ v 15 ∨ ¬ v 166 := h.g37.c4788
theorem i4790 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 14 ∨ ¬ v 165 ∨ ¬ v 15 ∨ ¬ v 166 := h.g37.c4790
theorem i4791 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 14 ∨ ¬ v 165 ∨ ¬ v 16 ∨ ¬ v 167 := h.g37.c4791
theorem i4792 (v : Nat → Prop) (h : Inputs v) : v 188 ∨ ¬ v 15 ∨ ¬ v 166 ∨ ¬ v 16 ∨ ¬ v 167 := h.g37.c4792
theorem i4793 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 79 ∨ ¬ v 96 := h.g37.c4793
theorem i4794 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 80 ∨ ¬ v 97 := h.g37.c4794
theorem i4795 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 81 ∨ ¬ v 98 := h.g37.c4795
theorem i4796 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 82 ∨ ¬ v 99 := h.g37.c4796
theorem i4797 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 83 ∨ ¬ v 100 := h.g37.c4797
theorem i4798 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 84 ∨ ¬ v 101 := h.g37.c4798
theorem i4799 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 95 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4799
theorem i4801 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 81 ∨ ¬ v 98 := h.g37.c4801
theorem i4802 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 82 ∨ ¬ v 99 := h.g37.c4802
theorem i4803 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 83 ∨ ¬ v 100 := h.g37.c4803
theorem i4804 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 84 ∨ ¬ v 101 := h.g37.c4804
theorem i4805 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 96 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4805
theorem i4806 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 81 ∨ ¬ v 98 := h.g37.c4806
theorem i4808 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 83 ∨ ¬ v 100 := h.g37.c4808
theorem i4809 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 84 ∨ ¬ v 101 := h.g37.c4809
theorem i4810 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 97 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4810
theorem i4811 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 82 ∨ ¬ v 99 := h.g37.c4811
theorem i4812 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 83 ∨ ¬ v 100 := h.g37.c4812
theorem i4813 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 84 ∨ ¬ v 101 := h.g37.c4813
theorem i4814 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 98 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4814
theorem i4815 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 99 ∨ ¬ v 83 ∨ ¬ v 100 := h.g37.c4815
theorem i4816 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 99 ∨ ¬ v 84 ∨ ¬ v 101 := h.g37.c4816
theorem i4817 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 99 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4817
theorem i4818 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 100 ∨ ¬ v 84 ∨ ¬ v 101 := h.g37.c4818
theorem i4819 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 100 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4819
theorem i4820 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 101 ∨ ¬ v 85 ∨ ¬ v 102 := h.g37.c4820
theorem i4822 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 80 ∨ ¬ v 110 := h.g37.c4822
theorem i4824 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 82 ∨ ¬ v 112 := h.g37.c4824
theorem i4825 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 83 ∨ ¬ v 113 := h.g37.c4825
theorem i4826 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 84 ∨ ¬ v 114 := h.g37.c4826
theorem i4827 (v : Nat → Prop) (h : Inputs v) : ¬ v 78 ∨ ¬ v 108 ∨ ¬ v 85 ∨ ¬ v 115 := h.g37.c4827
theorem i4828 (v : Nat → Prop) (h : Inputs v) : ¬ v 79 ∨ ¬ v 109 ∨ ¬ v 80 ∨ ¬ v 110 := h.g37.c4828
theorem i4834 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 81 ∨ ¬ v 111 := h.g37.c4834
theorem i4835 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 82 ∨ ¬ v 112 := h.g37.c4835
theorem i4836 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 83 ∨ ¬ v 113 := h.g37.c4836
theorem i4837 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 84 ∨ ¬ v 114 := h.g37.c4837
theorem i4838 (v : Nat → Prop) (h : Inputs v) : ¬ v 80 ∨ ¬ v 110 ∨ ¬ v 85 ∨ ¬ v 115 := h.g37.c4838
theorem i4843 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 112 ∨ ¬ v 83 ∨ ¬ v 113 := h.g37.c4843
theorem i4844 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 112 ∨ ¬ v 84 ∨ ¬ v 114 := h.g37.c4844
theorem i4845 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 112 ∨ ¬ v 85 ∨ ¬ v 115 := h.g37.c4845
theorem i4846 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 113 ∨ ¬ v 84 ∨ ¬ v 114 := h.g37.c4846
theorem i4847 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 113 ∨ ¬ v 85 ∨ ¬ v 115 := h.g37.c4847
theorem i4848 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 114 ∨ ¬ v 85 ∨ ¬ v 115 := h.g37.c4848
theorem i4849 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 78 ∨ v 121 := h.g37.c4849
theorem i4850 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 78 ∨ ¬ v 121 := h.g37.c4850
theorem i4852 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 79 ∨ ¬ v 122 := h.g37.c4852
theorem i4853 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 80 ∨ v 123 := h.g37.c4853
theorem i4854 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 80 ∨ ¬ v 123 := h.g37.c4854
theorem i4855 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 81 ∨ v 124 := h.g37.c4855
theorem i4856 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 81 ∨ ¬ v 124 := h.g37.c4856
theorem i4857 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 82 ∨ v 125 := h.g37.c4857
theorem i4859 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 83 ∨ v 126 := h.g37.c4859
theorem i4860 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 83 ∨ ¬ v 126 := h.g37.c4860
theorem i4861 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 84 ∨ v 127 := h.g37.c4861
theorem i4862 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 84 ∨ ¬ v 127 := h.g37.c4862
theorem i4863 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 85 ∨ v 128 := h.g37.c4863
theorem i4864 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 85 ∨ ¬ v 128 := h.g37.c4864
theorem i4866 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 80 ∨ ¬ v 123 := h.g37.c4866
theorem i4867 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 81 ∨ ¬ v 124 := h.g37.c4867
theorem i4868 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 82 ∨ ¬ v 125 := h.g37.c4868
theorem i4869 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 83 ∨ ¬ v 126 := h.g37.c4869
theorem i4870 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 84 ∨ ¬ v 127 := h.g37.c4870
theorem i4871 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 78 ∨ ¬ v 121 ∨ ¬ v 85 ∨ ¬ v 128 := h.g37.c4871
theorem i4878 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 81 ∨ ¬ v 124 := h.g37.c4878
theorem i4880 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 83 ∨ ¬ v 126 := h.g37.c4880
theorem i4881 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 84 ∨ ¬ v 127 := h.g37.c4881
theorem i4882 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 80 ∨ ¬ v 123 ∨ ¬ v 85 ∨ ¬ v 128 := h.g37.c4882
theorem i4884 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 81 ∨ ¬ v 124 ∨ ¬ v 83 ∨ ¬ v 126 := h.g37.c4884
theorem i4886 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 81 ∨ ¬ v 124 ∨ ¬ v 85 ∨ ¬ v 128 := h.g37.c4886
theorem i4887 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 82 ∨ ¬ v 125 ∨ ¬ v 83 ∨ ¬ v 126 := h.g37.c4887
theorem i4890 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 83 ∨ ¬ v 126 ∨ ¬ v 84 ∨ ¬ v 127 := h.g37.c4890
theorem i4892 (v : Nat → Prop) (h : Inputs v) : v 189 ∨ ¬ v 84 ∨ ¬ v 127 ∨ ¬ v 85 ∨ ¬ v 128 := h.g37.c4892
theorem i4893 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 78 ∨ v 134 := h.g37.c4893
theorem i4894 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 78 ∨ ¬ v 134 := h.g37.c4894
theorem i4896 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 79 ∨ ¬ v 135 := h.g38.c4896
theorem i4897 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 80 ∨ v 136 := h.g38.c4897
theorem i4898 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 80 ∨ ¬ v 136 := h.g38.c4898
theorem i4899 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 81 ∨ v 137 := h.g38.c4899
theorem i4900 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 81 ∨ ¬ v 137 := h.g38.c4900
theorem i4901 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 82 ∨ v 138 := h.g38.c4901
theorem i4902 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 82 ∨ ¬ v 138 := h.g38.c4902
theorem i4903 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 83 ∨ v 139 := h.g38.c4903
theorem i4904 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 83 ∨ ¬ v 139 := h.g38.c4904
theorem i4905 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 84 ∨ v 140 := h.g38.c4905
theorem i4906 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 84 ∨ ¬ v 140 := h.g38.c4906
theorem i4907 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 85 ∨ v 141 := h.g38.c4907
theorem i4908 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 85 ∨ ¬ v 141 := h.g38.c4908
theorem i4910 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 80 ∨ ¬ v 136 := h.g38.c4910
theorem i4911 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 81 ∨ ¬ v 137 := h.g38.c4911
theorem i4912 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 82 ∨ ¬ v 138 := h.g38.c4912
theorem i4913 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 83 ∨ ¬ v 139 := h.g38.c4913
theorem i4914 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 84 ∨ ¬ v 140 := h.g38.c4914
theorem i4915 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 78 ∨ ¬ v 134 ∨ ¬ v 85 ∨ ¬ v 141 := h.g38.c4915
theorem i4920 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 79 ∨ ¬ v 135 ∨ ¬ v 84 ∨ ¬ v 140 := h.g38.c4920
theorem i4922 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 81 ∨ ¬ v 137 := h.g38.c4922
theorem i4923 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 82 ∨ ¬ v 138 := h.g38.c4923
theorem i4925 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 84 ∨ ¬ v 140 := h.g38.c4925
theorem i4926 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 80 ∨ ¬ v 136 ∨ ¬ v 85 ∨ ¬ v 141 := h.g38.c4926
theorem i4927 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 82 ∨ ¬ v 138 := h.g38.c4927
theorem i4928 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 83 ∨ ¬ v 139 := h.g38.c4928
theorem i4929 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 84 ∨ ¬ v 140 := h.g38.c4929
theorem i4930 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 81 ∨ ¬ v 137 ∨ ¬ v 85 ∨ ¬ v 141 := h.g38.c4930
theorem i4931 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 82 ∨ ¬ v 138 ∨ ¬ v 83 ∨ ¬ v 139 := h.g38.c4931
theorem i4932 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 82 ∨ ¬ v 138 ∨ ¬ v 84 ∨ ¬ v 140 := h.g38.c4932
theorem i4933 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 82 ∨ ¬ v 138 ∨ ¬ v 85 ∨ ¬ v 141 := h.g38.c4933
theorem i4934 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 83 ∨ ¬ v 139 ∨ ¬ v 84 ∨ ¬ v 140 := h.g38.c4934
theorem i4936 (v : Nat → Prop) (h : Inputs v) : v 190 ∨ ¬ v 84 ∨ ¬ v 140 ∨ ¬ v 85 ∨ ¬ v 141 := h.g38.c4936
theorem i4937 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 78 ∨ v 147 := h.g38.c4937
theorem i4938 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 78 ∨ ¬ v 147 := h.g38.c4938
theorem i4940 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 79 ∨ ¬ v 148 := h.g38.c4940
theorem i4941 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 80 ∨ v 149 := h.g38.c4941
theorem i4942 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 80 ∨ ¬ v 149 := h.g38.c4942
theorem i4943 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 81 ∨ v 150 := h.g38.c4943
theorem i4944 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 81 ∨ ¬ v 150 := h.g38.c4944
theorem i4945 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 82 ∨ v 151 := h.g38.c4945
theorem i4946 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 82 ∨ ¬ v 151 := h.g38.c4946
theorem i4947 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 83 ∨ v 152 := h.g38.c4947
theorem i4948 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 83 ∨ ¬ v 152 := h.g38.c4948
theorem i4950 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 84 ∨ ¬ v 153 := h.g38.c4950
theorem i4951 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ ¬ v 85 ∨ v 154 := h.g38.c4951
theorem i4952 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 85 ∨ ¬ v 154 := h.g38.c4952
theorem i4954 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 80 ∨ ¬ v 149 := h.g38.c4954
theorem i4955 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 81 ∨ ¬ v 150 := h.g38.c4955
theorem i4956 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 82 ∨ ¬ v 151 := h.g38.c4956
theorem i4957 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 83 ∨ ¬ v 152 := h.g38.c4957
theorem i4959 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 78 ∨ ¬ v 147 ∨ ¬ v 85 ∨ ¬ v 154 := h.g38.c4959
theorem i4966 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 81 ∨ ¬ v 150 := h.g38.c4966
theorem i4967 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 82 ∨ ¬ v 151 := h.g38.c4967
theorem i4968 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 83 ∨ ¬ v 152 := h.g38.c4968
theorem i4969 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 84 ∨ ¬ v 153 := h.g38.c4969
theorem i4970 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 80 ∨ ¬ v 149 ∨ ¬ v 85 ∨ ¬ v 154 := h.g38.c4970
theorem i4971 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 82 ∨ ¬ v 151 := h.g38.c4971
theorem i4972 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 83 ∨ ¬ v 152 := h.g38.c4972
theorem i4973 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 84 ∨ ¬ v 153 := h.g38.c4973
theorem i4974 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 81 ∨ ¬ v 150 ∨ ¬ v 85 ∨ ¬ v 154 := h.g38.c4974
theorem i4975 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 82 ∨ ¬ v 151 ∨ ¬ v 83 ∨ ¬ v 152 := h.g38.c4975
theorem i4976 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 82 ∨ ¬ v 151 ∨ ¬ v 84 ∨ ¬ v 153 := h.g38.c4976
theorem i4977 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 82 ∨ ¬ v 151 ∨ ¬ v 85 ∨ ¬ v 154 := h.g38.c4977
theorem i4978 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 83 ∨ ¬ v 152 ∨ ¬ v 84 ∨ ¬ v 153 := h.g38.c4978
theorem i4979 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 83 ∨ ¬ v 152 ∨ ¬ v 85 ∨ ¬ v 154 := h.g38.c4979
theorem i4980 (v : Nat → Prop) (h : Inputs v) : v 191 ∨ ¬ v 84 ∨ ¬ v 153 ∨ ¬ v 85 ∨ ¬ v 154 := h.g38.c4980
theorem i4981 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 78 ∨ v 160 := h.g38.c4981
theorem i4982 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 78 ∨ ¬ v 160 := h.g38.c4982
theorem i4984 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 79 ∨ ¬ v 161 := h.g38.c4984
theorem i4985 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 80 ∨ v 162 := h.g38.c4985
theorem i4986 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 80 ∨ ¬ v 162 := h.g38.c4986
theorem i4988 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 81 ∨ ¬ v 163 := h.g38.c4988
theorem i4989 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 82 ∨ v 164 := h.g38.c4989
theorem i4990 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 82 ∨ ¬ v 164 := h.g38.c4990
theorem i4992 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 83 ∨ ¬ v 165 := h.g38.c4992
theorem i4994 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 84 ∨ ¬ v 166 := h.g38.c4994
theorem i4995 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ ¬ v 85 ∨ v 167 := h.g38.c4995
theorem i4998 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 80 ∨ ¬ v 162 := h.g38.c4998
theorem i4999 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 81 ∨ ¬ v 163 := h.g38.c4999
theorem i5000 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 82 ∨ ¬ v 164 := h.g39.c5000
theorem i5001 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 83 ∨ ¬ v 165 := h.g39.c5001
theorem i5002 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 78 ∨ ¬ v 160 ∨ ¬ v 84 ∨ ¬ v 166 := h.g39.c5002
theorem i5010 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 81 ∨ ¬ v 163 := h.g39.c5010
theorem i5011 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 82 ∨ ¬ v 164 := h.g39.c5011
theorem i5012 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 83 ∨ ¬ v 165 := h.g39.c5012
theorem i5013 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 80 ∨ ¬ v 162 ∨ ¬ v 84 ∨ ¬ v 166 := h.g39.c5013
theorem i5015 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 81 ∨ ¬ v 163 ∨ ¬ v 82 ∨ ¬ v 164 := h.g39.c5015
theorem i5016 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 81 ∨ ¬ v 163 ∨ ¬ v 83 ∨ ¬ v 165 := h.g39.c5016
theorem i5017 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 81 ∨ ¬ v 163 ∨ ¬ v 84 ∨ ¬ v 166 := h.g39.c5017
theorem i5019 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 82 ∨ ¬ v 164 ∨ ¬ v 83 ∨ ¬ v 165 := h.g39.c5019
theorem i5020 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 82 ∨ ¬ v 164 ∨ ¬ v 84 ∨ ¬ v 166 := h.g39.c5020
theorem i5021 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 82 ∨ ¬ v 164 ∨ ¬ v 85 ∨ ¬ v 167 := h.g39.c5021
theorem i5022 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 83 ∨ ¬ v 165 ∨ ¬ v 84 ∨ ¬ v 166 := h.g39.c5022
theorem i5023 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 83 ∨ ¬ v 165 ∨ ¬ v 85 ∨ ¬ v 167 := h.g39.c5023
theorem i5024 (v : Nat → Prop) (h : Inputs v) : v 192 ∨ ¬ v 84 ∨ ¬ v 166 ∨ ¬ v 85 ∨ ¬ v 167 := h.g39.c5024
theorem i5025 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 96 ∨ ¬ v 109 := h.g39.c5025
theorem i5026 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 97 ∨ ¬ v 110 := h.g39.c5026
theorem i5027 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 98 ∨ ¬ v 111 := h.g39.c5027
theorem i5028 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 99 ∨ ¬ v 112 := h.g39.c5028
theorem i5029 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 100 ∨ ¬ v 113 := h.g39.c5029
theorem i5030 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 101 ∨ ¬ v 114 := h.g39.c5030
theorem i5031 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 108 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5031
theorem i5032 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 97 ∨ ¬ v 110 := h.g39.c5032
theorem i5033 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 98 ∨ ¬ v 111 := h.g39.c5033
theorem i5034 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 99 ∨ ¬ v 112 := h.g39.c5034
theorem i5035 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 100 ∨ ¬ v 113 := h.g39.c5035
theorem i5036 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 101 ∨ ¬ v 114 := h.g39.c5036
theorem i5037 (v : Nat → Prop) (h : Inputs v) : ¬ v 96 ∨ ¬ v 109 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5037
theorem i5039 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 99 ∨ ¬ v 112 := h.g39.c5039
theorem i5040 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 100 ∨ ¬ v 113 := h.g39.c5040
theorem i5041 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 101 ∨ ¬ v 114 := h.g39.c5041
theorem i5042 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 110 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5042
theorem i5043 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 99 ∨ ¬ v 112 := h.g39.c5043
theorem i5044 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 100 ∨ ¬ v 113 := h.g39.c5044
theorem i5045 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 101 ∨ ¬ v 114 := h.g39.c5045
theorem i5046 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 111 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5046
theorem i5047 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 112 ∨ ¬ v 100 ∨ ¬ v 113 := h.g39.c5047
theorem i5048 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 112 ∨ ¬ v 101 ∨ ¬ v 114 := h.g39.c5048
theorem i5049 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 112 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5049
theorem i5050 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 113 ∨ ¬ v 101 ∨ ¬ v 114 := h.g39.c5050
theorem i5051 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 113 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5051
theorem i5052 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 114 ∨ ¬ v 102 ∨ ¬ v 115 := h.g39.c5052
theorem i5053 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 95 ∨ v 121 := h.g39.c5053
theorem i5054 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 95 ∨ ¬ v 121 := h.g39.c5054
theorem i5055 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 96 ∨ v 122 := h.g39.c5055
theorem i5056 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 96 ∨ ¬ v 122 := h.g39.c5056
theorem i5058 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 97 ∨ ¬ v 123 := h.g39.c5058
theorem i5059 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 98 ∨ v 124 := h.g39.c5059
theorem i5060 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 98 ∨ ¬ v 124 := h.g39.c5060
theorem i5061 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 99 ∨ v 125 := h.g39.c5061
theorem i5063 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 100 ∨ v 126 := h.g39.c5063
theorem i5064 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 100 ∨ ¬ v 126 := h.g39.c5064
theorem i5065 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 101 ∨ v 127 := h.g39.c5065
theorem i5066 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 101 ∨ ¬ v 127 := h.g39.c5066
theorem i5067 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ ¬ v 102 ∨ v 128 := h.g39.c5067
theorem i5068 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 102 ∨ ¬ v 128 := h.g39.c5068
theorem i5069 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 96 ∨ ¬ v 122 := h.g39.c5069
theorem i5071 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 98 ∨ ¬ v 124 := h.g39.c5071
theorem i5072 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 99 ∨ ¬ v 125 := h.g39.c5072
theorem i5073 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 100 ∨ ¬ v 126 := h.g39.c5073
theorem i5074 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 101 ∨ ¬ v 127 := h.g39.c5074
theorem i5075 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 95 ∨ ¬ v 121 ∨ ¬ v 102 ∨ ¬ v 128 := h.g39.c5075
theorem i5077 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 98 ∨ ¬ v 124 := h.g39.c5077
theorem i5079 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 100 ∨ ¬ v 126 := h.g39.c5079
theorem i5080 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 101 ∨ ¬ v 127 := h.g39.c5080
theorem i5081 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 96 ∨ ¬ v 122 ∨ ¬ v 102 ∨ ¬ v 128 := h.g39.c5081
theorem i5088 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 98 ∨ ¬ v 124 ∨ ¬ v 100 ∨ ¬ v 126 := h.g39.c5088
theorem i5089 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 98 ∨ ¬ v 124 ∨ ¬ v 101 ∨ ¬ v 127 := h.g39.c5089
theorem i5090 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 98 ∨ ¬ v 124 ∨ ¬ v 102 ∨ ¬ v 128 := h.g39.c5090
theorem i5091 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 99 ∨ ¬ v 125 ∨ ¬ v 100 ∨ ¬ v 126 := h.g39.c5091
theorem i5092 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 99 ∨ ¬ v 125 ∨ ¬ v 101 ∨ ¬ v 127 := h.g39.c5092
theorem i5094 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 100 ∨ ¬ v 126 ∨ ¬ v 101 ∨ ¬ v 127 := h.g39.c5094
theorem i5095 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 100 ∨ ¬ v 126 ∨ ¬ v 102 ∨ ¬ v 128 := h.g39.c5095
theorem i5096 (v : Nat → Prop) (h : Inputs v) : v 193 ∨ ¬ v 101 ∨ ¬ v 127 ∨ ¬ v 102 ∨ ¬ v 128 := h.g39.c5096
theorem i5097 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 95 ∨ v 134 := h.g39.c5097
theorem i5098 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 95 ∨ ¬ v 134 := h.g39.c5098
theorem i5099 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 96 ∨ v 135 := h.g39.c5099
theorem i5100 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 96 ∨ ¬ v 135 := h.g39.c5100
theorem i5102 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 97 ∨ ¬ v 136 := h.g39.c5102
theorem i5103 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 98 ∨ v 137 := h.g40.c5103
theorem i5104 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 98 ∨ ¬ v 137 := h.g40.c5104
theorem i5105 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 99 ∨ v 138 := h.g40.c5105
theorem i5106 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 99 ∨ ¬ v 138 := h.g40.c5106
theorem i5107 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 100 ∨ v 139 := h.g40.c5107
theorem i5108 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 100 ∨ ¬ v 139 := h.g40.c5108
theorem i5109 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 101 ∨ v 140 := h.g40.c5109
theorem i5110 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 101 ∨ ¬ v 140 := h.g40.c5110
theorem i5111 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 102 ∨ v 141 := h.g40.c5111
theorem i5112 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 102 ∨ ¬ v 141 := h.g40.c5112
theorem i5113 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 96 ∨ ¬ v 135 := h.g40.c5113
theorem i5115 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 98 ∨ ¬ v 137 := h.g40.c5115
theorem i5116 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 99 ∨ ¬ v 138 := h.g40.c5116
theorem i5117 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 100 ∨ ¬ v 139 := h.g40.c5117
theorem i5118 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 101 ∨ ¬ v 140 := h.g40.c5118
theorem i5119 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 95 ∨ ¬ v 134 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5119
theorem i5121 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 98 ∨ ¬ v 137 := h.g40.c5121
theorem i5122 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 99 ∨ ¬ v 138 := h.g40.c5122
theorem i5123 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 100 ∨ ¬ v 139 := h.g40.c5123
theorem i5124 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 101 ∨ ¬ v 140 := h.g40.c5124
theorem i5125 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 96 ∨ ¬ v 135 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5125
theorem i5130 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 97 ∨ ¬ v 136 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5130
theorem i5131 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 99 ∨ ¬ v 138 := h.g40.c5131
theorem i5132 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 100 ∨ ¬ v 139 := h.g40.c5132
theorem i5133 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 101 ∨ ¬ v 140 := h.g40.c5133
theorem i5134 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 98 ∨ ¬ v 137 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5134
theorem i5135 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 99 ∨ ¬ v 138 ∨ ¬ v 100 ∨ ¬ v 139 := h.g40.c5135
theorem i5136 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 99 ∨ ¬ v 138 ∨ ¬ v 101 ∨ ¬ v 140 := h.g40.c5136
theorem i5137 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 99 ∨ ¬ v 138 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5137
theorem i5138 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 100 ∨ ¬ v 139 ∨ ¬ v 101 ∨ ¬ v 140 := h.g40.c5138
theorem i5139 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 100 ∨ ¬ v 139 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5139
theorem i5140 (v : Nat → Prop) (h : Inputs v) : v 194 ∨ ¬ v 101 ∨ ¬ v 140 ∨ ¬ v 102 ∨ ¬ v 141 := h.g40.c5140
theorem i5141 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 95 ∨ v 147 := h.g40.c5141
theorem i5142 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 95 ∨ ¬ v 147 := h.g40.c5142
theorem i5143 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 96 ∨ v 148 := h.g40.c5143
theorem i5144 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 96 ∨ ¬ v 148 := h.g40.c5144
theorem i5146 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 97 ∨ ¬ v 149 := h.g40.c5146
theorem i5147 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 98 ∨ v 150 := h.g40.c5147
theorem i5148 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 98 ∨ ¬ v 150 := h.g40.c5148
theorem i5149 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 99 ∨ v 151 := h.g40.c5149
theorem i5150 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 99 ∨ ¬ v 151 := h.g40.c5150
theorem i5151 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 100 ∨ v 152 := h.g40.c5151
theorem i5152 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 100 ∨ ¬ v 152 := h.g40.c5152
theorem i5153 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 101 ∨ v 153 := h.g40.c5153
theorem i5154 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 101 ∨ ¬ v 153 := h.g40.c5154
theorem i5155 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 102 ∨ v 154 := h.g40.c5155
theorem i5156 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ v 102 ∨ ¬ v 154 := h.g40.c5156
theorem i5157 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 96 ∨ ¬ v 148 := h.g40.c5157
theorem i5159 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 98 ∨ ¬ v 150 := h.g40.c5159
theorem i5160 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 99 ∨ ¬ v 151 := h.g40.c5160
theorem i5161 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 100 ∨ ¬ v 152 := h.g40.c5161
theorem i5162 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 101 ∨ ¬ v 153 := h.g40.c5162
theorem i5163 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 95 ∨ ¬ v 147 ∨ ¬ v 102 ∨ ¬ v 154 := h.g40.c5163
theorem i5165 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 98 ∨ ¬ v 150 := h.g40.c5165
theorem i5166 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 99 ∨ ¬ v 151 := h.g40.c5166
theorem i5167 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 100 ∨ ¬ v 152 := h.g40.c5167
theorem i5169 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 96 ∨ ¬ v 148 ∨ ¬ v 102 ∨ ¬ v 154 := h.g40.c5169
theorem i5175 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 99 ∨ ¬ v 151 := h.g40.c5175
theorem i5176 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 100 ∨ ¬ v 152 := h.g40.c5176
theorem i5177 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 101 ∨ ¬ v 153 := h.g40.c5177
theorem i5178 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 98 ∨ ¬ v 150 ∨ ¬ v 102 ∨ ¬ v 154 := h.g40.c5178
theorem i5179 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 99 ∨ ¬ v 151 ∨ ¬ v 100 ∨ ¬ v 152 := h.g40.c5179
theorem i5180 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 99 ∨ ¬ v 151 ∨ ¬ v 101 ∨ ¬ v 153 := h.g40.c5180
theorem i5181 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 99 ∨ ¬ v 151 ∨ ¬ v 102 ∨ ¬ v 154 := h.g40.c5181
theorem i5182 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 100 ∨ ¬ v 152 ∨ ¬ v 101 ∨ ¬ v 153 := h.g40.c5182
theorem i5183 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 100 ∨ ¬ v 152 ∨ ¬ v 102 ∨ ¬ v 154 := h.g40.c5183
theorem i5184 (v : Nat → Prop) (h : Inputs v) : v 195 ∨ ¬ v 101 ∨ ¬ v 153 ∨ ¬ v 102 ∨ ¬ v 154 := h.g40.c5184
theorem i5185 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 95 ∨ v 160 := h.g40.c5185
theorem i5186 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 95 ∨ ¬ v 160 := h.g40.c5186
theorem i5187 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 96 ∨ v 161 := h.g40.c5187
theorem i5188 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 96 ∨ ¬ v 161 := h.g40.c5188
theorem i5190 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 97 ∨ ¬ v 162 := h.g40.c5190
theorem i5191 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 98 ∨ v 163 := h.g40.c5191
theorem i5192 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 98 ∨ ¬ v 163 := h.g40.c5192
theorem i5193 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 99 ∨ v 164 := h.g40.c5193
theorem i5194 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 99 ∨ ¬ v 164 := h.g40.c5194
theorem i5195 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 100 ∨ v 165 := h.g40.c5195
theorem i5196 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 100 ∨ ¬ v 165 := h.g40.c5196
theorem i5197 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ ¬ v 101 ∨ v 166 := h.g40.c5197
theorem i5198 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 101 ∨ ¬ v 166 := h.g40.c5198
theorem i5200 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 102 ∨ ¬ v 167 := h.g41.c5200
theorem i5201 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 96 ∨ ¬ v 161 := h.g41.c5201
theorem i5203 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 98 ∨ ¬ v 163 := h.g41.c5203
theorem i5204 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 99 ∨ ¬ v 164 := h.g41.c5204
theorem i5205 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 100 ∨ ¬ v 165 := h.g41.c5205
theorem i5206 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 101 ∨ ¬ v 166 := h.g41.c5206
theorem i5207 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 95 ∨ ¬ v 160 ∨ ¬ v 102 ∨ ¬ v 167 := h.g41.c5207
theorem i5209 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 98 ∨ ¬ v 163 := h.g41.c5209
theorem i5210 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 99 ∨ ¬ v 164 := h.g41.c5210
theorem i5211 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 100 ∨ ¬ v 165 := h.g41.c5211
theorem i5212 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 101 ∨ ¬ v 166 := h.g41.c5212
theorem i5213 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 96 ∨ ¬ v 161 ∨ ¬ v 102 ∨ ¬ v 167 := h.g41.c5213
theorem i5219 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 99 ∨ ¬ v 164 := h.g41.c5219
theorem i5220 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 100 ∨ ¬ v 165 := h.g41.c5220
theorem i5221 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 101 ∨ ¬ v 166 := h.g41.c5221
theorem i5222 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 98 ∨ ¬ v 163 ∨ ¬ v 102 ∨ ¬ v 167 := h.g41.c5222
theorem i5223 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 99 ∨ ¬ v 164 ∨ ¬ v 100 ∨ ¬ v 165 := h.g41.c5223
theorem i5224 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 99 ∨ ¬ v 164 ∨ ¬ v 101 ∨ ¬ v 166 := h.g41.c5224
theorem i5225 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 99 ∨ ¬ v 164 ∨ ¬ v 102 ∨ ¬ v 167 := h.g41.c5225
theorem i5226 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 100 ∨ ¬ v 165 ∨ ¬ v 101 ∨ ¬ v 166 := h.g41.c5226
theorem i5227 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 100 ∨ ¬ v 165 ∨ ¬ v 102 ∨ ¬ v 167 := h.g41.c5227
theorem i5228 (v : Nat → Prop) (h : Inputs v) : v 196 ∨ ¬ v 101 ∨ ¬ v 166 ∨ ¬ v 102 ∨ ¬ v 167 := h.g41.c5228
theorem i5230 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 108 ∨ ¬ v 121 := h.g41.c5230
theorem i5231 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 109 ∨ v 122 := h.g41.c5231
theorem i5232 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 109 ∨ ¬ v 122 := h.g41.c5232
theorem i5233 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 110 ∨ v 123 := h.g41.c5233
theorem i5234 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 110 ∨ ¬ v 123 := h.g41.c5234
theorem i5236 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 111 ∨ ¬ v 124 := h.g41.c5236
theorem i5237 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 112 ∨ v 125 := h.g41.c5237
theorem i5238 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 112 ∨ ¬ v 125 := h.g41.c5238
theorem i5239 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 113 ∨ v 126 := h.g41.c5239
theorem i5240 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 113 ∨ ¬ v 126 := h.g41.c5240
theorem i5241 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 114 ∨ v 127 := h.g41.c5241
theorem i5242 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 114 ∨ ¬ v 127 := h.g41.c5242
theorem i5243 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ ¬ v 115 ∨ v 128 := h.g41.c5243
theorem i5244 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 115 ∨ ¬ v 128 := h.g41.c5244
theorem i5245 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 109 ∨ ¬ v 122 := h.g41.c5245
theorem i5246 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 110 ∨ ¬ v 123 := h.g41.c5246
theorem i5248 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 112 ∨ ¬ v 125 := h.g41.c5248
theorem i5249 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 113 ∨ ¬ v 126 := h.g41.c5249
theorem i5250 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 114 ∨ ¬ v 127 := h.g41.c5250
theorem i5251 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 108 ∨ ¬ v 121 ∨ ¬ v 115 ∨ ¬ v 128 := h.g41.c5251
theorem i5252 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 110 ∨ ¬ v 123 := h.g41.c5252
theorem i5254 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 112 ∨ ¬ v 125 := h.g41.c5254
theorem i5255 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 113 ∨ ¬ v 126 := h.g41.c5255
theorem i5256 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 114 ∨ ¬ v 127 := h.g41.c5256
theorem i5257 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 109 ∨ ¬ v 122 ∨ ¬ v 115 ∨ ¬ v 128 := h.g41.c5257
theorem i5259 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 112 ∨ ¬ v 125 := h.g41.c5259
theorem i5260 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 113 ∨ ¬ v 126 := h.g41.c5260
theorem i5261 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 114 ∨ ¬ v 127 := h.g41.c5261
theorem i5262 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 110 ∨ ¬ v 123 ∨ ¬ v 115 ∨ ¬ v 128 := h.g41.c5262
theorem i5267 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 112 ∨ ¬ v 125 ∨ ¬ v 113 ∨ ¬ v 126 := h.g41.c5267
theorem i5269 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 112 ∨ ¬ v 125 ∨ ¬ v 115 ∨ ¬ v 128 := h.g41.c5269
theorem i5270 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 113 ∨ ¬ v 126 ∨ ¬ v 114 ∨ ¬ v 127 := h.g41.c5270
theorem i5271 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 113 ∨ ¬ v 126 ∨ ¬ v 115 ∨ ¬ v 128 := h.g41.c5271
theorem i5272 (v : Nat → Prop) (h : Inputs v) : v 197 ∨ ¬ v 114 ∨ ¬ v 127 ∨ ¬ v 115 ∨ ¬ v 128 := h.g41.c5272
theorem i5273 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 108 ∨ v 134 := h.g41.c5273
theorem i5274 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 108 ∨ ¬ v 134 := h.g41.c5274
theorem i5275 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 109 ∨ v 135 := h.g41.c5275
theorem i5276 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 109 ∨ ¬ v 135 := h.g41.c5276
theorem i5277 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 110 ∨ v 136 := h.g41.c5277
theorem i5278 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 110 ∨ ¬ v 136 := h.g41.c5278
theorem i5280 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 111 ∨ ¬ v 137 := h.g41.c5280
theorem i5281 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 112 ∨ v 138 := h.g41.c5281
theorem i5282 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 112 ∨ ¬ v 138 := h.g41.c5282
theorem i5283 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 113 ∨ v 139 := h.g41.c5283
theorem i5284 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 113 ∨ ¬ v 139 := h.g41.c5284
theorem i5285 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 114 ∨ v 140 := h.g41.c5285
theorem i5286 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 114 ∨ ¬ v 140 := h.g41.c5286
theorem i5287 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ ¬ v 115 ∨ v 141 := h.g41.c5287
theorem i5288 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 115 ∨ ¬ v 141 := h.g41.c5288
theorem i5289 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 109 ∨ ¬ v 135 := h.g41.c5289
theorem i5290 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 110 ∨ ¬ v 136 := h.g41.c5290
theorem i5291 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 111 ∨ ¬ v 137 := h.g41.c5291
theorem i5292 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 112 ∨ ¬ v 138 := h.g41.c5292
theorem i5293 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 113 ∨ ¬ v 139 := h.g41.c5293
theorem i5294 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 114 ∨ ¬ v 140 := h.g41.c5294
theorem i5295 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 108 ∨ ¬ v 134 ∨ ¬ v 115 ∨ ¬ v 141 := h.g41.c5295
theorem i5296 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 110 ∨ ¬ v 136 := h.g41.c5296
theorem i5298 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 112 ∨ ¬ v 138 := h.g41.c5298
theorem i5300 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 114 ∨ ¬ v 140 := h.g42.c5300
theorem i5301 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 109 ∨ ¬ v 135 ∨ ¬ v 115 ∨ ¬ v 141 := h.g42.c5301
theorem i5303 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 112 ∨ ¬ v 138 := h.g42.c5303
theorem i5304 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 113 ∨ ¬ v 139 := h.g42.c5304
theorem i5305 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 114 ∨ ¬ v 140 := h.g42.c5305
theorem i5306 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 110 ∨ ¬ v 136 ∨ ¬ v 115 ∨ ¬ v 141 := h.g42.c5306
theorem i5311 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 112 ∨ ¬ v 138 ∨ ¬ v 113 ∨ ¬ v 139 := h.g42.c5311
theorem i5312 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 112 ∨ ¬ v 138 ∨ ¬ v 114 ∨ ¬ v 140 := h.g42.c5312
theorem i5313 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 112 ∨ ¬ v 138 ∨ ¬ v 115 ∨ ¬ v 141 := h.g42.c5313
theorem i5314 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 113 ∨ ¬ v 139 ∨ ¬ v 114 ∨ ¬ v 140 := h.g42.c5314
theorem i5315 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 113 ∨ ¬ v 139 ∨ ¬ v 115 ∨ ¬ v 141 := h.g42.c5315
theorem i5316 (v : Nat → Prop) (h : Inputs v) : v 198 ∨ ¬ v 114 ∨ ¬ v 140 ∨ ¬ v 115 ∨ ¬ v 141 := h.g42.c5316
theorem i5317 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 108 ∨ v 147 := h.g42.c5317
theorem i5318 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 108 ∨ ¬ v 147 := h.g42.c5318
theorem i5319 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 109 ∨ v 148 := h.g42.c5319
theorem i5320 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 109 ∨ ¬ v 148 := h.g42.c5320
theorem i5321 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 110 ∨ v 149 := h.g42.c5321
theorem i5322 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 110 ∨ ¬ v 149 := h.g42.c5322
theorem i5324 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 111 ∨ ¬ v 150 := h.g42.c5324
theorem i5325 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 112 ∨ v 151 := h.g42.c5325
theorem i5326 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 112 ∨ ¬ v 151 := h.g42.c5326
theorem i5327 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 113 ∨ v 152 := h.g42.c5327
theorem i5328 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 113 ∨ ¬ v 152 := h.g42.c5328
theorem i5329 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 114 ∨ v 153 := h.g42.c5329
theorem i5330 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 114 ∨ ¬ v 153 := h.g42.c5330
theorem i5331 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 115 ∨ v 154 := h.g42.c5331
theorem i5332 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 115 ∨ ¬ v 154 := h.g42.c5332
theorem i5333 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 109 ∨ ¬ v 148 := h.g42.c5333
theorem i5334 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 110 ∨ ¬ v 149 := h.g42.c5334
theorem i5336 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 112 ∨ ¬ v 151 := h.g42.c5336
theorem i5337 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 113 ∨ ¬ v 152 := h.g42.c5337
theorem i5338 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 114 ∨ ¬ v 153 := h.g42.c5338
theorem i5339 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 108 ∨ ¬ v 147 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5339
theorem i5340 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 109 ∨ ¬ v 148 ∨ ¬ v 110 ∨ ¬ v 149 := h.g42.c5340
theorem i5343 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 109 ∨ ¬ v 148 ∨ ¬ v 113 ∨ ¬ v 152 := h.g42.c5343
theorem i5345 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 109 ∨ ¬ v 148 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5345
theorem i5347 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 112 ∨ ¬ v 151 := h.g42.c5347
theorem i5348 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 113 ∨ ¬ v 152 := h.g42.c5348
theorem i5349 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 114 ∨ ¬ v 153 := h.g42.c5349
theorem i5350 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 110 ∨ ¬ v 149 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5350
theorem i5352 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 111 ∨ ¬ v 150 ∨ ¬ v 113 ∨ ¬ v 152 := h.g42.c5352
theorem i5354 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 111 ∨ ¬ v 150 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5354
theorem i5355 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 112 ∨ ¬ v 151 ∨ ¬ v 113 ∨ ¬ v 152 := h.g42.c5355
theorem i5356 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 112 ∨ ¬ v 151 ∨ ¬ v 114 ∨ ¬ v 153 := h.g42.c5356
theorem i5357 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 112 ∨ ¬ v 151 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5357
theorem i5358 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 113 ∨ ¬ v 152 ∨ ¬ v 114 ∨ ¬ v 153 := h.g42.c5358
theorem i5359 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 113 ∨ ¬ v 152 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5359
theorem i5360 (v : Nat → Prop) (h : Inputs v) : v 199 ∨ ¬ v 114 ∨ ¬ v 153 ∨ ¬ v 115 ∨ ¬ v 154 := h.g42.c5360
theorem i5361 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 108 ∨ v 160 := h.g42.c5361
theorem i5362 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 108 ∨ ¬ v 160 := h.g42.c5362
theorem i5363 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 109 ∨ v 161 := h.g42.c5363
theorem i5364 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 109 ∨ ¬ v 161 := h.g42.c5364
theorem i5365 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 110 ∨ v 162 := h.g42.c5365
theorem i5366 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 110 ∨ ¬ v 162 := h.g42.c5366
theorem i5368 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 111 ∨ ¬ v 163 := h.g42.c5368
theorem i5369 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 112 ∨ v 164 := h.g42.c5369
theorem i5370 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 112 ∨ ¬ v 164 := h.g42.c5370
theorem i5371 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 113 ∨ v 165 := h.g42.c5371
theorem i5372 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 113 ∨ ¬ v 165 := h.g42.c5372
theorem i5373 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 114 ∨ v 166 := h.g42.c5373
theorem i5374 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 114 ∨ ¬ v 166 := h.g42.c5374
theorem i5375 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 115 ∨ v 167 := h.g42.c5375
theorem i5376 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 115 ∨ ¬ v 167 := h.g42.c5376
theorem i5378 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 110 ∨ ¬ v 162 := h.g42.c5378
theorem i5380 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 112 ∨ ¬ v 164 := h.g42.c5380
theorem i5381 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 113 ∨ ¬ v 165 := h.g42.c5381
theorem i5382 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 114 ∨ ¬ v 166 := h.g42.c5382
theorem i5383 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 108 ∨ ¬ v 160 ∨ ¬ v 115 ∨ ¬ v 167 := h.g42.c5383
theorem i5384 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 110 ∨ ¬ v 162 := h.g42.c5384
theorem i5386 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 112 ∨ ¬ v 164 := h.g42.c5386
theorem i5387 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 113 ∨ ¬ v 165 := h.g42.c5387
theorem i5388 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 109 ∨ ¬ v 161 ∨ ¬ v 114 ∨ ¬ v 166 := h.g42.c5388
theorem i5390 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 111 ∨ ¬ v 163 := h.g42.c5390
theorem i5391 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 112 ∨ ¬ v 164 := h.g42.c5391
theorem i5392 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 113 ∨ ¬ v 165 := h.g42.c5392
theorem i5393 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 114 ∨ ¬ v 166 := h.g42.c5393
theorem i5394 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 110 ∨ ¬ v 162 ∨ ¬ v 115 ∨ ¬ v 167 := h.g42.c5394
theorem i5397 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 111 ∨ ¬ v 163 ∨ ¬ v 114 ∨ ¬ v 166 := h.g42.c5397
theorem i5399 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 112 ∨ ¬ v 164 ∨ ¬ v 113 ∨ ¬ v 165 := h.g42.c5399
theorem i5400 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 112 ∨ ¬ v 164 ∨ ¬ v 114 ∨ ¬ v 166 := h.g42.c5400
theorem i5402 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 113 ∨ ¬ v 165 ∨ ¬ v 114 ∨ ¬ v 166 := h.g43.c5402
theorem i5403 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 113 ∨ ¬ v 165 ∨ ¬ v 115 ∨ ¬ v 167 := h.g43.c5403
theorem i5404 (v : Nat → Prop) (h : Inputs v) : v 200 ∨ ¬ v 114 ∨ ¬ v 166 ∨ ¬ v 115 ∨ ¬ v 167 := h.g43.c5404
theorem i5405 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 121 ∨ v 134 := h.g43.c5405
theorem i5406 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 121 ∨ ¬ v 134 := h.g43.c5406
theorem i5407 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 122 ∨ v 135 := h.g43.c5407
theorem i5408 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 122 ∨ ¬ v 135 := h.g43.c5408
theorem i5409 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 123 ∨ v 136 := h.g43.c5409
theorem i5410 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 123 ∨ ¬ v 136 := h.g43.c5410
theorem i5411 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 124 ∨ v 137 := h.g43.c5411
theorem i5412 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 124 ∨ ¬ v 137 := h.g43.c5412
theorem i5413 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 125 ∨ v 138 := h.g43.c5413
theorem i5414 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 125 ∨ ¬ v 138 := h.g43.c5414
theorem i5415 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 126 ∨ v 139 := h.g43.c5415
theorem i5417 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 127 ∨ v 140 := h.g43.c5417
theorem i5418 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 127 ∨ ¬ v 140 := h.g43.c5418
theorem i5419 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ ¬ v 128 ∨ v 141 := h.g43.c5419
theorem i5420 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 128 ∨ ¬ v 141 := h.g43.c5420
theorem i5421 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 122 ∨ ¬ v 135 := h.g43.c5421
theorem i5422 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 123 ∨ ¬ v 136 := h.g43.c5422
theorem i5423 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 124 ∨ ¬ v 137 := h.g43.c5423
theorem i5424 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 125 ∨ ¬ v 138 := h.g43.c5424
theorem i5425 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 126 ∨ ¬ v 139 := h.g43.c5425
theorem i5426 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 127 ∨ ¬ v 140 := h.g43.c5426
theorem i5427 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 121 ∨ ¬ v 134 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5427
theorem i5428 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 123 ∨ ¬ v 136 := h.g43.c5428
theorem i5429 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 124 ∨ ¬ v 137 := h.g43.c5429
theorem i5432 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 127 ∨ ¬ v 140 := h.g43.c5432
theorem i5433 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 122 ∨ ¬ v 135 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5433
theorem i5434 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 124 ∨ ¬ v 137 := h.g43.c5434
theorem i5435 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 125 ∨ ¬ v 138 := h.g43.c5435
theorem i5436 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 126 ∨ ¬ v 139 := h.g43.c5436
theorem i5437 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 127 ∨ ¬ v 140 := h.g43.c5437
theorem i5438 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 123 ∨ ¬ v 136 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5438
theorem i5441 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 124 ∨ ¬ v 137 ∨ ¬ v 127 ∨ ¬ v 140 := h.g43.c5441
theorem i5442 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 124 ∨ ¬ v 137 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5442
theorem i5445 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 125 ∨ ¬ v 138 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5445
theorem i5446 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 126 ∨ ¬ v 139 ∨ ¬ v 127 ∨ ¬ v 140 := h.g43.c5446
theorem i5447 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 126 ∨ ¬ v 139 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5447
theorem i5448 (v : Nat → Prop) (h : Inputs v) : v 201 ∨ ¬ v 127 ∨ ¬ v 140 ∨ ¬ v 128 ∨ ¬ v 141 := h.g43.c5448
theorem i5449 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 121 ∨ v 147 := h.g43.c5449
theorem i5450 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 121 ∨ ¬ v 147 := h.g43.c5450
theorem i5451 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 122 ∨ v 148 := h.g43.c5451
theorem i5452 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 122 ∨ ¬ v 148 := h.g43.c5452
theorem i5453 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 123 ∨ v 149 := h.g43.c5453
theorem i5454 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 123 ∨ ¬ v 149 := h.g43.c5454
theorem i5455 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 124 ∨ v 150 := h.g43.c5455
theorem i5456 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 124 ∨ ¬ v 150 := h.g43.c5456
theorem i5457 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 125 ∨ v 151 := h.g43.c5457
theorem i5458 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 125 ∨ ¬ v 151 := h.g43.c5458
theorem i5459 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 126 ∨ v 152 := h.g43.c5459
theorem i5460 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 126 ∨ ¬ v 152 := h.g43.c5460
theorem i5461 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 127 ∨ v 153 := h.g43.c5461
theorem i5462 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 127 ∨ ¬ v 153 := h.g43.c5462
theorem i5463 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ ¬ v 128 ∨ v 154 := h.g43.c5463
theorem i5464 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 128 ∨ ¬ v 154 := h.g43.c5464
theorem i5465 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 122 ∨ ¬ v 148 := h.g43.c5465
theorem i5466 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 123 ∨ ¬ v 149 := h.g43.c5466
theorem i5467 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 124 ∨ ¬ v 150 := h.g43.c5467
theorem i5468 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 125 ∨ ¬ v 151 := h.g43.c5468
theorem i5469 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 126 ∨ ¬ v 152 := h.g43.c5469
theorem i5470 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 127 ∨ ¬ v 153 := h.g43.c5470
theorem i5471 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 121 ∨ ¬ v 147 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5471
theorem i5472 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 123 ∨ ¬ v 149 := h.g43.c5472
theorem i5473 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 124 ∨ ¬ v 150 := h.g43.c5473
theorem i5475 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 126 ∨ ¬ v 152 := h.g43.c5475
theorem i5476 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 127 ∨ ¬ v 153 := h.g43.c5476
theorem i5477 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 122 ∨ ¬ v 148 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5477
theorem i5478 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 124 ∨ ¬ v 150 := h.g43.c5478
theorem i5480 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 126 ∨ ¬ v 152 := h.g43.c5480
theorem i5481 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 127 ∨ ¬ v 153 := h.g43.c5481
theorem i5482 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 123 ∨ ¬ v 149 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5482
theorem i5484 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 124 ∨ ¬ v 150 ∨ ¬ v 126 ∨ ¬ v 152 := h.g43.c5484
theorem i5485 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 124 ∨ ¬ v 150 ∨ ¬ v 127 ∨ ¬ v 153 := h.g43.c5485
theorem i5486 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 124 ∨ ¬ v 150 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5486
theorem i5487 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 125 ∨ ¬ v 151 ∨ ¬ v 126 ∨ ¬ v 152 := h.g43.c5487
theorem i5489 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 125 ∨ ¬ v 151 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5489
theorem i5490 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 126 ∨ ¬ v 152 ∨ ¬ v 127 ∨ ¬ v 153 := h.g43.c5490
theorem i5491 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 126 ∨ ¬ v 152 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5491
theorem i5492 (v : Nat → Prop) (h : Inputs v) : v 202 ∨ ¬ v 127 ∨ ¬ v 153 ∨ ¬ v 128 ∨ ¬ v 154 := h.g43.c5492
theorem i5493 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 121 ∨ v 160 := h.g44.c5493
theorem i5494 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 121 ∨ ¬ v 160 := h.g44.c5494
theorem i5495 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 122 ∨ v 161 := h.g44.c5495
theorem i5496 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 122 ∨ ¬ v 161 := h.g44.c5496
theorem i5497 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 123 ∨ v 162 := h.g44.c5497
theorem i5498 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 123 ∨ ¬ v 162 := h.g44.c5498
theorem i5499 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 124 ∨ v 163 := h.g44.c5499
theorem i5500 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 124 ∨ ¬ v 163 := h.g44.c5500
theorem i5502 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 125 ∨ ¬ v 164 := h.g44.c5502
theorem i5504 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 126 ∨ ¬ v 165 := h.g44.c5504
theorem i5505 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 127 ∨ v 166 := h.g44.c5505
theorem i5506 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 127 ∨ ¬ v 166 := h.g44.c5506
theorem i5507 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ ¬ v 128 ∨ v 167 := h.g44.c5507
theorem i5509 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 122 ∨ ¬ v 161 := h.g44.c5509
theorem i5510 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 123 ∨ ¬ v 162 := h.g44.c5510
theorem i5511 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 124 ∨ ¬ v 163 := h.g44.c5511
theorem i5513 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 126 ∨ ¬ v 165 := h.g44.c5513
theorem i5514 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 121 ∨ ¬ v 160 ∨ ¬ v 127 ∨ ¬ v 166 := h.g44.c5514
theorem i5516 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 123 ∨ ¬ v 162 := h.g44.c5516
theorem i5517 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 124 ∨ ¬ v 163 := h.g44.c5517
theorem i5518 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 125 ∨ ¬ v 164 := h.g44.c5518
theorem i5519 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 126 ∨ ¬ v 165 := h.g44.c5519
theorem i5520 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 127 ∨ ¬ v 166 := h.g44.c5520
theorem i5521 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 122 ∨ ¬ v 161 ∨ ¬ v 128 ∨ ¬ v 167 := h.g44.c5521
theorem i5522 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 123 ∨ ¬ v 162 ∨ ¬ v 124 ∨ ¬ v 163 := h.g44.c5522
theorem i5524 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 123 ∨ ¬ v 162 ∨ ¬ v 126 ∨ ¬ v 165 := h.g44.c5524
theorem i5525 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 123 ∨ ¬ v 162 ∨ ¬ v 127 ∨ ¬ v 166 := h.g44.c5525
theorem i5527 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 124 ∨ ¬ v 163 ∨ ¬ v 125 ∨ ¬ v 164 := h.g44.c5527
theorem i5528 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 124 ∨ ¬ v 163 ∨ ¬ v 126 ∨ ¬ v 165 := h.g44.c5528
theorem i5529 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 124 ∨ ¬ v 163 ∨ ¬ v 127 ∨ ¬ v 166 := h.g44.c5529
theorem i5531 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 125 ∨ ¬ v 164 ∨ ¬ v 126 ∨ ¬ v 165 := h.g44.c5531
theorem i5534 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 126 ∨ ¬ v 165 ∨ ¬ v 127 ∨ ¬ v 166 := h.g44.c5534
theorem i5535 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 126 ∨ ¬ v 165 ∨ ¬ v 128 ∨ ¬ v 167 := h.g44.c5535
theorem i5536 (v : Nat → Prop) (h : Inputs v) : v 203 ∨ ¬ v 127 ∨ ¬ v 166 ∨ ¬ v 128 ∨ ¬ v 167 := h.g44.c5536
theorem i5537 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 134 ∨ v 147 := h.g44.c5537
theorem i5538 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 134 ∨ ¬ v 147 := h.g44.c5538
theorem i5539 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 135 ∨ v 148 := h.g44.c5539
theorem i5540 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 135 ∨ ¬ v 148 := h.g44.c5540
theorem i5541 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 136 ∨ v 149 := h.g44.c5541
theorem i5542 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 136 ∨ ¬ v 149 := h.g44.c5542
theorem i5543 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 137 ∨ v 150 := h.g44.c5543
theorem i5544 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 137 ∨ ¬ v 150 := h.g44.c5544
theorem i5545 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 138 ∨ v 151 := h.g44.c5545
theorem i5546 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 138 ∨ ¬ v 151 := h.g44.c5546
theorem i5547 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 139 ∨ v 152 := h.g44.c5547
theorem i5548 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 139 ∨ ¬ v 152 := h.g44.c5548
theorem i5549 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 140 ∨ v 153 := h.g44.c5549
theorem i5550 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 140 ∨ ¬ v 153 := h.g44.c5550
theorem i5551 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ ¬ v 141 ∨ v 154 := h.g44.c5551
theorem i5552 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 141 ∨ ¬ v 154 := h.g44.c5552
theorem i5553 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 135 ∨ ¬ v 148 := h.g44.c5553
theorem i5554 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 136 ∨ ¬ v 149 := h.g44.c5554
theorem i5555 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 137 ∨ ¬ v 150 := h.g44.c5555
theorem i5556 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 138 ∨ ¬ v 151 := h.g44.c5556
theorem i5557 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 139 ∨ ¬ v 152 := h.g44.c5557
theorem i5559 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 134 ∨ ¬ v 147 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5559
theorem i5560 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 136 ∨ ¬ v 149 := h.g44.c5560
theorem i5561 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 137 ∨ ¬ v 150 := h.g44.c5561
theorem i5562 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 138 ∨ ¬ v 151 := h.g44.c5562
theorem i5564 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 140 ∨ ¬ v 153 := h.g44.c5564
theorem i5565 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 135 ∨ ¬ v 148 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5565
theorem i5566 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 137 ∨ ¬ v 150 := h.g44.c5566
theorem i5567 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 138 ∨ ¬ v 151 := h.g44.c5567
theorem i5568 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 139 ∨ ¬ v 152 := h.g44.c5568
theorem i5569 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 140 ∨ ¬ v 153 := h.g44.c5569
theorem i5570 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 136 ∨ ¬ v 149 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5570
theorem i5571 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 138 ∨ ¬ v 151 := h.g44.c5571
theorem i5572 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 139 ∨ ¬ v 152 := h.g44.c5572
theorem i5573 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 140 ∨ ¬ v 153 := h.g44.c5573
theorem i5574 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 137 ∨ ¬ v 150 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5574
theorem i5575 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 138 ∨ ¬ v 151 ∨ ¬ v 139 ∨ ¬ v 152 := h.g44.c5575
theorem i5576 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 138 ∨ ¬ v 151 ∨ ¬ v 140 ∨ ¬ v 153 := h.g44.c5576
theorem i5577 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 138 ∨ ¬ v 151 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5577
theorem i5578 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 139 ∨ ¬ v 152 ∨ ¬ v 140 ∨ ¬ v 153 := h.g44.c5578
theorem i5579 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 139 ∨ ¬ v 152 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5579
theorem i5580 (v : Nat → Prop) (h : Inputs v) : v 204 ∨ ¬ v 140 ∨ ¬ v 153 ∨ ¬ v 141 ∨ ¬ v 154 := h.g44.c5580
theorem i5581 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 134 ∨ v 160 := h.g44.c5581
theorem i5582 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 134 ∨ ¬ v 160 := h.g44.c5582
theorem i5583 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 135 ∨ v 161 := h.g44.c5583
theorem i5584 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 135 ∨ ¬ v 161 := h.g44.c5584
theorem i5585 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 136 ∨ v 162 := h.g45.c5585
theorem i5586 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 136 ∨ ¬ v 162 := h.g45.c5586
theorem i5587 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 137 ∨ v 163 := h.g45.c5587
theorem i5588 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 137 ∨ ¬ v 163 := h.g45.c5588
theorem i5589 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 138 ∨ v 164 := h.g45.c5589
theorem i5590 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 138 ∨ ¬ v 164 := h.g45.c5590
theorem i5591 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 139 ∨ v 165 := h.g45.c5591
theorem i5592 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 139 ∨ ¬ v 165 := h.g45.c5592
theorem i5593 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 140 ∨ v 166 := h.g45.c5593
theorem i5594 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 140 ∨ ¬ v 166 := h.g45.c5594
theorem i5595 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 141 ∨ v 167 := h.g45.c5595
theorem i5596 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 141 ∨ ¬ v 167 := h.g45.c5596
theorem i5597 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 135 ∨ ¬ v 161 := h.g45.c5597
theorem i5598 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 136 ∨ ¬ v 162 := h.g45.c5598
theorem i5599 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 137 ∨ ¬ v 163 := h.g45.c5599
theorem i5600 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 138 ∨ ¬ v 164 := h.g45.c5600
theorem i5601 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 139 ∨ ¬ v 165 := h.g45.c5601
theorem i5602 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 134 ∨ ¬ v 160 ∨ ¬ v 140 ∨ ¬ v 166 := h.g45.c5602
theorem i5605 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 137 ∨ ¬ v 163 := h.g45.c5605
theorem i5606 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 138 ∨ ¬ v 164 := h.g45.c5606
theorem i5607 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 139 ∨ ¬ v 165 := h.g45.c5607
theorem i5608 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 135 ∨ ¬ v 161 ∨ ¬ v 140 ∨ ¬ v 166 := h.g45.c5608
theorem i5610 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 136 ∨ ¬ v 162 ∨ ¬ v 137 ∨ ¬ v 163 := h.g45.c5610
theorem i5611 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 136 ∨ ¬ v 162 ∨ ¬ v 138 ∨ ¬ v 164 := h.g45.c5611
theorem i5613 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 136 ∨ ¬ v 162 ∨ ¬ v 140 ∨ ¬ v 166 := h.g45.c5613
theorem i5615 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 138 ∨ ¬ v 164 := h.g45.c5615
theorem i5616 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 139 ∨ ¬ v 165 := h.g45.c5616
theorem i5617 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 140 ∨ ¬ v 166 := h.g45.c5617
theorem i5618 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 137 ∨ ¬ v 163 ∨ ¬ v 141 ∨ ¬ v 167 := h.g45.c5618
theorem i5619 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 138 ∨ ¬ v 164 ∨ ¬ v 139 ∨ ¬ v 165 := h.g45.c5619
theorem i5620 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 138 ∨ ¬ v 164 ∨ ¬ v 140 ∨ ¬ v 166 := h.g45.c5620
theorem i5622 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 139 ∨ ¬ v 165 ∨ ¬ v 140 ∨ ¬ v 166 := h.g45.c5622
theorem i5624 (v : Nat → Prop) (h : Inputs v) : v 205 ∨ ¬ v 140 ∨ ¬ v 166 ∨ ¬ v 141 ∨ ¬ v 167 := h.g45.c5624
theorem i5625 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 147 ∨ v 160 := h.g45.c5625
theorem i5626 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 147 ∨ ¬ v 160 := h.g45.c5626
theorem i5627 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 148 ∨ v 161 := h.g45.c5627
theorem i5628 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 148 ∨ ¬ v 161 := h.g45.c5628
theorem i5629 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 149 ∨ v 162 := h.g45.c5629
theorem i5630 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 149 ∨ ¬ v 162 := h.g45.c5630
theorem i5631 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 150 ∨ v 163 := h.g45.c5631
theorem i5632 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 150 ∨ ¬ v 163 := h.g45.c5632
theorem i5633 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 151 ∨ v 164 := h.g45.c5633
theorem i5634 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 151 ∨ ¬ v 164 := h.g45.c5634
theorem i5635 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 152 ∨ v 165 := h.g45.c5635
theorem i5636 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 152 ∨ ¬ v 165 := h.g45.c5636
theorem i5637 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 153 ∨ v 166 := h.g45.c5637
theorem i5638 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 153 ∨ ¬ v 166 := h.g45.c5638
theorem i5639 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ ¬ v 154 ∨ v 167 := h.g45.c5639
theorem i5640 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 154 ∨ ¬ v 167 := h.g45.c5640
theorem i5641 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 148 ∨ ¬ v 161 := h.g45.c5641
theorem i5642 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 149 ∨ ¬ v 162 := h.g45.c5642
theorem i5643 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 150 ∨ ¬ v 163 := h.g45.c5643
theorem i5644 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 151 ∨ ¬ v 164 := h.g45.c5644
theorem i5645 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 147 ∨ ¬ v 160 ∨ ¬ v 152 ∨ ¬ v 165 := h.g45.c5645
theorem i5648 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 149 ∨ ¬ v 162 := h.g45.c5648
theorem i5649 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 150 ∨ ¬ v 163 := h.g45.c5649
theorem i5650 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 151 ∨ ¬ v 164 := h.g45.c5650
theorem i5651 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 152 ∨ ¬ v 165 := h.g45.c5651
theorem i5653 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 148 ∨ ¬ v 161 ∨ ¬ v 154 ∨ ¬ v 167 := h.g45.c5653
theorem i5654 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 149 ∨ ¬ v 162 ∨ ¬ v 150 ∨ ¬ v 163 := h.g45.c5654
theorem i5655 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 149 ∨ ¬ v 162 ∨ ¬ v 151 ∨ ¬ v 164 := h.g45.c5655
theorem i5656 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 149 ∨ ¬ v 162 ∨ ¬ v 152 ∨ ¬ v 165 := h.g45.c5656
theorem i5659 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 151 ∨ ¬ v 164 := h.g45.c5659
theorem i5660 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 152 ∨ ¬ v 165 := h.g45.c5660
theorem i5661 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 153 ∨ ¬ v 166 := h.g45.c5661
theorem i5662 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 150 ∨ ¬ v 163 ∨ ¬ v 154 ∨ ¬ v 167 := h.g45.c5662
theorem i5663 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 151 ∨ ¬ v 164 ∨ ¬ v 152 ∨ ¬ v 165 := h.g45.c5663
theorem i5664 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 151 ∨ ¬ v 164 ∨ ¬ v 153 ∨ ¬ v 166 := h.g45.c5664
theorem i5665 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 151 ∨ ¬ v 164 ∨ ¬ v 154 ∨ ¬ v 167 := h.g45.c5665
theorem i5666 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 152 ∨ ¬ v 165 ∨ ¬ v 153 ∨ ¬ v 166 := h.g45.c5666
theorem i5667 (v : Nat → Prop) (h : Inputs v) : v 206 ∨ ¬ v 152 ∨ ¬ v 165 ∨ ¬ v 154 ∨ ¬ v 167 := h.g45.c5667
theorem i5669 (v : Nat → Prop) (h : Inputs v) : v 5 := h.g45.c5669
theorem i5670 (v : Nat → Prop) (h : Inputs v) : v 2 := h.g45.c5670
theorem i5671 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 20 ∨ ¬ v 27 := h.g45.c5671
theorem i5672 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 21 ∨ ¬ v 27 := h.g45.c5672
theorem i5673 (v : Nat → Prop) (h : Inputs v) : ¬ v 74 ∨ ¬ v 91 ∨ ¬ v 21 ∨ ¬ v 28 := h.g45.c5673
theorem i5674 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 91 := h.g45.c5674
theorem i5675 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 20 ∨ ¬ v 26 := h.g45.c5675
theorem i5676 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 21 ∨ ¬ v 26 := h.g45.c5676
theorem i5677 (v : Nat → Prop) (h : Inputs v) : ¬ v 75 ∨ ¬ v 92 ∨ ¬ v 21 ∨ ¬ v 28 := h.g45.c5677
theorem i5678 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 91 := h.g46.c5678
theorem i5679 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 92 := h.g46.c5679
theorem i5680 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 19 ∨ ¬ v 26 := h.g46.c5680
theorem i5681 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 21 ∨ ¬ v 26 := h.g46.c5681
theorem i5682 (v : Nat → Prop) (h : Inputs v) : ¬ v 76 ∨ ¬ v 93 ∨ ¬ v 21 ∨ ¬ v 27 := h.g46.c5682
theorem i5683 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 91 := h.g46.c5683
theorem i5684 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 92 := h.g46.c5684
theorem i5685 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 93 := h.g46.c5685
theorem i5686 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 19 ∨ ¬ v 26 := h.g46.c5686
theorem i5687 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 26 := h.g46.c5687
theorem i5688 (v : Nat → Prop) (h : Inputs v) : ¬ v 77 ∨ ¬ v 94 ∨ ¬ v 20 ∨ ¬ v 27 := h.g46.c5688
theorem i5692 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 104 := h.g46.c5692
theorem i5693 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 105 ∨ ¬ v 28 ∨ ¬ v 34 := h.g46.c5693
theorem i5694 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 105 ∨ ¬ v 29 ∨ ¬ v 34 := h.g46.c5694
theorem i5695 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 105 ∨ ¬ v 29 ∨ ¬ v 36 := h.g46.c5695
theorem i5696 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 104 := h.g46.c5696
theorem i5697 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 105 := h.g46.c5697
theorem i5698 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 27 ∨ ¬ v 34 := h.g46.c5698
theorem i5699 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 29 ∨ ¬ v 34 := h.g46.c5699
theorem i5700 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 106 ∨ ¬ v 29 ∨ ¬ v 35 := h.g46.c5700
theorem i5701 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 104 := h.g46.c5701
theorem i5702 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 105 := h.g46.c5702
theorem i5703 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 106 := h.g46.c5703
theorem i5704 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 27 ∨ ¬ v 34 := h.g46.c5704
theorem i5705 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 28 ∨ ¬ v 34 := h.g46.c5705
theorem i5706 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 107 ∨ ¬ v 28 ∨ ¬ v 35 := h.g46.c5706
theorem i5707 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 44 ∨ ¬ v 51 := h.g46.c5707
theorem i5708 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 45 ∨ ¬ v 51 := h.g46.c5708
theorem i5709 (v : Nat → Prop) (h : Inputs v) : ¬ v 117 ∨ ¬ v 130 ∨ ¬ v 45 ∨ ¬ v 52 := h.g46.c5709
theorem i5710 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 130 := h.g46.c5710
theorem i5711 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 44 ∨ ¬ v 50 := h.g46.c5711
theorem i5712 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 45 ∨ ¬ v 50 := h.g46.c5712
theorem i5713 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ ¬ v 131 ∨ ¬ v 45 ∨ ¬ v 52 := h.g46.c5713
theorem i5714 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 130 := h.g46.c5714
theorem i5715 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 131 := h.g46.c5715
theorem i5716 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 43 ∨ ¬ v 50 := h.g46.c5716
theorem i5717 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 45 ∨ ¬ v 50 := h.g46.c5717
theorem i5718 (v : Nat → Prop) (h : Inputs v) : ¬ v 119 ∨ ¬ v 132 ∨ ¬ v 45 ∨ ¬ v 51 := h.g46.c5718
theorem i5719 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 130 := h.g46.c5719
theorem i5720 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 131 := h.g46.c5720
theorem i5721 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 132 := h.g46.c5721
theorem i5728 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 143 := h.g46.c5728
theorem i5729 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 52 ∨ ¬ v 58 := h.g46.c5729
theorem i5730 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 53 ∨ ¬ v 58 := h.g46.c5730
theorem i5731 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 144 ∨ ¬ v 53 ∨ ¬ v 60 := h.g46.c5731
theorem i5732 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 143 := h.g46.c5732
theorem i5733 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 144 := h.g46.c5733
theorem i5734 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 51 ∨ ¬ v 58 := h.g46.c5734
theorem i5735 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 53 ∨ ¬ v 58 := h.g46.c5735
theorem i5736 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 145 ∨ ¬ v 53 ∨ ¬ v 59 := h.g46.c5736
theorem i5737 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 143 := h.g46.c5737
theorem i5738 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 144 := h.g46.c5738
theorem i5739 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 145 := h.g46.c5739
theorem i5740 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 51 ∨ ¬ v 58 := h.g46.c5740
theorem i5741 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 52 ∨ ¬ v 58 := h.g46.c5741
theorem i5742 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 146 ∨ ¬ v 52 ∨ ¬ v 59 := h.g46.c5742
theorem i5746 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 156 := h.g46.c5746
theorem i5747 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 157 ∨ ¬ v 60 ∨ ¬ v 66 := h.g46.c5747
theorem i5748 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 157 ∨ ¬ v 61 ∨ ¬ v 66 := h.g46.c5748
theorem i5749 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ ¬ v 157 ∨ ¬ v 61 ∨ ¬ v 68 := h.g46.c5749
theorem i5750 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 156 := h.g46.c5750
theorem i5751 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 157 := h.g46.c5751
theorem i5752 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 158 ∨ ¬ v 59 ∨ ¬ v 66 := h.g46.c5752
theorem i5753 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 158 ∨ ¬ v 61 ∨ ¬ v 66 := h.g46.c5753
theorem i5754 (v : Nat → Prop) (h : Inputs v) : ¬ v 145 ∨ ¬ v 158 ∨ ¬ v 61 ∨ ¬ v 67 := h.g46.c5754
theorem i5755 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 156 := h.g46.c5755
theorem i5756 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 157 := h.g46.c5756
theorem i5757 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 158 := h.g46.c5757
theorem i5758 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 159 ∨ ¬ v 59 ∨ ¬ v 66 := h.g46.c5758
theorem i5759 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 159 ∨ ¬ v 60 ∨ ¬ v 66 := h.g46.c5759
theorem i5760 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ ¬ v 159 ∨ ¬ v 60 ∨ ¬ v 67 := h.g46.c5760
end Cached8101.OS8Trace
