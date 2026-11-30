import PEqualNP.Defs

namespace Cached8101.TC800Trace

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

theorem u10x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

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

theorem u11x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => rest))))))))))))))))))))

theorem u11x11 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (n10 rest)))))))))))))))))))))

theorem u12x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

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

theorem u13x10 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n11 : ¬ p11) (n12 : ¬ p12) : p10 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x13 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (n12 rest)))))))))))))))))))))))))

theorem u14x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x5 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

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

theorem u20x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u20x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (False.elim (n19 rest))))))))))))))))))))))))))))))))))))))))

theorem u21x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (False.elim (n20 rest))))))))))))))))))))))))))))))))))))))))))

theorem u22x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u22x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (False.elim (n21 rest))))))))))))))))))))))))))))))))))))))))))))

theorem u23x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u23x12 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) : p12 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (False.elim (n22 rest))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (False.elim (n23 rest))))))))))))))))))))))))))))))))))))))))))))))))

theorem u24x24 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (n23 rest)))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (False.elim (n24 rest))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u25x25 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (Or.elim rest n17 (fun rest => (Or.elim rest n18 (fun rest => (Or.elim rest n19 (fun rest => (Or.elim rest n20 (fun rest => (Or.elim rest n21 (fun rest => (Or.elim rest n22 (fun rest => (Or.elim rest n23 (fun rest => (n24 rest)))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u27x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (False.elim (n26 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem u28x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17 ∨ p18 ∨ p19 ∨ p20 ∨ p21 ∨ p22 ∨ p23 ∨ p24 ∨ p25 ∨ p26 ∨ p27) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) (n18 : ¬ p18) (n19 : ¬ p19) (n20 : ¬ p20) (n21 : ¬ p21) (n22 : ¬ p22) (n23 : ¬ p23) (n24 : ¬ p24) (n25 : ¬ p25) (n26 : ¬ p26) (n27 : ¬ p27) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (Or.elim rest (fun x => False.elim (n17 x)) (fun rest => (Or.elim rest (fun x => False.elim (n18 x)) (fun rest => (Or.elim rest (fun x => False.elim (n19 x)) (fun rest => (Or.elim rest (fun x => False.elim (n20 x)) (fun rest => (Or.elim rest (fun x => False.elim (n21 x)) (fun rest => (Or.elim rest (fun x => False.elim (n22 x)) (fun rest => (Or.elim rest (fun x => False.elim (n23 x)) (fun rest => (Or.elim rest (fun x => False.elim (n24 x)) (fun rest => (Or.elim rest (fun x => False.elim (n25 x)) (fun rest => (Or.elim rest (fun x => False.elim (n26 x)) (fun rest => (False.elim (n27 rest))))))))))))))))))))))))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c86 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13
  c87 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14
  c88 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15
  c93 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15
  c126 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14
  c127 : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15
  c147 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 22
  c148 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 23
  c151 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 23
  c153 : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 23
  c186 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22
  c206 : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 23
  c212 : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29
  c230 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30
  c231 : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 31
  c250 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30
  c251 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 31
  c263 : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 32
  c281 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36
  c283 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 38
  c284 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 39
  c287 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38
  c288 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 39
  c297 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 38
  c298 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 39
  c299 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 40
  c317 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 38
  c318 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 39
  c319 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 40
  c330 : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 40
  c349 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 40
  c352 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45
  c355 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 48
  c356 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45
  c362 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 48
  c372 : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48
  c378 : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c398 : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48
  c422 : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53
  c426 : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53
  c430 : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 54
  c432 : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 56
  c434 : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 54 ∨ ¬ v 56
  c444 : ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 54 ∨ ¬ v 56
  c450 : ¬ v 49 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 56
  c456 : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 53
  c460 : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 54
  c462 : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 56
  c466 : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 54
  c468 : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 56
  c473 : ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 56
  c476 : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 54
  c480 : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 56
  c487 : ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 56
  c491 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60
  c492 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61
  c493 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 62
  c494 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 63
  c496 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61
  c497 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 62
  c498 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 63
  c500 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 62
  c501 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 63
  c503 : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 62 ∨ ¬ v 63
  c506 : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61
  c507 : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 62
  c508 : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 63
  c510 : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 62
  c511 : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 63
  c513 : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 62 ∨ ¬ v 63
  c516 : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62
  c517 : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 63
  c519 : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 63
  c522 : ¬ v 57 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63
  c526 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61
  c527 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 62
  c528 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 63
  c530 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 62
  c531 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 63
  c533 : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 62 ∨ ¬ v 63

structure Input1 (v : Nat → Prop) : Prop where
  c536 : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62
  c537 : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 63
  c539 : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 63
  c542 : ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63
  c546 : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62
  c547 : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 63
  c549 : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 63
  c552 : ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63
  c556 : ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63
  c574 : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12
  c597 : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 4 ∨ ¬ v 20
  c624 : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 27
  c652 : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 3 ∨ ¬ v 35
  c653 : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 4 ∨ ¬ v 36
  c658 : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 4 ∨ ¬ v 36
  c709 : ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 4 ∨ ¬ v 52
  c720 : ¬ v 4 ∨ ¬ v 52 ∨ ¬ v 6 ∨ ¬ v 54
  c737 : ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 4 ∨ ¬ v 60
  c792 : ¬ v 2 ∨ ¬ v 74 ∨ ¬ v 3 ∨ ¬ v 75
  c793 : ¬ v 2 ∨ ¬ v 74 ∨ ¬ v 4 ∨ ¬ v 76
  c798 : ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 76
  c799 : ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 77
  c815 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 12 ∨ ¬ v 20
  c816 : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 13 ∨ ¬ v 21
  c831 : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 13 ∨ ¬ v 21
  c842 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 11 ∨ ¬ v 27
  c844 : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 13 ∨ ¬ v 29
  c855 : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 13 ∨ ¬ v 29
  c870 : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 35
  c871 : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 12 ∨ ¬ v 36
  c882 : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 12 ∨ ¬ v 36
  c954 : ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 59
  c956 : ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 13 ∨ ¬ v 61
  c967 : ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 13 ∨ ¬ v 61
  c1010 : ¬ v 9 ∨ ¬ v 73 ∨ ¬ v 11 ∨ ¬ v 75
  c1011 : ¬ v 9 ∨ ¬ v 73 ∨ ¬ v 12 ∨ ¬ v 76
  c1022 : ¬ v 11 ∨ ¬ v 75 ∨ ¬ v 12 ∨ ¬ v 76
  c1025 : ¬ v 11 ∨ ¬ v 75 ∨ ¬ v 15 ∨ ¬ v 79
  c1028 : ¬ v 12 ∨ ¬ v 76 ∨ ¬ v 14 ∨ ¬ v 78
  c1029 : ¬ v 12 ∨ ¬ v 76 ∨ ¬ v 15 ∨ ¬ v 79
  c1037 : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 18 ∨ ¬ v 26
  c1040 : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 21 ∨ ¬ v 29
  c1046 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 21 ∨ ¬ v 29
  c1048 : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 23 ∨ ¬ v 31
  c1065 : ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 18 ∨ ¬ v 34
  c1067 : ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 20 ∨ ¬ v 36
  c1073 : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 20 ∨ ¬ v 36
  c1093 : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 18 ∨ ¬ v 42
  c1121 : ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 50
  c1142 : ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 24 ∨ ¬ v 56
  c1151 : ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 20 ∨ ¬ v 60
  c1152 : ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 21 ∨ ¬ v 61
  c1154 : ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 23 ∨ ¬ v 63
  c1158 : ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 21 ∨ ¬ v 61
  c1159 : ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 22 ∨ ¬ v 62
  c1160 : ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 23 ∨ ¬ v 63
  c1167 : ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 21 ∨ ¬ v 61
  c1168 : ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 22 ∨ ¬ v 62
  c1169 : ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 23 ∨ ¬ v 63
  c1171 : ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 22 ∨ ¬ v 62
  c1172 : ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 23 ∨ ¬ v 63
  c1174 : ¬ v 22 ∨ ¬ v 62 ∨ ¬ v 23 ∨ ¬ v 63
  c1205 : ¬ v 17 ∨ ¬ v 73 ∨ ¬ v 18 ∨ ¬ v 74
  c1207 : ¬ v 17 ∨ ¬ v 73 ∨ ¬ v 20 ∨ ¬ v 76
  c1213 : ¬ v 18 ∨ ¬ v 74 ∨ ¬ v 20 ∨ ¬ v 76
  c1214 : ¬ v 18 ∨ ¬ v 74 ∨ ¬ v 21 ∨ ¬ v 77
  c1223 : ¬ v 20 ∨ ¬ v 76 ∨ ¬ v 21 ∨ ¬ v 77
  c1225 : ¬ v 20 ∨ ¬ v 76 ∨ ¬ v 23 ∨ ¬ v 79
  c1233 : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 26 ∨ ¬ v 34
  c1234 : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 27 ∨ ¬ v 35
  c1237 : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 30 ∨ ¬ v 38
  c1240 : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 27 ∨ ¬ v 35
  c1248 : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 30 ∨ ¬ v 38
  c1261 : ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 26 ∨ ¬ v 42
  c1262 : ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 27 ∨ ¬ v 43
  c1268 : ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 27 ∨ ¬ v 43
  c1275 : ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 29 ∨ ¬ v 45
  c1285 : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 32 ∨ ¬ v 48
  c1289 : ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 26 ∨ ¬ v 50
  c1290 : ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 27 ∨ ¬ v 51

structure Input2 (v : Nat → Prop) : Prop where
  c1299 : ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 30 ∨ ¬ v 54
  c1304 : ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 30 ∨ ¬ v 54
  c1306 : ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 32 ∨ ¬ v 56
  c1311 : ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 30 ∨ ¬ v 54
  c1315 : ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 32 ∨ ¬ v 56
  c1318 : ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 59
  c1321 : ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 30 ∨ ¬ v 62
  c1324 : ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 27 ∨ ¬ v 59
  c1340 : ¬ v 29 ∨ ¬ v 61 ∨ ¬ v 31 ∨ ¬ v 63
  c1342 : ¬ v 30 ∨ ¬ v 62 ∨ ¬ v 31 ∨ ¬ v 63
  c1373 : ¬ v 25 ∨ ¬ v 73 ∨ ¬ v 26 ∨ ¬ v 74
  c1374 : ¬ v 25 ∨ ¬ v 73 ∨ ¬ v 27 ∨ ¬ v 75
  c1376 : ¬ v 25 ∨ ¬ v 73 ∨ ¬ v 29 ∨ ¬ v 77
  c1380 : ¬ v 26 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 75
  c1387 : ¬ v 27 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 77
  c1401 : ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 34 ∨ ¬ v 42
  c1413 : ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 40 ∨ ¬ v 48
  c1421 : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 39 ∨ ¬ v 47
  c1422 : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 40 ∨ ¬ v 48
  c1428 : ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 48
  c1439 : ¬ v 34 ∨ ¬ v 50 ∨ ¬ v 38 ∨ ¬ v 54
  c1448 : ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 38 ∨ ¬ v 54
  c1450 : ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 40 ∨ ¬ v 56
  c1455 : ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 40 ∨ ¬ v 56
  c1457 : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 34 ∨ ¬ v 58
  c1458 : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 35 ∨ ¬ v 59
  c1459 : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 36 ∨ ¬ v 60
  c1461 : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 38 ∨ ¬ v 62
  c1462 : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 39 ∨ ¬ v 63
  c1464 : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 35 ∨ ¬ v 59
  c1465 : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 36 ∨ ¬ v 60
  c1467 : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 38 ∨ ¬ v 62
  c1476 : ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 38 ∨ ¬ v 62
  c1482 : ¬ v 38 ∨ ¬ v 62 ∨ ¬ v 39 ∨ ¬ v 63
  c1514 : ¬ v 33 ∨ ¬ v 73 ∨ ¬ v 35 ∨ ¬ v 75
  c1520 : ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 75
  c1521 : ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 36 ∨ ¬ v 76
  c1526 : ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 36 ∨ ¬ v 76
  c1529 : ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 39 ∨ ¬ v 79
  c1532 : ¬ v 36 ∨ ¬ v 76 ∨ ¬ v 38 ∨ ¬ v 78
  c1533 : ¬ v 36 ∨ ¬ v 76 ∨ ¬ v 39 ∨ ¬ v 79
  c1544 : ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 53
  c1547 : ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 56
  c1549 : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 44 ∨ ¬ v 52
  c1550 : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 45 ∨ ¬ v 53
  c1553 : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 48 ∨ ¬ v 56
  c1559 : ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 45 ∨ ¬ v 53
  c1562 : ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 48 ∨ ¬ v 56
  c1565 : ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 48 ∨ ¬ v 56
  c1571 : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 44 ∨ ¬ v 60
  c1572 : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 45 ∨ ¬ v 61
  c1574 : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 47 ∨ ¬ v 63
  c1576 : ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 43 ∨ ¬ v 59
  c1577 : ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 44 ∨ ¬ v 60
  c1580 : ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 47 ∨ ¬ v 63
  c1585 : ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 47 ∨ ¬ v 63
  c1587 : ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 45 ∨ ¬ v 61
  c1589 : ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 47 ∨ ¬ v 63
  c1592 : ¬ v 45 ∨ ¬ v 61 ∨ ¬ v 47 ∨ ¬ v 63
  c1633 : ¬ v 42 ∨ ¬ v 74 ∨ ¬ v 44 ∨ ¬ v 76
  c1656 : ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 53 ∨ ¬ v 61
  c1657 : ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 54 ∨ ¬ v 62
  c1661 : ¬ v 50 ∨ ¬ v 58 ∨ ¬ v 52 ∨ ¬ v 60
  c1662 : ¬ v 50 ∨ ¬ v 58 ∨ ¬ v 53 ∨ ¬ v 61
  c1663 : ¬ v 50 ∨ ¬ v 58 ∨ ¬ v 54 ∨ ¬ v 62
  c1668 : ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 54 ∨ ¬ v 62
  c1671 : ¬ v 52 ∨ ¬ v 60 ∨ ¬ v 53 ∨ ¬ v 61
  c1672 : ¬ v 52 ∨ ¬ v 60 ∨ ¬ v 54 ∨ ¬ v 62
  c1675 : ¬ v 53 ∨ ¬ v 61 ∨ ¬ v 54 ∨ ¬ v 62
  c1700 : ¬ v 52 ∨ ¬ v 68 ∨ ¬ v 54 ∨ ¬ v 70
  c1707 : ¬ v 54 ∨ ¬ v 70 ∨ ¬ v 56 ∨ ¬ v 72
  c1718 : ¬ v 50 ∨ ¬ v 74 ∨ ¬ v 53 ∨ ¬ v 77
  c1735 : ¬ v 54 ∨ ¬ v 78 ∨ ¬ v 56 ∨ ¬ v 80
  c1755 : ¬ v 60 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 69
  c1756 : ¬ v 60 ∨ ¬ v 68 ∨ ¬ v 62 ∨ ¬ v 70
  c1757 : ¬ v 60 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 71
  c1759 : ¬ v 61 ∨ ¬ v 69 ∨ ¬ v 62 ∨ ¬ v 70
  c1760 : ¬ v 61 ∨ ¬ v 69 ∨ ¬ v 63 ∨ ¬ v 71
  c1762 : ¬ v 62 ∨ ¬ v 70 ∨ ¬ v 63 ∨ ¬ v 71
  c1766 : ¬ v 57 ∨ ¬ v 73 ∨ ¬ v 59 ∨ ¬ v 75

structure Input3 (v : Nat → Prop) : Prop where
  c1767 : ¬ v 57 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 76
  c1773 : ¬ v 58 ∨ ¬ v 74 ∨ ¬ v 60 ∨ ¬ v 76
  c1778 : ¬ v 59 ∨ ¬ v 75 ∨ ¬ v 60 ∨ ¬ v 76
  c1821 : ¬ v 81 ∨ ¬ v 82
  c1822 : ¬ v 81 ∨ ¬ v 83
  c1823 : ¬ v 81 ∨ ¬ v 84
  c1824 : ¬ v 81 ∨ ¬ v 85
  c1825 : ¬ v 81 ∨ ¬ v 86
  c1826 : ¬ v 81 ∨ ¬ v 87
  c1827 : ¬ v 81 ∨ ¬ v 88
  c1828 : ¬ v 82 ∨ ¬ v 83
  c1829 : ¬ v 82 ∨ ¬ v 84
  c1830 : ¬ v 82 ∨ ¬ v 85
  c1831 : ¬ v 82 ∨ ¬ v 86
  c1832 : ¬ v 82 ∨ ¬ v 87
  c1833 : ¬ v 82 ∨ ¬ v 88
  c1834 : ¬ v 83 ∨ ¬ v 84
  c1835 : ¬ v 83 ∨ ¬ v 85
  c1836 : ¬ v 83 ∨ ¬ v 86
  c1837 : ¬ v 83 ∨ ¬ v 87
  c1838 : ¬ v 83 ∨ ¬ v 88
  c1839 : ¬ v 84 ∨ ¬ v 85
  c1840 : ¬ v 84 ∨ ¬ v 86
  c1841 : ¬ v 84 ∨ ¬ v 87
  c1842 : ¬ v 84 ∨ ¬ v 88
  c1843 : ¬ v 85 ∨ ¬ v 86
  c1844 : ¬ v 85 ∨ ¬ v 87
  c1845 : ¬ v 85 ∨ ¬ v 88
  c1846 : ¬ v 86 ∨ ¬ v 87
  c1847 : ¬ v 86 ∨ ¬ v 88
  c1849 : ¬ v 89 ∨ ¬ v 90
  c1850 : ¬ v 89 ∨ ¬ v 91
  c1851 : ¬ v 89 ∨ ¬ v 92
  c1852 : ¬ v 89 ∨ ¬ v 93
  c1853 : ¬ v 89 ∨ ¬ v 94
  c1854 : ¬ v 89 ∨ ¬ v 95
  c1855 : ¬ v 89 ∨ ¬ v 96
  c1856 : ¬ v 90 ∨ ¬ v 91
  c1857 : ¬ v 90 ∨ ¬ v 92
  c1858 : ¬ v 90 ∨ ¬ v 93
  c1859 : ¬ v 90 ∨ ¬ v 94
  c1860 : ¬ v 90 ∨ ¬ v 95
  c1861 : ¬ v 90 ∨ ¬ v 96
  c1862 : ¬ v 91 ∨ ¬ v 92
  c1863 : ¬ v 91 ∨ ¬ v 93
  c1864 : ¬ v 91 ∨ ¬ v 94
  c1865 : ¬ v 91 ∨ ¬ v 95
  c1866 : ¬ v 91 ∨ ¬ v 96
  c1867 : ¬ v 92 ∨ ¬ v 93
  c1868 : ¬ v 92 ∨ ¬ v 94
  c1869 : ¬ v 92 ∨ ¬ v 95
  c1870 : ¬ v 92 ∨ ¬ v 96
  c1871 : ¬ v 93 ∨ ¬ v 94
  c1872 : ¬ v 93 ∨ ¬ v 95
  c1873 : ¬ v 93 ∨ ¬ v 96
  c1874 : ¬ v 94 ∨ ¬ v 95
  c1875 : ¬ v 94 ∨ ¬ v 96
  c1876 : ¬ v 95 ∨ ¬ v 96
  c1877 : ¬ v 97 ∨ ¬ v 98
  c1878 : ¬ v 97 ∨ ¬ v 99
  c1879 : ¬ v 97 ∨ ¬ v 100
  c1880 : ¬ v 97 ∨ ¬ v 101
  c1881 : ¬ v 97 ∨ ¬ v 102
  c1882 : ¬ v 97 ∨ ¬ v 103
  c1883 : ¬ v 97 ∨ ¬ v 104
  c1884 : ¬ v 98 ∨ ¬ v 99
  c1885 : ¬ v 98 ∨ ¬ v 100
  c1886 : ¬ v 98 ∨ ¬ v 101
  c1887 : ¬ v 98 ∨ ¬ v 102
  c1888 : ¬ v 98 ∨ ¬ v 103
  c1889 : ¬ v 98 ∨ ¬ v 104
  c1890 : ¬ v 99 ∨ ¬ v 100
  c1891 : ¬ v 99 ∨ ¬ v 101
  c1892 : ¬ v 99 ∨ ¬ v 102
  c1893 : ¬ v 99 ∨ ¬ v 103
  c1894 : ¬ v 99 ∨ ¬ v 104
  c1895 : ¬ v 100 ∨ ¬ v 101
  c1896 : ¬ v 100 ∨ ¬ v 102
  c1897 : ¬ v 100 ∨ ¬ v 103
  c1898 : ¬ v 100 ∨ ¬ v 104

structure Input4 (v : Nat → Prop) : Prop where
  c1899 : ¬ v 101 ∨ ¬ v 102
  c1900 : ¬ v 101 ∨ ¬ v 103
  c1901 : ¬ v 101 ∨ ¬ v 104
  c1902 : ¬ v 102 ∨ ¬ v 103
  c1903 : ¬ v 102 ∨ ¬ v 104
  c1904 : ¬ v 103 ∨ ¬ v 104
  c1905 : ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 107
  c1906 : ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 108
  c1907 : ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 109
  c1908 : ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 108
  c1909 : ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 109
  c1910 : ¬ v 105 ∨ ¬ v 108 ∨ ¬ v 109
  c1916 : ¬ v 110 ∨ ¬ v 111
  c1918 : ¬ v 112 ∨ v 106
  c1919 : ¬ v 112 ∨ ¬ v 113
  c1920 : ¬ v 112 ∨ v 74
  c1921 : ¬ v 114 ∨ v 107
  c1922 : ¬ v 114 ∨ ¬ v 115
  c1923 : ¬ v 114 ∨ v 82
  c1924 : ¬ v 116 ∨ v 108
  c1925 : ¬ v 116 ∨ ¬ v 117
  c1926 : ¬ v 116 ∨ v 90
  c1927 : ¬ v 118 ∨ v 109
  c1929 : ¬ v 118 ∨ v 98
  c1930 : v 2 ∨ v 110 ∨ v 112 ∨ v 114 ∨ v 116 ∨ v 118
  c1932 : ¬ v 120 ∨ ¬ v 121
  c1934 : ¬ v 122 ∨ v 106
  c1935 : ¬ v 122 ∨ ¬ v 123
  c1936 : ¬ v 122 ∨ v 75
  c1937 : ¬ v 124 ∨ v 107
  c1938 : ¬ v 124 ∨ ¬ v 125
  c1939 : ¬ v 124 ∨ v 83
  c1940 : ¬ v 126 ∨ v 108
  c1941 : ¬ v 126 ∨ ¬ v 127
  c1942 : ¬ v 126 ∨ v 91
  c1943 : ¬ v 128 ∨ v 109
  c1944 : ¬ v 128 ∨ ¬ v 129
  c1945 : ¬ v 128 ∨ v 99
  c1946 : v 3 ∨ v 120 ∨ v 122 ∨ v 124 ∨ v 126 ∨ v 128
  c1948 : ¬ v 130 ∨ ¬ v 131
  c1949 : ¬ v 130 ∨ v 68
  c1950 : ¬ v 132 ∨ v 106
  c1951 : ¬ v 132 ∨ ¬ v 133
  c1952 : ¬ v 132 ∨ v 76
  c1953 : ¬ v 134 ∨ v 107
  c1955 : ¬ v 134 ∨ v 84
  c1956 : ¬ v 136 ∨ v 108
  c1958 : ¬ v 136 ∨ v 92
  c1959 : ¬ v 138 ∨ v 109
  c1961 : ¬ v 138 ∨ v 100
  c1962 : v 4 ∨ v 130 ∨ v 132 ∨ v 134 ∨ v 136 ∨ v 138
  c1964 : ¬ v 140 ∨ ¬ v 141
  c1966 : ¬ v 142 ∨ v 106
  c1971 : ¬ v 144 ∨ v 85
  c1974 : ¬ v 146 ∨ v 93
  c1977 : ¬ v 148 ∨ v 101
  c1978 : v 5 ∨ v 140 ∨ v 142 ∨ v 144 ∨ v 146 ∨ v 148
  c1981 : ¬ v 150 ∨ v 70
  c1983 : ¬ v 152 ∨ ¬ v 153
  c1987 : ¬ v 154 ∨ v 86
  c1989 : ¬ v 156 ∨ ¬ v 157
  c1993 : ¬ v 158 ∨ v 102
  c1994 : v 6 ∨ v 150 ∨ v 152 ∨ v 154 ∨ v 156 ∨ v 158
  c2027 : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115
  c2028 : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 117
  c2029 : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 119
  c2030 : ¬ v 111 ∨ ¬ v 115 ∨ ¬ v 117
  c2031 : ¬ v 111 ∨ ¬ v 115 ∨ ¬ v 119
  c2032 : ¬ v 111 ∨ ¬ v 117 ∨ ¬ v 119
  c2038 : ¬ v 180 ∨ ¬ v 105
  c2040 : ¬ v 181 ∨ v 113
  c2041 : ¬ v 181 ∨ ¬ v 106
  c2043 : ¬ v 182 ∨ v 115
  c2044 : ¬ v 182 ∨ ¬ v 107
  c2045 : ¬ v 182 ∨ v 81
  c2046 : ¬ v 183 ∨ v 117
  c2048 : ¬ v 183 ∨ v 89
  c2049 : ¬ v 184 ∨ v 119
  c2051 : ¬ v 184 ∨ v 97
  c2052 : v 9 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184

structure Input5 (v : Nat → Prop) : Prop where
  c2054 : ¬ v 185 ∨ ¬ v 121
  c2056 : ¬ v 186 ∨ v 113
  c2057 : ¬ v 186 ∨ ¬ v 123
  c2058 : ¬ v 186 ∨ v 75
  c2059 : ¬ v 187 ∨ v 115
  c2060 : ¬ v 187 ∨ ¬ v 125
  c2061 : ¬ v 187 ∨ v 83
  c2062 : ¬ v 188 ∨ v 117
  c2063 : ¬ v 188 ∨ ¬ v 127
  c2064 : ¬ v 188 ∨ v 91
  c2065 : ¬ v 189 ∨ v 119
  c2066 : ¬ v 189 ∨ ¬ v 129
  c2067 : ¬ v 189 ∨ v 99
  c2068 : v 11 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189
  c2070 : ¬ v 190 ∨ ¬ v 131
  c2071 : ¬ v 190 ∨ v 68
  c2072 : ¬ v 191 ∨ v 113
  c2074 : ¬ v 191 ∨ v 76
  c2075 : ¬ v 192 ∨ v 115
  c2077 : ¬ v 192 ∨ v 84
  c2078 : ¬ v 193 ∨ v 117
  c2080 : ¬ v 193 ∨ v 92
  c2081 : ¬ v 194 ∨ v 119
  c2082 : ¬ v 194 ∨ ¬ v 139
  c2083 : ¬ v 194 ∨ v 100
  c2084 : v 12 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 ∨ v 194
  c2086 : ¬ v 195 ∨ ¬ v 141
  c2088 : ¬ v 196 ∨ v 113
  c2090 : ¬ v 196 ∨ v 77
  c2091 : ¬ v 197 ∨ v 115
  c2093 : ¬ v 197 ∨ v 85
  c2094 : ¬ v 198 ∨ v 117
  c2096 : ¬ v 198 ∨ v 93
  c2097 : ¬ v 199 ∨ v 119
  c2098 : ¬ v 199 ∨ ¬ v 149
  c2099 : ¬ v 199 ∨ v 101
  c2100 : v 13 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199
  c2102 : ¬ v 200 ∨ ¬ v 151
  c2103 : ¬ v 200 ∨ v 70
  c2104 : ¬ v 201 ∨ v 113
  c2109 : ¬ v 202 ∨ v 86
  c2110 : ¬ v 203 ∨ v 117
  c2112 : ¬ v 203 ∨ v 94
  c2113 : ¬ v 204 ∨ v 119
  c2115 : ¬ v 204 ∨ v 102
  c2116 : v 14 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204
  c2118 : ¬ v 205 ∨ ¬ v 161
  c2119 : ¬ v 205 ∨ v 71
  c2120 : ¬ v 206 ∨ v 113
  c2125 : ¬ v 207 ∨ v 87
  c2126 : ¬ v 208 ∨ v 117
  c2128 : ¬ v 208 ∨ v 95
  c2131 : ¬ v 209 ∨ v 103
  c2132 : v 15 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209
  c2149 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 125
  c2150 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 127
  c2151 : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 129
  c2152 : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 127
  c2153 : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 129
  c2154 : ¬ v 121 ∨ ¬ v 127 ∨ ¬ v 129
  c2155 : ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 127
  c2158 : ¬ v 125 ∨ ¬ v 127 ∨ ¬ v 129
  c2160 : ¬ v 215 ∨ ¬ v 105
  c2162 : ¬ v 216 ∨ v 123
  c2163 : ¬ v 216 ∨ ¬ v 106
  c2165 : ¬ v 217 ∨ v 125
  c2166 : ¬ v 217 ∨ ¬ v 107
  c2167 : ¬ v 217 ∨ v 81
  c2168 : ¬ v 218 ∨ v 127
  c2169 : ¬ v 218 ∨ ¬ v 108
  c2170 : ¬ v 218 ∨ v 89
  c2171 : ¬ v 219 ∨ v 129
  c2172 : ¬ v 219 ∨ ¬ v 109
  c2173 : ¬ v 219 ∨ v 97
  c2174 : v 17 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219
  c2175 : ¬ v 220 ∨ v 121
  c2176 : ¬ v 220 ∨ ¬ v 111
  c2178 : ¬ v 221 ∨ v 123
  c2179 : ¬ v 221 ∨ ¬ v 113
  c2181 : ¬ v 222 ∨ v 125

structure Input6 (v : Nat → Prop) : Prop where
  c2182 : ¬ v 222 ∨ ¬ v 115
  c2183 : ¬ v 222 ∨ v 82
  c2184 : ¬ v 223 ∨ v 127
  c2185 : ¬ v 223 ∨ ¬ v 117
  c2186 : ¬ v 223 ∨ v 90
  c2187 : ¬ v 224 ∨ v 129
  c2188 : ¬ v 224 ∨ ¬ v 119
  c2189 : ¬ v 224 ∨ v 98
  c2190 : v 18 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224
  c2192 : ¬ v 225 ∨ ¬ v 131
  c2193 : ¬ v 225 ∨ v 68
  c2194 : ¬ v 226 ∨ v 123
  c2195 : ¬ v 226 ∨ ¬ v 133
  c2196 : ¬ v 226 ∨ v 76
  c2197 : ¬ v 227 ∨ v 125
  c2198 : ¬ v 227 ∨ ¬ v 135
  c2199 : ¬ v 227 ∨ v 84
  c2200 : ¬ v 228 ∨ v 127
  c2201 : ¬ v 228 ∨ ¬ v 137
  c2202 : ¬ v 228 ∨ v 92
  c2203 : ¬ v 229 ∨ v 129
  c2204 : ¬ v 229 ∨ ¬ v 139
  c2205 : ¬ v 229 ∨ v 100
  c2206 : v 20 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229
  c2207 : ¬ v 230 ∨ v 121
  c2208 : ¬ v 230 ∨ ¬ v 141
  c2209 : ¬ v 230 ∨ v 69
  c2210 : ¬ v 231 ∨ v 123
  c2211 : ¬ v 231 ∨ ¬ v 143
  c2213 : ¬ v 232 ∨ v 125
  c2214 : ¬ v 232 ∨ ¬ v 145
  c2215 : ¬ v 232 ∨ v 85
  c2216 : ¬ v 233 ∨ v 127
  c2217 : ¬ v 233 ∨ ¬ v 147
  c2218 : ¬ v 233 ∨ v 93
  c2219 : ¬ v 234 ∨ v 129
  c2220 : ¬ v 234 ∨ ¬ v 149
  c2221 : ¬ v 234 ∨ v 101
  c2222 : v 21 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234
  c2223 : ¬ v 235 ∨ v 121
  c2224 : ¬ v 235 ∨ ¬ v 151
  c2225 : ¬ v 235 ∨ v 70
  c2226 : ¬ v 236 ∨ v 123
  c2227 : ¬ v 236 ∨ ¬ v 153
  c2229 : ¬ v 237 ∨ v 125
  c2231 : ¬ v 237 ∨ v 86
  c2232 : ¬ v 238 ∨ v 127
  c2234 : ¬ v 238 ∨ v 94
  c2235 : ¬ v 239 ∨ v 129
  c2237 : ¬ v 239 ∨ v 102
  c2238 : v 22 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239
  c2239 : ¬ v 240 ∨ v 121
  c2240 : ¬ v 240 ∨ ¬ v 161
  c2241 : ¬ v 240 ∨ v 71
  c2242 : ¬ v 241 ∨ v 123
  c2243 : ¬ v 241 ∨ ¬ v 163
  c2245 : ¬ v 242 ∨ v 125
  c2247 : ¬ v 242 ∨ v 87
  c2248 : ¬ v 243 ∨ v 127
  c2250 : ¬ v 243 ∨ v 95
  c2251 : ¬ v 244 ∨ v 129
  c2253 : ¬ v 244 ∨ v 103
  c2254 : v 23 ∨ v 240 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244
  c2257 : ¬ v 245 ∨ v 72
  c2258 : ¬ v 246 ∨ v 123
  c2263 : ¬ v 247 ∨ v 88
  c2266 : ¬ v 248 ∨ v 96
  c2269 : ¬ v 249 ∨ v 104
  c2270 : v 24 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249
  c2271 : ¬ v 131 ∨ ¬ v 133 ∨ ¬ v 135
  c2272 : ¬ v 131 ∨ ¬ v 133 ∨ ¬ v 137
  c2273 : ¬ v 131 ∨ ¬ v 133 ∨ ¬ v 139
  c2274 : ¬ v 131 ∨ ¬ v 135 ∨ ¬ v 137
  c2275 : ¬ v 131 ∨ ¬ v 135 ∨ ¬ v 139
  c2276 : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 139
  c2278 : ¬ v 133 ∨ ¬ v 135 ∨ ¬ v 139
  c2281 : ¬ v 250 ∨ v 131
  c2282 : ¬ v 250 ∨ ¬ v 105
  c2284 : ¬ v 251 ∨ v 133
  c2285 : ¬ v 251 ∨ ¬ v 106

structure Input7 (v : Nat → Prop) : Prop where
  c2286 : ¬ v 251 ∨ v 73
  c2287 : ¬ v 252 ∨ v 135
  c2289 : ¬ v 252 ∨ v 81
  c2290 : ¬ v 253 ∨ v 137
  c2291 : ¬ v 253 ∨ ¬ v 108
  c2292 : ¬ v 253 ∨ v 89
  c2293 : ¬ v 254 ∨ v 139
  c2295 : ¬ v 254 ∨ v 97
  c2296 : v 25 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254
  c2297 : ¬ v 255 ∨ v 131
  c2298 : ¬ v 255 ∨ ¬ v 111
  c2300 : ¬ v 256 ∨ v 133
  c2301 : ¬ v 256 ∨ ¬ v 113
  c2302 : ¬ v 256 ∨ v 74
  c2303 : ¬ v 257 ∨ v 135
  c2304 : ¬ v 257 ∨ ¬ v 115
  c2305 : ¬ v 257 ∨ v 82
  c2306 : ¬ v 258 ∨ v 137
  c2307 : ¬ v 258 ∨ ¬ v 117
  c2308 : ¬ v 258 ∨ v 90
  c2309 : ¬ v 259 ∨ v 139
  c2310 : ¬ v 259 ∨ ¬ v 119
  c2311 : ¬ v 259 ∨ v 98
  c2312 : v 26 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 ∨ v 259
  c2313 : ¬ v 260 ∨ v 131
  c2314 : ¬ v 260 ∨ ¬ v 121
  c2316 : ¬ v 261 ∨ v 133
  c2317 : ¬ v 261 ∨ ¬ v 123
  c2318 : ¬ v 261 ∨ v 75
  c2319 : ¬ v 262 ∨ v 135
  c2320 : ¬ v 262 ∨ ¬ v 125
  c2321 : ¬ v 262 ∨ v 83
  c2322 : ¬ v 263 ∨ v 137
  c2323 : ¬ v 263 ∨ ¬ v 127
  c2324 : ¬ v 263 ∨ v 91
  c2325 : ¬ v 264 ∨ v 139
  c2326 : ¬ v 264 ∨ ¬ v 129
  c2327 : ¬ v 264 ∨ v 99
  c2328 : v 27 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264
  c2329 : ¬ v 265 ∨ v 131
  c2330 : ¬ v 265 ∨ ¬ v 141
  c2332 : ¬ v 266 ∨ v 133
  c2333 : ¬ v 266 ∨ ¬ v 143
  c2334 : ¬ v 266 ∨ v 77
  c2335 : ¬ v 267 ∨ v 135
  c2336 : ¬ v 267 ∨ ¬ v 145
  c2337 : ¬ v 267 ∨ v 85
  c2338 : ¬ v 268 ∨ v 137
  c2339 : ¬ v 268 ∨ ¬ v 147
  c2340 : ¬ v 268 ∨ v 93
  c2341 : ¬ v 269 ∨ v 139
  c2342 : ¬ v 269 ∨ ¬ v 149
  c2343 : ¬ v 269 ∨ v 101
  c2344 : v 29 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269
  c2345 : ¬ v 270 ∨ v 131
  c2346 : ¬ v 270 ∨ ¬ v 151
  c2347 : ¬ v 270 ∨ v 70
  c2348 : ¬ v 271 ∨ v 133
  c2349 : ¬ v 271 ∨ ¬ v 153
  c2351 : ¬ v 272 ∨ v 135
  c2353 : ¬ v 272 ∨ v 86
  c2355 : ¬ v 273 ∨ ¬ v 157
  c2356 : ¬ v 273 ∨ v 94
  c2357 : ¬ v 274 ∨ v 139
  c2359 : ¬ v 274 ∨ v 102
  c2360 : v 30 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274
  c2361 : ¬ v 275 ∨ v 131
  c2362 : ¬ v 275 ∨ ¬ v 161
  c2363 : ¬ v 275 ∨ v 71
  c2364 : ¬ v 276 ∨ v 133
  c2365 : ¬ v 276 ∨ ¬ v 163
  c2367 : ¬ v 277 ∨ v 135
  c2369 : ¬ v 277 ∨ v 87
  c2371 : ¬ v 278 ∨ ¬ v 167
  c2372 : ¬ v 278 ∨ v 95
  c2373 : ¬ v 279 ∨ v 139
  c2375 : ¬ v 279 ∨ v 103
  c2376 : v 31 ∨ v 275 ∨ v 276 ∨ v 277 ∨ v 278 ∨ v 279
  c2377 : ¬ v 280 ∨ v 131
  c2379 : ¬ v 280 ∨ v 72

structure Input8 (v : Nat → Prop) : Prop where
  c2380 : ¬ v 281 ∨ v 133
  c2381 : ¬ v 281 ∨ ¬ v 173
  c2385 : ¬ v 282 ∨ v 88
  c2387 : ¬ v 283 ∨ ¬ v 177
  c2388 : ¬ v 283 ∨ v 96
  c2391 : ¬ v 284 ∨ v 104
  c2392 : v 32 ∨ v 280 ∨ v 281 ∨ v 282 ∨ v 283 ∨ v 284
  c2393 : ¬ v 141 ∨ ¬ v 143 ∨ ¬ v 145
  c2394 : ¬ v 141 ∨ ¬ v 143 ∨ ¬ v 147
  c2395 : ¬ v 141 ∨ ¬ v 143 ∨ ¬ v 149
  c2396 : ¬ v 141 ∨ ¬ v 145 ∨ ¬ v 147
  c2397 : ¬ v 141 ∨ ¬ v 145 ∨ ¬ v 149
  c2398 : ¬ v 141 ∨ ¬ v 147 ∨ ¬ v 149
  c2400 : ¬ v 143 ∨ ¬ v 145 ∨ ¬ v 149
  c2401 : ¬ v 143 ∨ ¬ v 147 ∨ ¬ v 149
  c2403 : ¬ v 285 ∨ v 141
  c2404 : ¬ v 285 ∨ ¬ v 105
  c2406 : ¬ v 286 ∨ v 143
  c2407 : ¬ v 286 ∨ ¬ v 106
  c2408 : ¬ v 286 ∨ v 73
  c2409 : ¬ v 287 ∨ v 145
  c2411 : ¬ v 287 ∨ v 81
  c2412 : ¬ v 288 ∨ v 147
  c2414 : ¬ v 288 ∨ v 89
  c2415 : ¬ v 289 ∨ v 149
  c2417 : ¬ v 289 ∨ v 97
  c2418 : v 33 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288 ∨ v 289
  c2419 : ¬ v 290 ∨ v 141
  c2420 : ¬ v 290 ∨ ¬ v 111
  c2422 : ¬ v 291 ∨ v 143
  c2423 : ¬ v 291 ∨ ¬ v 113
  c2424 : ¬ v 291 ∨ v 74
  c2425 : ¬ v 292 ∨ v 145
  c2427 : ¬ v 292 ∨ v 82
  c2428 : ¬ v 293 ∨ v 147
  c2429 : ¬ v 293 ∨ ¬ v 117
  c2430 : ¬ v 293 ∨ v 90
  c2431 : ¬ v 294 ∨ v 149
  c2433 : ¬ v 294 ∨ v 98
  c2434 : v 34 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293 ∨ v 294
  c2435 : ¬ v 295 ∨ v 141
  c2436 : ¬ v 295 ∨ ¬ v 121
  c2438 : ¬ v 296 ∨ v 143
  c2439 : ¬ v 296 ∨ ¬ v 123
  c2440 : ¬ v 296 ∨ v 75
  c2441 : ¬ v 297 ∨ v 145
  c2442 : ¬ v 297 ∨ ¬ v 125
  c2443 : ¬ v 297 ∨ v 83
  c2444 : ¬ v 298 ∨ v 147
  c2445 : ¬ v 298 ∨ ¬ v 127
  c2446 : ¬ v 298 ∨ v 91
  c2447 : ¬ v 299 ∨ v 149
  c2448 : ¬ v 299 ∨ ¬ v 129
  c2449 : ¬ v 299 ∨ v 99
  c2450 : v 35 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299
  c2451 : ¬ v 300 ∨ v 141
  c2452 : ¬ v 300 ∨ ¬ v 131
  c2453 : ¬ v 300 ∨ v 68
  c2454 : ¬ v 301 ∨ v 143
  c2455 : ¬ v 301 ∨ ¬ v 133
  c2456 : ¬ v 301 ∨ v 76
  c2457 : ¬ v 302 ∨ v 145
  c2458 : ¬ v 302 ∨ ¬ v 135
  c2459 : ¬ v 302 ∨ v 84
  c2460 : ¬ v 303 ∨ v 147
  c2461 : ¬ v 303 ∨ ¬ v 137
  c2462 : ¬ v 303 ∨ v 92
  c2463 : ¬ v 304 ∨ v 149
  c2464 : ¬ v 304 ∨ ¬ v 139
  c2465 : ¬ v 304 ∨ v 100
  c2466 : v 36 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304
  c2467 : ¬ v 305 ∨ v 141
  c2468 : ¬ v 305 ∨ ¬ v 151
  c2469 : ¬ v 305 ∨ v 70
  c2470 : ¬ v 306 ∨ v 143
  c2471 : ¬ v 306 ∨ ¬ v 153
  c2472 : ¬ v 306 ∨ v 78
  c2473 : ¬ v 307 ∨ v 145
  c2474 : ¬ v 307 ∨ ¬ v 155
  c2475 : ¬ v 307 ∨ v 86

structure Input9 (v : Nat → Prop) : Prop where
  c2476 : ¬ v 308 ∨ v 147
  c2477 : ¬ v 308 ∨ ¬ v 157
  c2478 : ¬ v 308 ∨ v 94
  c2479 : ¬ v 309 ∨ v 149
  c2480 : ¬ v 309 ∨ ¬ v 159
  c2481 : ¬ v 309 ∨ v 102
  c2482 : v 38 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309
  c2483 : ¬ v 310 ∨ v 141
  c2484 : ¬ v 310 ∨ ¬ v 161
  c2485 : ¬ v 310 ∨ v 71
  c2486 : ¬ v 311 ∨ v 143
  c2487 : ¬ v 311 ∨ ¬ v 163
  c2489 : ¬ v 312 ∨ v 145
  c2491 : ¬ v 312 ∨ v 87
  c2492 : ¬ v 313 ∨ v 147
  c2494 : ¬ v 313 ∨ v 95
  c2495 : ¬ v 314 ∨ v 149
  c2497 : ¬ v 314 ∨ v 103
  c2498 : v 39 ∨ v 310 ∨ v 311 ∨ v 312 ∨ v 313 ∨ v 314
  c2499 : ¬ v 315 ∨ v 141
  c2500 : ¬ v 315 ∨ ¬ v 171
  c2501 : ¬ v 315 ∨ v 72
  c2502 : ¬ v 316 ∨ v 143
  c2503 : ¬ v 316 ∨ ¬ v 173
  c2504 : ¬ v 316 ∨ v 80
  c2505 : ¬ v 317 ∨ v 145
  c2506 : ¬ v 317 ∨ ¬ v 175
  c2507 : ¬ v 317 ∨ v 88
  c2508 : ¬ v 318 ∨ v 147
  c2509 : ¬ v 318 ∨ ¬ v 177
  c2510 : ¬ v 318 ∨ v 96
  c2511 : ¬ v 319 ∨ v 149
  c2512 : ¬ v 319 ∨ ¬ v 179
  c2513 : ¬ v 319 ∨ v 104
  c2514 : v 40 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318 ∨ v 319
  c2515 : ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 155
  c2516 : ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 157
  c2518 : ¬ v 151 ∨ ¬ v 155 ∨ ¬ v 157
  c2520 : ¬ v 151 ∨ ¬ v 157 ∨ ¬ v 159
  c2521 : ¬ v 153 ∨ ¬ v 155 ∨ ¬ v 157
  c2522 : ¬ v 153 ∨ ¬ v 155 ∨ ¬ v 159
  c2523 : ¬ v 153 ∨ ¬ v 157 ∨ ¬ v 159
  c2525 : ¬ v 320 ∨ v 151
  c2526 : ¬ v 320 ∨ ¬ v 105
  c2528 : ¬ v 321 ∨ v 153
  c2529 : ¬ v 321 ∨ ¬ v 106
  c2530 : ¬ v 321 ∨ v 73
  c2531 : ¬ v 322 ∨ v 155
  c2533 : ¬ v 322 ∨ v 81
  c2534 : ¬ v 323 ∨ v 157
  c2536 : ¬ v 323 ∨ v 89
  c2537 : ¬ v 324 ∨ v 159
  c2539 : ¬ v 324 ∨ v 97
  c2540 : v 41 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324
  c2541 : ¬ v 325 ∨ v 151
  c2542 : ¬ v 325 ∨ ¬ v 111
  c2544 : ¬ v 326 ∨ v 153
  c2545 : ¬ v 326 ∨ ¬ v 113
  c2546 : ¬ v 326 ∨ v 74
  c2547 : ¬ v 327 ∨ v 155
  c2548 : ¬ v 327 ∨ ¬ v 115
  c2549 : ¬ v 327 ∨ v 82
  c2550 : ¬ v 328 ∨ v 157
  c2552 : ¬ v 328 ∨ v 90
  c2553 : ¬ v 329 ∨ v 159
  c2555 : ¬ v 329 ∨ v 98
  c2556 : v 42 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328 ∨ v 329
  c2557 : ¬ v 330 ∨ v 151
  c2558 : ¬ v 330 ∨ ¬ v 121
  c2560 : ¬ v 331 ∨ v 153
  c2561 : ¬ v 331 ∨ ¬ v 123
  c2562 : ¬ v 331 ∨ v 75
  c2563 : ¬ v 332 ∨ v 155
  c2564 : ¬ v 332 ∨ ¬ v 125
  c2565 : ¬ v 332 ∨ v 83
  c2568 : ¬ v 333 ∨ v 91
  c2569 : ¬ v 334 ∨ v 159
  c2571 : ¬ v 334 ∨ v 99
  c2572 : v 43 ∨ v 330 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334
  c2573 : ¬ v 335 ∨ v 151

structure Input10 (v : Nat → Prop) : Prop where
  c2574 : ¬ v 335 ∨ ¬ v 131
  c2576 : ¬ v 336 ∨ v 153
  c2577 : ¬ v 336 ∨ ¬ v 133
  c2578 : ¬ v 336 ∨ v 76
  c2581 : ¬ v 337 ∨ v 84
  c2582 : ¬ v 338 ∨ v 157
  c2584 : ¬ v 338 ∨ v 92
  c2585 : ¬ v 339 ∨ v 159
  c2587 : ¬ v 339 ∨ v 100
  c2588 : v 44 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339
  c2589 : ¬ v 340 ∨ v 151
  c2590 : ¬ v 340 ∨ ¬ v 141
  c2592 : ¬ v 341 ∨ v 153
  c2593 : ¬ v 341 ∨ ¬ v 143
  c2594 : ¬ v 341 ∨ v 77
  c2595 : ¬ v 342 ∨ v 155
  c2596 : ¬ v 342 ∨ ¬ v 145
  c2597 : ¬ v 342 ∨ v 85
  c2598 : ¬ v 343 ∨ v 157
  c2599 : ¬ v 343 ∨ ¬ v 147
  c2600 : ¬ v 343 ∨ v 93
  c2601 : ¬ v 344 ∨ v 159
  c2602 : ¬ v 344 ∨ ¬ v 149
  c2603 : ¬ v 344 ∨ v 101
  c2604 : v 45 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344
  c2605 : ¬ v 345 ∨ v 151
  c2609 : ¬ v 346 ∨ ¬ v 163
  c2611 : ¬ v 347 ∨ v 155
  c2612 : ¬ v 347 ∨ ¬ v 165
  c2613 : ¬ v 347 ∨ v 87
  c2614 : ¬ v 348 ∨ v 157
  c2615 : ¬ v 348 ∨ ¬ v 167
  c2616 : ¬ v 348 ∨ v 95
  c2617 : ¬ v 349 ∨ v 159
  c2619 : ¬ v 349 ∨ v 103
  c2620 : v 47 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 ∨ v 349
  c2621 : ¬ v 350 ∨ v 151
  c2624 : ¬ v 351 ∨ v 153
  c2625 : ¬ v 351 ∨ ¬ v 173
  c2627 : ¬ v 352 ∨ v 155
  c2628 : ¬ v 352 ∨ ¬ v 175
  c2629 : ¬ v 352 ∨ v 88
  c2631 : ¬ v 353 ∨ ¬ v 177
  c2632 : ¬ v 353 ∨ v 96
  c2633 : ¬ v 354 ∨ v 159
  c2634 : ¬ v 354 ∨ ¬ v 179
  c2635 : ¬ v 354 ∨ v 104
  c2636 : v 48 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354
  c2643 : ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 167
  c2644 : ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 169
  c2647 : ¬ v 355 ∨ v 161
  c2648 : ¬ v 355 ∨ ¬ v 105
  c2650 : ¬ v 356 ∨ v 163
  c2651 : ¬ v 356 ∨ ¬ v 106
  c2652 : ¬ v 356 ∨ v 73
  c2653 : ¬ v 357 ∨ v 165
  c2655 : ¬ v 357 ∨ v 81
  c2656 : ¬ v 358 ∨ v 167
  c2658 : ¬ v 358 ∨ v 89
  c2659 : ¬ v 359 ∨ v 169
  c2661 : ¬ v 359 ∨ v 97
  c2662 : v 49 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359
  c2663 : ¬ v 360 ∨ v 161
  c2664 : ¬ v 360 ∨ ¬ v 111
  c2666 : ¬ v 361 ∨ v 163
  c2667 : ¬ v 361 ∨ ¬ v 113
  c2668 : ¬ v 361 ∨ v 74
  c2669 : ¬ v 362 ∨ v 165
  c2671 : ¬ v 362 ∨ v 82
  c2672 : ¬ v 363 ∨ v 167
  c2674 : ¬ v 363 ∨ v 90
  c2677 : ¬ v 364 ∨ v 98
  c2678 : v 50 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364
  c2679 : ¬ v 365 ∨ v 161
  c2680 : ¬ v 365 ∨ ¬ v 121
  c2682 : ¬ v 366 ∨ v 163
  c2683 : ¬ v 366 ∨ ¬ v 123
  c2684 : ¬ v 366 ∨ v 75
  c2685 : ¬ v 367 ∨ v 165
  c2687 : ¬ v 367 ∨ v 83

structure Input11 (v : Nat → Prop) : Prop where
  c2688 : ¬ v 368 ∨ v 167
  c2690 : ¬ v 368 ∨ v 91
  c2693 : ¬ v 369 ∨ v 99
  c2694 : v 51 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369
  c2695 : ¬ v 370 ∨ v 161
  c2698 : ¬ v 371 ∨ v 163
  c2699 : ¬ v 371 ∨ ¬ v 133
  c2700 : ¬ v 371 ∨ v 76
  c2701 : ¬ v 372 ∨ v 165
  c2703 : ¬ v 372 ∨ v 84
  c2704 : ¬ v 373 ∨ v 167
  c2706 : ¬ v 373 ∨ v 92
  c2709 : ¬ v 374 ∨ v 100
  c2710 : v 52 ∨ v 370 ∨ v 371 ∨ v 372 ∨ v 373 ∨ v 374
  c2711 : ¬ v 375 ∨ v 161
  c2712 : ¬ v 375 ∨ ¬ v 141
  c2714 : ¬ v 376 ∨ v 163
  c2715 : ¬ v 376 ∨ ¬ v 143
  c2716 : ¬ v 376 ∨ v 77
  c2717 : ¬ v 377 ∨ v 165
  c2718 : ¬ v 377 ∨ ¬ v 145
  c2719 : ¬ v 377 ∨ v 85
  c2720 : ¬ v 378 ∨ v 167
  c2722 : ¬ v 378 ∨ v 93
  c2724 : ¬ v 379 ∨ ¬ v 149
  c2725 : ¬ v 379 ∨ v 101
  c2726 : v 53 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379
  c2727 : ¬ v 380 ∨ v 161
  c2730 : ¬ v 381 ∨ v 163
  c2731 : ¬ v 381 ∨ ¬ v 153
  c2733 : ¬ v 382 ∨ v 165
  c2734 : ¬ v 382 ∨ ¬ v 155
  c2735 : ¬ v 382 ∨ v 86
  c2736 : ¬ v 383 ∨ v 167
  c2737 : ¬ v 383 ∨ ¬ v 157
  c2738 : ¬ v 383 ∨ v 94
  c2740 : ¬ v 384 ∨ ¬ v 159
  c2741 : ¬ v 384 ∨ v 102
  c2742 : v 54 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384
  c2743 : ¬ v 385 ∨ v 161
  c2746 : ¬ v 386 ∨ v 163
  c2747 : ¬ v 386 ∨ ¬ v 173
  c2749 : ¬ v 387 ∨ v 165
  c2750 : ¬ v 387 ∨ ¬ v 175
  c2751 : ¬ v 387 ∨ v 88
  c2752 : ¬ v 388 ∨ v 167
  c2753 : ¬ v 388 ∨ ¬ v 177
  c2754 : ¬ v 388 ∨ v 96
  c2757 : ¬ v 389 ∨ v 104
  c2758 : v 56 ∨ v 385 ∨ v 386 ∨ v 387 ∨ v 388 ∨ v 389
  c2759 : ¬ v 171 ∨ ¬ v 173 ∨ ¬ v 175
  c2760 : ¬ v 171 ∨ ¬ v 173 ∨ ¬ v 177
  c2761 : ¬ v 171 ∨ ¬ v 173 ∨ ¬ v 179
  c2762 : ¬ v 171 ∨ ¬ v 175 ∨ ¬ v 177
  c2763 : ¬ v 171 ∨ ¬ v 175 ∨ ¬ v 179
  c2764 : ¬ v 171 ∨ ¬ v 177 ∨ ¬ v 179
  c2765 : ¬ v 173 ∨ ¬ v 175 ∨ ¬ v 177
  c2766 : ¬ v 173 ∨ ¬ v 175 ∨ ¬ v 179
  c2767 : ¬ v 173 ∨ ¬ v 177 ∨ ¬ v 179
  c2768 : ¬ v 175 ∨ ¬ v 177 ∨ ¬ v 179
  c2769 : ¬ v 390 ∨ v 171
  c2770 : ¬ v 390 ∨ ¬ v 105
  c2772 : ¬ v 391 ∨ v 173
  c2773 : ¬ v 391 ∨ ¬ v 106
  c2774 : ¬ v 391 ∨ v 73
  c2775 : ¬ v 392 ∨ v 175
  c2777 : ¬ v 392 ∨ v 81
  c2778 : ¬ v 393 ∨ v 177
  c2780 : ¬ v 393 ∨ v 89
  c2781 : ¬ v 394 ∨ v 179
  c2783 : ¬ v 394 ∨ v 97
  c2784 : v 57 ∨ v 390 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394
  c2785 : ¬ v 395 ∨ v 171
  c2786 : ¬ v 395 ∨ ¬ v 111
  c2788 : ¬ v 396 ∨ v 173
  c2789 : ¬ v 396 ∨ ¬ v 113
  c2790 : ¬ v 396 ∨ v 74
  c2791 : ¬ v 397 ∨ v 175
  c2792 : ¬ v 397 ∨ ¬ v 115
  c2793 : ¬ v 397 ∨ v 82

structure Input12 (v : Nat → Prop) : Prop where
  c2794 : ¬ v 398 ∨ v 177
  c2795 : ¬ v 398 ∨ ¬ v 117
  c2796 : ¬ v 398 ∨ v 90
  c2797 : ¬ v 399 ∨ v 179
  c2798 : ¬ v 399 ∨ ¬ v 119
  c2799 : ¬ v 399 ∨ v 98
  c2800 : v 58 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398 ∨ v 399
  c2801 : ¬ v 400 ∨ v 171
  c2802 : ¬ v 400 ∨ ¬ v 121
  c2804 : ¬ v 401 ∨ v 173
  c2805 : ¬ v 401 ∨ ¬ v 123
  c2806 : ¬ v 401 ∨ v 75
  c2807 : ¬ v 402 ∨ v 175
  c2808 : ¬ v 402 ∨ ¬ v 125
  c2809 : ¬ v 402 ∨ v 83
  c2810 : ¬ v 403 ∨ v 177
  c2812 : ¬ v 403 ∨ v 91
  c2813 : ¬ v 404 ∨ v 179
  c2814 : ¬ v 404 ∨ ¬ v 129
  c2815 : ¬ v 404 ∨ v 99
  c2816 : v 59 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403 ∨ v 404
  c2817 : ¬ v 405 ∨ v 171
  c2818 : ¬ v 405 ∨ ¬ v 131
  c2820 : ¬ v 406 ∨ v 173
  c2821 : ¬ v 406 ∨ ¬ v 133
  c2822 : ¬ v 406 ∨ v 76
  c2823 : ¬ v 407 ∨ v 175
  c2824 : ¬ v 407 ∨ ¬ v 135
  c2825 : ¬ v 407 ∨ v 84
  c2826 : ¬ v 408 ∨ v 177
  c2827 : ¬ v 408 ∨ ¬ v 137
  c2828 : ¬ v 408 ∨ v 92
  c2829 : ¬ v 409 ∨ v 179
  c2830 : ¬ v 409 ∨ ¬ v 139
  c2831 : ¬ v 409 ∨ v 100
  c2832 : v 60 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408 ∨ v 409
  c2833 : ¬ v 410 ∨ v 171
  c2834 : ¬ v 410 ∨ ¬ v 141
  c2836 : ¬ v 411 ∨ v 173
  c2837 : ¬ v 411 ∨ ¬ v 143
  c2838 : ¬ v 411 ∨ v 77
  c2839 : ¬ v 412 ∨ v 175
  c2840 : ¬ v 412 ∨ ¬ v 145
  c2841 : ¬ v 412 ∨ v 85
  c2842 : ¬ v 413 ∨ v 177
  c2843 : ¬ v 413 ∨ ¬ v 147
  c2844 : ¬ v 413 ∨ v 93
  c2845 : ¬ v 414 ∨ v 179
  c2846 : ¬ v 414 ∨ ¬ v 149
  c2847 : ¬ v 414 ∨ v 101
  c2848 : v 61 ∨ v 410 ∨ v 411 ∨ v 412 ∨ v 413 ∨ v 414
  c2849 : ¬ v 415 ∨ v 171
  c2850 : ¬ v 415 ∨ ¬ v 151
  c2852 : ¬ v 416 ∨ v 173
  c2853 : ¬ v 416 ∨ ¬ v 153
  c2854 : ¬ v 416 ∨ v 78
  c2855 : ¬ v 417 ∨ v 175
  c2856 : ¬ v 417 ∨ ¬ v 155
  c2857 : ¬ v 417 ∨ v 86
  c2858 : ¬ v 418 ∨ v 177
  c2859 : ¬ v 418 ∨ ¬ v 157
  c2860 : ¬ v 418 ∨ v 94
  c2861 : ¬ v 419 ∨ v 179
  c2863 : ¬ v 419 ∨ v 102
  c2864 : v 62 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418 ∨ v 419
  c2865 : ¬ v 420 ∨ v 171
  c2866 : ¬ v 420 ∨ ¬ v 161
  c2868 : ¬ v 421 ∨ v 173
  c2869 : ¬ v 421 ∨ ¬ v 163
  c2870 : ¬ v 421 ∨ v 79
  c2871 : ¬ v 422 ∨ v 175
  c2872 : ¬ v 422 ∨ ¬ v 165
  c2873 : ¬ v 422 ∨ v 87
  c2874 : ¬ v 423 ∨ v 177
  c2875 : ¬ v 423 ∨ ¬ v 167
  c2876 : ¬ v 423 ∨ v 95
  c2877 : ¬ v 424 ∨ v 179
  c2879 : ¬ v 424 ∨ v 103
  c2880 : v 63 ∨ v 420 ∨ v 421 ∨ v 422 ∨ v 423 ∨ v 424
  c2881 : ¬ v 111 ∨ v 105

structure Input13 (v : Nat → Prop) : Prop where
  c2883 : ¬ v 105 ∨ ¬ v 111 ∨ ¬ v 113 ∨ v 106
  c2884 : ¬ v 121 ∨ v 111
  c2886 : ¬ v 111 ∨ ¬ v 121 ∨ ¬ v 123 ∨ v 113
  c2887 : ¬ v 131 ∨ v 121
  c2888 : v 121 ∨ v 131 ∨ ¬ v 133 ∨ v 123
  c2889 : ¬ v 121 ∨ ¬ v 131 ∨ ¬ v 133 ∨ v 123
  c2890 : ¬ v 141 ∨ v 131
  c2891 : v 131 ∨ v 141 ∨ ¬ v 143 ∨ v 133
  c2892 : ¬ v 131 ∨ ¬ v 141 ∨ ¬ v 143 ∨ v 133
  c2893 : ¬ v 151 ∨ v 141
  c2894 : v 141 ∨ v 151 ∨ ¬ v 153 ∨ v 143
  c2895 : ¬ v 141 ∨ ¬ v 151 ∨ ¬ v 153 ∨ v 143
  c2896 : ¬ v 161 ∨ v 151
  c2897 : v 151 ∨ v 161 ∨ ¬ v 163 ∨ v 153
  c2898 : ¬ v 151 ∨ ¬ v 161 ∨ ¬ v 163 ∨ v 153
  c2899 : ¬ v 171 ∨ v 161
  c2900 : v 161 ∨ v 171 ∨ ¬ v 173 ∨ v 163
  c2901 : ¬ v 161 ∨ ¬ v 171 ∨ ¬ v 173 ∨ v 163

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
theorem i86 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 := h.g0.c86
theorem i87 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 14 := h.g0.c87
theorem i88 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 15 := h.g0.c88
theorem i93 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 14 ∨ ¬ v 15 := h.g0.c93
theorem i126 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 14 := h.g0.c126
theorem i127 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 12 ∨ ¬ v 13 ∨ ¬ v 15 := h.g0.c127
theorem i147 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 22 := h.g0.c147
theorem i148 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 23 := h.g0.c148
theorem i151 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 23 := h.g0.c151
theorem i153 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 18 ∨ ¬ v 22 ∨ ¬ v 23 := h.g0.c153
theorem i186 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 := h.g0.c186
theorem i206 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 23 := h.g0.c206
theorem i212 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 := h.g0.c212
theorem i230 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c230
theorem i231 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 31 := h.g0.c231
theorem i250 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 30 := h.g0.c250
theorem i251 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 31 := h.g0.c251
theorem i263 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 32 := h.g0.c263
theorem i281 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 := h.g0.c281
theorem i283 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 38 := h.g0.c283
theorem i284 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 39 := h.g0.c284
theorem i287 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 := h.g0.c287
theorem i288 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 39 := h.g0.c288
theorem i297 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 38 := h.g0.c297
theorem i298 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 39 := h.g0.c298
theorem i299 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 40 := h.g0.c299
theorem i317 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 38 := h.g0.c317
theorem i318 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 39 := h.g0.c318
theorem i319 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 40 := h.g0.c319
theorem i330 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 40 := h.g0.c330
theorem i349 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 40 := h.g0.c349
theorem i352 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 45 := h.g0.c352
theorem i355 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 48 := h.g0.c355
theorem i356 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 := h.g0.c356
theorem i362 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c362
theorem i372 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c372
theorem i378 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c378
theorem i398 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 48 := h.g0.c398
theorem i422 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53 := h.g0.c422
theorem i426 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53 := h.g0.c426
theorem i430 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 54 := h.g0.c430
theorem i432 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 56 := h.g0.c432
theorem i434 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 54 ∨ ¬ v 56 := h.g0.c434
theorem i444 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 54 ∨ ¬ v 56 := h.g0.c444
theorem i450 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 56 := h.g0.c450
theorem i456 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 53 := h.g0.c456
theorem i460 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 54 := h.g0.c460
theorem i462 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 51 ∨ ¬ v 53 ∨ ¬ v 56 := h.g0.c462
theorem i466 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 54 := h.g0.c466
theorem i468 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 56 := h.g0.c468
theorem i473 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 56 := h.g0.c473
theorem i476 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 54 := h.g0.c476
theorem i480 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 52 ∨ ¬ v 54 ∨ ¬ v 56 := h.g0.c480
theorem i487 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 53 ∨ ¬ v 54 ∨ ¬ v 56 := h.g0.c487
theorem i491 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 := h.g0.c491
theorem i492 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61 := h.g0.c492
theorem i493 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 62 := h.g0.c493
theorem i494 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 63 := h.g0.c494
theorem i496 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61 := h.g0.c496
theorem i497 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 62 := h.g0.c497
theorem i498 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 63 := h.g0.c498
theorem i500 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 62 := h.g0.c500
theorem i501 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 63 := h.g0.c501
theorem i503 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 58 ∨ ¬ v 62 ∨ ¬ v 63 := h.g0.c503
theorem i506 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 := h.g0.c506
theorem i507 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 62 := h.g0.c507
theorem i508 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 63 := h.g0.c508
theorem i510 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 62 := h.g0.c510
theorem i511 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 63 := h.g0.c511
theorem i513 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 62 ∨ ¬ v 63 := h.g0.c513
theorem i516 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62 := h.g0.c516
theorem i517 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 63 := h.g0.c517
theorem i519 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 63 := h.g0.c519
theorem i522 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63 := h.g0.c522
theorem i526 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 := h.g0.c526
theorem i527 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 62 := h.g0.c527
theorem i528 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 63 := h.g0.c528
theorem i530 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 62 := h.g0.c530
theorem i531 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 63 := h.g0.c531
theorem i533 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 59 ∨ ¬ v 62 ∨ ¬ v 63 := h.g0.c533
theorem i536 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62 := h.g1.c536
theorem i537 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 63 := h.g1.c537
theorem i539 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c539
theorem i542 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c542
theorem i546 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62 := h.g1.c546
theorem i547 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 63 := h.g1.c547
theorem i549 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 60 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c549
theorem i552 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c552
theorem i556 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 61 ∨ ¬ v 62 ∨ ¬ v 63 := h.g1.c556
theorem i574 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 11 ∨ ¬ v 4 ∨ ¬ v 12 := h.g1.c574
theorem i597 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 18 ∨ ¬ v 4 ∨ ¬ v 20 := h.g1.c597
theorem i624 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 26 ∨ ¬ v 3 ∨ ¬ v 27 := h.g1.c624
theorem i652 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 3 ∨ ¬ v 35 := h.g1.c652
theorem i653 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 34 ∨ ¬ v 4 ∨ ¬ v 36 := h.g1.c653
theorem i658 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 35 ∨ ¬ v 4 ∨ ¬ v 36 := h.g1.c658
theorem i709 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 50 ∨ ¬ v 4 ∨ ¬ v 52 := h.g1.c709
theorem i720 (v : Nat → Prop) (h : Inputs v) : ¬ v 4 ∨ ¬ v 52 ∨ ¬ v 6 ∨ ¬ v 54 := h.g1.c720
theorem i737 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 58 ∨ ¬ v 4 ∨ ¬ v 60 := h.g1.c737
theorem i792 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 74 ∨ ¬ v 3 ∨ ¬ v 75 := h.g1.c792
theorem i793 (v : Nat → Prop) (h : Inputs v) : ¬ v 2 ∨ ¬ v 74 ∨ ¬ v 4 ∨ ¬ v 76 := h.g1.c793
theorem i798 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 4 ∨ ¬ v 76 := h.g1.c798
theorem i799 (v : Nat → Prop) (h : Inputs v) : ¬ v 3 ∨ ¬ v 75 ∨ ¬ v 5 ∨ ¬ v 77 := h.g1.c799
theorem i815 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 12 ∨ ¬ v 20 := h.g1.c815
theorem i816 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 17 ∨ ¬ v 13 ∨ ¬ v 21 := h.g1.c816
theorem i831 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 20 ∨ ¬ v 13 ∨ ¬ v 21 := h.g1.c831
theorem i842 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 11 ∨ ¬ v 27 := h.g1.c842
theorem i844 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 25 ∨ ¬ v 13 ∨ ¬ v 29 := h.g1.c844
theorem i855 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 27 ∨ ¬ v 13 ∨ ¬ v 29 := h.g1.c855
theorem i870 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 11 ∨ ¬ v 35 := h.g1.c870
theorem i871 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 33 ∨ ¬ v 12 ∨ ¬ v 36 := h.g1.c871
theorem i882 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 35 ∨ ¬ v 12 ∨ ¬ v 36 := h.g1.c882
theorem i954 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 11 ∨ ¬ v 59 := h.g1.c954
theorem i956 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 57 ∨ ¬ v 13 ∨ ¬ v 61 := h.g1.c956
theorem i967 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 59 ∨ ¬ v 13 ∨ ¬ v 61 := h.g1.c967
theorem i1010 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 73 ∨ ¬ v 11 ∨ ¬ v 75 := h.g1.c1010
theorem i1011 (v : Nat → Prop) (h : Inputs v) : ¬ v 9 ∨ ¬ v 73 ∨ ¬ v 12 ∨ ¬ v 76 := h.g1.c1011
theorem i1022 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 75 ∨ ¬ v 12 ∨ ¬ v 76 := h.g1.c1022
theorem i1025 (v : Nat → Prop) (h : Inputs v) : ¬ v 11 ∨ ¬ v 75 ∨ ¬ v 15 ∨ ¬ v 79 := h.g1.c1025
theorem i1028 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 76 ∨ ¬ v 14 ∨ ¬ v 78 := h.g1.c1028
theorem i1029 (v : Nat → Prop) (h : Inputs v) : ¬ v 12 ∨ ¬ v 76 ∨ ¬ v 15 ∨ ¬ v 79 := h.g1.c1029
theorem i1037 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 18 ∨ ¬ v 26 := h.g1.c1037
theorem i1040 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 25 ∨ ¬ v 21 ∨ ¬ v 29 := h.g1.c1040
theorem i1046 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 21 ∨ ¬ v 29 := h.g1.c1046
theorem i1048 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 26 ∨ ¬ v 23 ∨ ¬ v 31 := h.g1.c1048
theorem i1065 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 18 ∨ ¬ v 34 := h.g1.c1065
theorem i1067 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 33 ∨ ¬ v 20 ∨ ¬ v 36 := h.g1.c1067
theorem i1073 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 34 ∨ ¬ v 20 ∨ ¬ v 36 := h.g1.c1073
theorem i1093 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 41 ∨ ¬ v 18 ∨ ¬ v 42 := h.g1.c1093
theorem i1121 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 49 ∨ ¬ v 18 ∨ ¬ v 50 := h.g1.c1121
theorem i1142 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 52 ∨ ¬ v 24 ∨ ¬ v 56 := h.g1.c1142
theorem i1151 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 20 ∨ ¬ v 60 := h.g1.c1151
theorem i1152 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 21 ∨ ¬ v 61 := h.g1.c1152
theorem i1154 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 57 ∨ ¬ v 23 ∨ ¬ v 63 := h.g1.c1154
theorem i1158 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 21 ∨ ¬ v 61 := h.g1.c1158
theorem i1159 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 22 ∨ ¬ v 62 := h.g1.c1159
theorem i1160 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 58 ∨ ¬ v 23 ∨ ¬ v 63 := h.g1.c1160
theorem i1167 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 21 ∨ ¬ v 61 := h.g1.c1167
theorem i1168 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 22 ∨ ¬ v 62 := h.g1.c1168
theorem i1169 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 60 ∨ ¬ v 23 ∨ ¬ v 63 := h.g1.c1169
theorem i1171 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 22 ∨ ¬ v 62 := h.g1.c1171
theorem i1172 (v : Nat → Prop) (h : Inputs v) : ¬ v 21 ∨ ¬ v 61 ∨ ¬ v 23 ∨ ¬ v 63 := h.g1.c1172
theorem i1174 (v : Nat → Prop) (h : Inputs v) : ¬ v 22 ∨ ¬ v 62 ∨ ¬ v 23 ∨ ¬ v 63 := h.g1.c1174
theorem i1205 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 73 ∨ ¬ v 18 ∨ ¬ v 74 := h.g1.c1205
theorem i1207 (v : Nat → Prop) (h : Inputs v) : ¬ v 17 ∨ ¬ v 73 ∨ ¬ v 20 ∨ ¬ v 76 := h.g1.c1207
theorem i1213 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 74 ∨ ¬ v 20 ∨ ¬ v 76 := h.g1.c1213
theorem i1214 (v : Nat → Prop) (h : Inputs v) : ¬ v 18 ∨ ¬ v 74 ∨ ¬ v 21 ∨ ¬ v 77 := h.g1.c1214
theorem i1223 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 76 ∨ ¬ v 21 ∨ ¬ v 77 := h.g1.c1223
theorem i1225 (v : Nat → Prop) (h : Inputs v) : ¬ v 20 ∨ ¬ v 76 ∨ ¬ v 23 ∨ ¬ v 79 := h.g1.c1225
theorem i1233 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 26 ∨ ¬ v 34 := h.g1.c1233
theorem i1234 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 27 ∨ ¬ v 35 := h.g1.c1234
theorem i1237 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 33 ∨ ¬ v 30 ∨ ¬ v 38 := h.g1.c1237
theorem i1240 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 34 ∨ ¬ v 27 ∨ ¬ v 35 := h.g1.c1240
theorem i1248 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 35 ∨ ¬ v 30 ∨ ¬ v 38 := h.g1.c1248
theorem i1261 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 26 ∨ ¬ v 42 := h.g1.c1261
theorem i1262 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 41 ∨ ¬ v 27 ∨ ¬ v 43 := h.g1.c1262
theorem i1268 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 42 ∨ ¬ v 27 ∨ ¬ v 43 := h.g1.c1268
theorem i1275 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 29 ∨ ¬ v 45 := h.g1.c1275
theorem i1285 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 45 ∨ ¬ v 32 ∨ ¬ v 48 := h.g1.c1285
theorem i1289 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 26 ∨ ¬ v 50 := h.g1.c1289
theorem i1290 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 49 ∨ ¬ v 27 ∨ ¬ v 51 := h.g1.c1290
theorem i1299 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 50 ∨ ¬ v 30 ∨ ¬ v 54 := h.g2.c1299
theorem i1304 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 30 ∨ ¬ v 54 := h.g2.c1304
theorem i1306 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 32 ∨ ¬ v 56 := h.g2.c1306
theorem i1311 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 53 ∨ ¬ v 30 ∨ ¬ v 54 := h.g2.c1311
theorem i1315 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 54 ∨ ¬ v 32 ∨ ¬ v 56 := h.g2.c1315
theorem i1318 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 27 ∨ ¬ v 59 := h.g2.c1318
theorem i1321 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 57 ∨ ¬ v 30 ∨ ¬ v 62 := h.g2.c1321
theorem i1324 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 58 ∨ ¬ v 27 ∨ ¬ v 59 := h.g2.c1324
theorem i1340 (v : Nat → Prop) (h : Inputs v) : ¬ v 29 ∨ ¬ v 61 ∨ ¬ v 31 ∨ ¬ v 63 := h.g2.c1340
theorem i1342 (v : Nat → Prop) (h : Inputs v) : ¬ v 30 ∨ ¬ v 62 ∨ ¬ v 31 ∨ ¬ v 63 := h.g2.c1342
theorem i1373 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 73 ∨ ¬ v 26 ∨ ¬ v 74 := h.g2.c1373
theorem i1374 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 73 ∨ ¬ v 27 ∨ ¬ v 75 := h.g2.c1374
theorem i1376 (v : Nat → Prop) (h : Inputs v) : ¬ v 25 ∨ ¬ v 73 ∨ ¬ v 29 ∨ ¬ v 77 := h.g2.c1376
theorem i1380 (v : Nat → Prop) (h : Inputs v) : ¬ v 26 ∨ ¬ v 74 ∨ ¬ v 27 ∨ ¬ v 75 := h.g2.c1380
theorem i1387 (v : Nat → Prop) (h : Inputs v) : ¬ v 27 ∨ ¬ v 75 ∨ ¬ v 29 ∨ ¬ v 77 := h.g2.c1387
theorem i1401 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 41 ∨ ¬ v 34 ∨ ¬ v 42 := h.g2.c1401
theorem i1413 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 42 ∨ ¬ v 40 ∨ ¬ v 48 := h.g2.c1413
theorem i1421 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 39 ∨ ¬ v 47 := h.g2.c1421
theorem i1422 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 44 ∨ ¬ v 40 ∨ ¬ v 48 := h.g2.c1422
theorem i1428 (v : Nat → Prop) (h : Inputs v) : ¬ v 39 ∨ ¬ v 47 ∨ ¬ v 40 ∨ ¬ v 48 := h.g2.c1428
theorem i1439 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 50 ∨ ¬ v 38 ∨ ¬ v 54 := h.g2.c1439
theorem i1448 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 38 ∨ ¬ v 54 := h.g2.c1448
theorem i1450 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 52 ∨ ¬ v 40 ∨ ¬ v 56 := h.g2.c1450
theorem i1455 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 54 ∨ ¬ v 40 ∨ ¬ v 56 := h.g2.c1455
theorem i1457 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 34 ∨ ¬ v 58 := h.g2.c1457
theorem i1458 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 35 ∨ ¬ v 59 := h.g2.c1458
theorem i1459 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 36 ∨ ¬ v 60 := h.g2.c1459
theorem i1461 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 38 ∨ ¬ v 62 := h.g2.c1461
theorem i1462 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 57 ∨ ¬ v 39 ∨ ¬ v 63 := h.g2.c1462
theorem i1464 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 35 ∨ ¬ v 59 := h.g2.c1464
theorem i1465 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 36 ∨ ¬ v 60 := h.g2.c1465
theorem i1467 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 58 ∨ ¬ v 38 ∨ ¬ v 62 := h.g2.c1467
theorem i1476 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 60 ∨ ¬ v 38 ∨ ¬ v 62 := h.g2.c1476
theorem i1482 (v : Nat → Prop) (h : Inputs v) : ¬ v 38 ∨ ¬ v 62 ∨ ¬ v 39 ∨ ¬ v 63 := h.g2.c1482
theorem i1514 (v : Nat → Prop) (h : Inputs v) : ¬ v 33 ∨ ¬ v 73 ∨ ¬ v 35 ∨ ¬ v 75 := h.g2.c1514
theorem i1520 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 35 ∨ ¬ v 75 := h.g2.c1520
theorem i1521 (v : Nat → Prop) (h : Inputs v) : ¬ v 34 ∨ ¬ v 74 ∨ ¬ v 36 ∨ ¬ v 76 := h.g2.c1521
theorem i1526 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 36 ∨ ¬ v 76 := h.g2.c1526
theorem i1529 (v : Nat → Prop) (h : Inputs v) : ¬ v 35 ∨ ¬ v 75 ∨ ¬ v 39 ∨ ¬ v 79 := h.g2.c1529
theorem i1532 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 76 ∨ ¬ v 38 ∨ ¬ v 78 := h.g2.c1532
theorem i1533 (v : Nat → Prop) (h : Inputs v) : ¬ v 36 ∨ ¬ v 76 ∨ ¬ v 39 ∨ ¬ v 79 := h.g2.c1533
theorem i1544 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 45 ∨ ¬ v 53 := h.g2.c1544
theorem i1547 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 49 ∨ ¬ v 48 ∨ ¬ v 56 := h.g2.c1547
theorem i1549 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 44 ∨ ¬ v 52 := h.g2.c1549
theorem i1550 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 45 ∨ ¬ v 53 := h.g2.c1550
theorem i1553 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 48 ∨ ¬ v 56 := h.g2.c1553
theorem i1559 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 45 ∨ ¬ v 53 := h.g2.c1559
theorem i1562 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 52 ∨ ¬ v 48 ∨ ¬ v 56 := h.g2.c1562
theorem i1565 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 53 ∨ ¬ v 48 ∨ ¬ v 56 := h.g2.c1565
theorem i1571 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 44 ∨ ¬ v 60 := h.g2.c1571
theorem i1572 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 45 ∨ ¬ v 61 := h.g2.c1572
theorem i1574 (v : Nat → Prop) (h : Inputs v) : ¬ v 41 ∨ ¬ v 57 ∨ ¬ v 47 ∨ ¬ v 63 := h.g2.c1574
theorem i1576 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 43 ∨ ¬ v 59 := h.g2.c1576
theorem i1577 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 44 ∨ ¬ v 60 := h.g2.c1577
theorem i1580 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 58 ∨ ¬ v 47 ∨ ¬ v 63 := h.g2.c1580
theorem i1585 (v : Nat → Prop) (h : Inputs v) : ¬ v 43 ∨ ¬ v 59 ∨ ¬ v 47 ∨ ¬ v 63 := h.g2.c1585
theorem i1587 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 45 ∨ ¬ v 61 := h.g2.c1587
theorem i1589 (v : Nat → Prop) (h : Inputs v) : ¬ v 44 ∨ ¬ v 60 ∨ ¬ v 47 ∨ ¬ v 63 := h.g2.c1589
theorem i1592 (v : Nat → Prop) (h : Inputs v) : ¬ v 45 ∨ ¬ v 61 ∨ ¬ v 47 ∨ ¬ v 63 := h.g2.c1592
theorem i1633 (v : Nat → Prop) (h : Inputs v) : ¬ v 42 ∨ ¬ v 74 ∨ ¬ v 44 ∨ ¬ v 76 := h.g2.c1633
theorem i1656 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 53 ∨ ¬ v 61 := h.g2.c1656
theorem i1657 (v : Nat → Prop) (h : Inputs v) : ¬ v 49 ∨ ¬ v 57 ∨ ¬ v 54 ∨ ¬ v 62 := h.g2.c1657
theorem i1661 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 58 ∨ ¬ v 52 ∨ ¬ v 60 := h.g2.c1661
theorem i1662 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 58 ∨ ¬ v 53 ∨ ¬ v 61 := h.g2.c1662
theorem i1663 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 58 ∨ ¬ v 54 ∨ ¬ v 62 := h.g2.c1663
theorem i1668 (v : Nat → Prop) (h : Inputs v) : ¬ v 51 ∨ ¬ v 59 ∨ ¬ v 54 ∨ ¬ v 62 := h.g2.c1668
theorem i1671 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 60 ∨ ¬ v 53 ∨ ¬ v 61 := h.g2.c1671
theorem i1672 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 60 ∨ ¬ v 54 ∨ ¬ v 62 := h.g2.c1672
theorem i1675 (v : Nat → Prop) (h : Inputs v) : ¬ v 53 ∨ ¬ v 61 ∨ ¬ v 54 ∨ ¬ v 62 := h.g2.c1675
theorem i1700 (v : Nat → Prop) (h : Inputs v) : ¬ v 52 ∨ ¬ v 68 ∨ ¬ v 54 ∨ ¬ v 70 := h.g2.c1700
theorem i1707 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 70 ∨ ¬ v 56 ∨ ¬ v 72 := h.g2.c1707
theorem i1718 (v : Nat → Prop) (h : Inputs v) : ¬ v 50 ∨ ¬ v 74 ∨ ¬ v 53 ∨ ¬ v 77 := h.g2.c1718
theorem i1735 (v : Nat → Prop) (h : Inputs v) : ¬ v 54 ∨ ¬ v 78 ∨ ¬ v 56 ∨ ¬ v 80 := h.g2.c1735
theorem i1755 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 68 ∨ ¬ v 61 ∨ ¬ v 69 := h.g2.c1755
theorem i1756 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 68 ∨ ¬ v 62 ∨ ¬ v 70 := h.g2.c1756
theorem i1757 (v : Nat → Prop) (h : Inputs v) : ¬ v 60 ∨ ¬ v 68 ∨ ¬ v 63 ∨ ¬ v 71 := h.g2.c1757
theorem i1759 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 69 ∨ ¬ v 62 ∨ ¬ v 70 := h.g2.c1759
theorem i1760 (v : Nat → Prop) (h : Inputs v) : ¬ v 61 ∨ ¬ v 69 ∨ ¬ v 63 ∨ ¬ v 71 := h.g2.c1760
theorem i1762 (v : Nat → Prop) (h : Inputs v) : ¬ v 62 ∨ ¬ v 70 ∨ ¬ v 63 ∨ ¬ v 71 := h.g2.c1762
theorem i1766 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 73 ∨ ¬ v 59 ∨ ¬ v 75 := h.g2.c1766
theorem i1767 (v : Nat → Prop) (h : Inputs v) : ¬ v 57 ∨ ¬ v 73 ∨ ¬ v 60 ∨ ¬ v 76 := h.g3.c1767
theorem i1773 (v : Nat → Prop) (h : Inputs v) : ¬ v 58 ∨ ¬ v 74 ∨ ¬ v 60 ∨ ¬ v 76 := h.g3.c1773
theorem i1778 (v : Nat → Prop) (h : Inputs v) : ¬ v 59 ∨ ¬ v 75 ∨ ¬ v 60 ∨ ¬ v 76 := h.g3.c1778
theorem i1821 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 82 := h.g3.c1821
theorem i1822 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 83 := h.g3.c1822
theorem i1823 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 84 := h.g3.c1823
theorem i1824 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 85 := h.g3.c1824
theorem i1825 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 86 := h.g3.c1825
theorem i1826 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 87 := h.g3.c1826
theorem i1827 (v : Nat → Prop) (h : Inputs v) : ¬ v 81 ∨ ¬ v 88 := h.g3.c1827
theorem i1828 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 83 := h.g3.c1828
theorem i1829 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 84 := h.g3.c1829
theorem i1830 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 85 := h.g3.c1830
theorem i1831 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 86 := h.g3.c1831
theorem i1832 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 87 := h.g3.c1832
theorem i1833 (v : Nat → Prop) (h : Inputs v) : ¬ v 82 ∨ ¬ v 88 := h.g3.c1833
theorem i1834 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 84 := h.g3.c1834
theorem i1835 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 85 := h.g3.c1835
theorem i1836 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 86 := h.g3.c1836
theorem i1837 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 87 := h.g3.c1837
theorem i1838 (v : Nat → Prop) (h : Inputs v) : ¬ v 83 ∨ ¬ v 88 := h.g3.c1838
theorem i1839 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 85 := h.g3.c1839
theorem i1840 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 86 := h.g3.c1840
theorem i1841 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 87 := h.g3.c1841
theorem i1842 (v : Nat → Prop) (h : Inputs v) : ¬ v 84 ∨ ¬ v 88 := h.g3.c1842
theorem i1843 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 86 := h.g3.c1843
theorem i1844 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 87 := h.g3.c1844
theorem i1845 (v : Nat → Prop) (h : Inputs v) : ¬ v 85 ∨ ¬ v 88 := h.g3.c1845
theorem i1846 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 87 := h.g3.c1846
theorem i1847 (v : Nat → Prop) (h : Inputs v) : ¬ v 86 ∨ ¬ v 88 := h.g3.c1847
theorem i1849 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 90 := h.g3.c1849
theorem i1850 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 91 := h.g3.c1850
theorem i1851 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 92 := h.g3.c1851
theorem i1852 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 93 := h.g3.c1852
theorem i1853 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 94 := h.g3.c1853
theorem i1854 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 95 := h.g3.c1854
theorem i1855 (v : Nat → Prop) (h : Inputs v) : ¬ v 89 ∨ ¬ v 96 := h.g3.c1855
theorem i1856 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 91 := h.g3.c1856
theorem i1857 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 92 := h.g3.c1857
theorem i1858 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 93 := h.g3.c1858
theorem i1859 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 94 := h.g3.c1859
theorem i1860 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 95 := h.g3.c1860
theorem i1861 (v : Nat → Prop) (h : Inputs v) : ¬ v 90 ∨ ¬ v 96 := h.g3.c1861
theorem i1862 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 92 := h.g3.c1862
theorem i1863 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 93 := h.g3.c1863
theorem i1864 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 94 := h.g3.c1864
theorem i1865 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 95 := h.g3.c1865
theorem i1866 (v : Nat → Prop) (h : Inputs v) : ¬ v 91 ∨ ¬ v 96 := h.g3.c1866
theorem i1867 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 93 := h.g3.c1867
theorem i1868 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 94 := h.g3.c1868
theorem i1869 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 95 := h.g3.c1869
theorem i1870 (v : Nat → Prop) (h : Inputs v) : ¬ v 92 ∨ ¬ v 96 := h.g3.c1870
theorem i1871 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 94 := h.g3.c1871
theorem i1872 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 95 := h.g3.c1872
theorem i1873 (v : Nat → Prop) (h : Inputs v) : ¬ v 93 ∨ ¬ v 96 := h.g3.c1873
theorem i1874 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 95 := h.g3.c1874
theorem i1875 (v : Nat → Prop) (h : Inputs v) : ¬ v 94 ∨ ¬ v 96 := h.g3.c1875
theorem i1876 (v : Nat → Prop) (h : Inputs v) : ¬ v 95 ∨ ¬ v 96 := h.g3.c1876
theorem i1877 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 98 := h.g3.c1877
theorem i1878 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 99 := h.g3.c1878
theorem i1879 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 100 := h.g3.c1879
theorem i1880 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 101 := h.g3.c1880
theorem i1881 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 102 := h.g3.c1881
theorem i1882 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 103 := h.g3.c1882
theorem i1883 (v : Nat → Prop) (h : Inputs v) : ¬ v 97 ∨ ¬ v 104 := h.g3.c1883
theorem i1884 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 99 := h.g3.c1884
theorem i1885 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 100 := h.g3.c1885
theorem i1886 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 101 := h.g3.c1886
theorem i1887 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 102 := h.g3.c1887
theorem i1888 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 103 := h.g3.c1888
theorem i1889 (v : Nat → Prop) (h : Inputs v) : ¬ v 98 ∨ ¬ v 104 := h.g3.c1889
theorem i1890 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 100 := h.g3.c1890
theorem i1891 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 101 := h.g3.c1891
theorem i1892 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 102 := h.g3.c1892
theorem i1893 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 103 := h.g3.c1893
theorem i1894 (v : Nat → Prop) (h : Inputs v) : ¬ v 99 ∨ ¬ v 104 := h.g3.c1894
theorem i1895 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 101 := h.g3.c1895
theorem i1896 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 102 := h.g3.c1896
theorem i1897 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 103 := h.g3.c1897
theorem i1898 (v : Nat → Prop) (h : Inputs v) : ¬ v 100 ∨ ¬ v 104 := h.g3.c1898
theorem i1899 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 102 := h.g4.c1899
theorem i1900 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 103 := h.g4.c1900
theorem i1901 (v : Nat → Prop) (h : Inputs v) : ¬ v 101 ∨ ¬ v 104 := h.g4.c1901
theorem i1902 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 103 := h.g4.c1902
theorem i1903 (v : Nat → Prop) (h : Inputs v) : ¬ v 102 ∨ ¬ v 104 := h.g4.c1903
theorem i1904 (v : Nat → Prop) (h : Inputs v) : ¬ v 103 ∨ ¬ v 104 := h.g4.c1904
theorem i1905 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 107 := h.g4.c1905
theorem i1906 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 108 := h.g4.c1906
theorem i1907 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 106 ∨ ¬ v 109 := h.g4.c1907
theorem i1908 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 108 := h.g4.c1908
theorem i1909 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 107 ∨ ¬ v 109 := h.g4.c1909
theorem i1910 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 108 ∨ ¬ v 109 := h.g4.c1910
theorem i1916 (v : Nat → Prop) (h : Inputs v) : ¬ v 110 ∨ ¬ v 111 := h.g4.c1916
theorem i1918 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 106 := h.g4.c1918
theorem i1919 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ ¬ v 113 := h.g4.c1919
theorem i1920 (v : Nat → Prop) (h : Inputs v) : ¬ v 112 ∨ v 74 := h.g4.c1920
theorem i1921 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 107 := h.g4.c1921
theorem i1922 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ ¬ v 115 := h.g4.c1922
theorem i1923 (v : Nat → Prop) (h : Inputs v) : ¬ v 114 ∨ v 82 := h.g4.c1923
theorem i1924 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 108 := h.g4.c1924
theorem i1925 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ ¬ v 117 := h.g4.c1925
theorem i1926 (v : Nat → Prop) (h : Inputs v) : ¬ v 116 ∨ v 90 := h.g4.c1926
theorem i1927 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 109 := h.g4.c1927
theorem i1929 (v : Nat → Prop) (h : Inputs v) : ¬ v 118 ∨ v 98 := h.g4.c1929
theorem i1930 (v : Nat → Prop) (h : Inputs v) : v 2 ∨ v 110 ∨ v 112 ∨ v 114 ∨ v 116 ∨ v 118 := h.g4.c1930
theorem i1932 (v : Nat → Prop) (h : Inputs v) : ¬ v 120 ∨ ¬ v 121 := h.g4.c1932
theorem i1934 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 106 := h.g4.c1934
theorem i1935 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ ¬ v 123 := h.g4.c1935
theorem i1936 (v : Nat → Prop) (h : Inputs v) : ¬ v 122 ∨ v 75 := h.g4.c1936
theorem i1937 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ v 107 := h.g4.c1937
theorem i1938 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ ¬ v 125 := h.g4.c1938
theorem i1939 (v : Nat → Prop) (h : Inputs v) : ¬ v 124 ∨ v 83 := h.g4.c1939
theorem i1940 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 108 := h.g4.c1940
theorem i1941 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ ¬ v 127 := h.g4.c1941
theorem i1942 (v : Nat → Prop) (h : Inputs v) : ¬ v 126 ∨ v 91 := h.g4.c1942
theorem i1943 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ v 109 := h.g4.c1943
theorem i1944 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ ¬ v 129 := h.g4.c1944
theorem i1945 (v : Nat → Prop) (h : Inputs v) : ¬ v 128 ∨ v 99 := h.g4.c1945
theorem i1946 (v : Nat → Prop) (h : Inputs v) : v 3 ∨ v 120 ∨ v 122 ∨ v 124 ∨ v 126 ∨ v 128 := h.g4.c1946
theorem i1948 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ ¬ v 131 := h.g4.c1948
theorem i1949 (v : Nat → Prop) (h : Inputs v) : ¬ v 130 ∨ v 68 := h.g4.c1949
theorem i1950 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 106 := h.g4.c1950
theorem i1951 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ ¬ v 133 := h.g4.c1951
theorem i1952 (v : Nat → Prop) (h : Inputs v) : ¬ v 132 ∨ v 76 := h.g4.c1952
theorem i1953 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ v 107 := h.g4.c1953
theorem i1955 (v : Nat → Prop) (h : Inputs v) : ¬ v 134 ∨ v 84 := h.g4.c1955
theorem i1956 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 108 := h.g4.c1956
theorem i1958 (v : Nat → Prop) (h : Inputs v) : ¬ v 136 ∨ v 92 := h.g4.c1958
theorem i1959 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 109 := h.g4.c1959
theorem i1961 (v : Nat → Prop) (h : Inputs v) : ¬ v 138 ∨ v 100 := h.g4.c1961
theorem i1962 (v : Nat → Prop) (h : Inputs v) : v 4 ∨ v 130 ∨ v 132 ∨ v 134 ∨ v 136 ∨ v 138 := h.g4.c1962
theorem i1964 (v : Nat → Prop) (h : Inputs v) : ¬ v 140 ∨ ¬ v 141 := h.g4.c1964
theorem i1966 (v : Nat → Prop) (h : Inputs v) : ¬ v 142 ∨ v 106 := h.g4.c1966
theorem i1971 (v : Nat → Prop) (h : Inputs v) : ¬ v 144 ∨ v 85 := h.g4.c1971
theorem i1974 (v : Nat → Prop) (h : Inputs v) : ¬ v 146 ∨ v 93 := h.g4.c1974
theorem i1977 (v : Nat → Prop) (h : Inputs v) : ¬ v 148 ∨ v 101 := h.g4.c1977
theorem i1978 (v : Nat → Prop) (h : Inputs v) : v 5 ∨ v 140 ∨ v 142 ∨ v 144 ∨ v 146 ∨ v 148 := h.g4.c1978
theorem i1981 (v : Nat → Prop) (h : Inputs v) : ¬ v 150 ∨ v 70 := h.g4.c1981
theorem i1983 (v : Nat → Prop) (h : Inputs v) : ¬ v 152 ∨ ¬ v 153 := h.g4.c1983
theorem i1987 (v : Nat → Prop) (h : Inputs v) : ¬ v 154 ∨ v 86 := h.g4.c1987
theorem i1989 (v : Nat → Prop) (h : Inputs v) : ¬ v 156 ∨ ¬ v 157 := h.g4.c1989
theorem i1993 (v : Nat → Prop) (h : Inputs v) : ¬ v 158 ∨ v 102 := h.g4.c1993
theorem i1994 (v : Nat → Prop) (h : Inputs v) : v 6 ∨ v 150 ∨ v 152 ∨ v 154 ∨ v 156 ∨ v 158 := h.g4.c1994
theorem i2027 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 115 := h.g4.c2027
theorem i2028 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 117 := h.g4.c2028
theorem i2029 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 113 ∨ ¬ v 119 := h.g4.c2029
theorem i2030 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 115 ∨ ¬ v 117 := h.g4.c2030
theorem i2031 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 115 ∨ ¬ v 119 := h.g4.c2031
theorem i2032 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 117 ∨ ¬ v 119 := h.g4.c2032
theorem i2038 (v : Nat → Prop) (h : Inputs v) : ¬ v 180 ∨ ¬ v 105 := h.g4.c2038
theorem i2040 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ v 113 := h.g4.c2040
theorem i2041 (v : Nat → Prop) (h : Inputs v) : ¬ v 181 ∨ ¬ v 106 := h.g4.c2041
theorem i2043 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 115 := h.g4.c2043
theorem i2044 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ ¬ v 107 := h.g4.c2044
theorem i2045 (v : Nat → Prop) (h : Inputs v) : ¬ v 182 ∨ v 81 := h.g4.c2045
theorem i2046 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 117 := h.g4.c2046
theorem i2048 (v : Nat → Prop) (h : Inputs v) : ¬ v 183 ∨ v 89 := h.g4.c2048
theorem i2049 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 119 := h.g4.c2049
theorem i2051 (v : Nat → Prop) (h : Inputs v) : ¬ v 184 ∨ v 97 := h.g4.c2051
theorem i2052 (v : Nat → Prop) (h : Inputs v) : v 9 ∨ v 180 ∨ v 181 ∨ v 182 ∨ v 183 ∨ v 184 := h.g4.c2052
theorem i2054 (v : Nat → Prop) (h : Inputs v) : ¬ v 185 ∨ ¬ v 121 := h.g5.c2054
theorem i2056 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 113 := h.g5.c2056
theorem i2057 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ ¬ v 123 := h.g5.c2057
theorem i2058 (v : Nat → Prop) (h : Inputs v) : ¬ v 186 ∨ v 75 := h.g5.c2058
theorem i2059 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 115 := h.g5.c2059
theorem i2060 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ ¬ v 125 := h.g5.c2060
theorem i2061 (v : Nat → Prop) (h : Inputs v) : ¬ v 187 ∨ v 83 := h.g5.c2061
theorem i2062 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 117 := h.g5.c2062
theorem i2063 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ ¬ v 127 := h.g5.c2063
theorem i2064 (v : Nat → Prop) (h : Inputs v) : ¬ v 188 ∨ v 91 := h.g5.c2064
theorem i2065 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 119 := h.g5.c2065
theorem i2066 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ ¬ v 129 := h.g5.c2066
theorem i2067 (v : Nat → Prop) (h : Inputs v) : ¬ v 189 ∨ v 99 := h.g5.c2067
theorem i2068 (v : Nat → Prop) (h : Inputs v) : v 11 ∨ v 185 ∨ v 186 ∨ v 187 ∨ v 188 ∨ v 189 := h.g5.c2068
theorem i2070 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ ¬ v 131 := h.g5.c2070
theorem i2071 (v : Nat → Prop) (h : Inputs v) : ¬ v 190 ∨ v 68 := h.g5.c2071
theorem i2072 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 113 := h.g5.c2072
theorem i2074 (v : Nat → Prop) (h : Inputs v) : ¬ v 191 ∨ v 76 := h.g5.c2074
theorem i2075 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 115 := h.g5.c2075
theorem i2077 (v : Nat → Prop) (h : Inputs v) : ¬ v 192 ∨ v 84 := h.g5.c2077
theorem i2078 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 117 := h.g5.c2078
theorem i2080 (v : Nat → Prop) (h : Inputs v) : ¬ v 193 ∨ v 92 := h.g5.c2080
theorem i2081 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 119 := h.g5.c2081
theorem i2082 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ ¬ v 139 := h.g5.c2082
theorem i2083 (v : Nat → Prop) (h : Inputs v) : ¬ v 194 ∨ v 100 := h.g5.c2083
theorem i2084 (v : Nat → Prop) (h : Inputs v) : v 12 ∨ v 190 ∨ v 191 ∨ v 192 ∨ v 193 ∨ v 194 := h.g5.c2084
theorem i2086 (v : Nat → Prop) (h : Inputs v) : ¬ v 195 ∨ ¬ v 141 := h.g5.c2086
theorem i2088 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 113 := h.g5.c2088
theorem i2090 (v : Nat → Prop) (h : Inputs v) : ¬ v 196 ∨ v 77 := h.g5.c2090
theorem i2091 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 115 := h.g5.c2091
theorem i2093 (v : Nat → Prop) (h : Inputs v) : ¬ v 197 ∨ v 85 := h.g5.c2093
theorem i2094 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 117 := h.g5.c2094
theorem i2096 (v : Nat → Prop) (h : Inputs v) : ¬ v 198 ∨ v 93 := h.g5.c2096
theorem i2097 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 119 := h.g5.c2097
theorem i2098 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ ¬ v 149 := h.g5.c2098
theorem i2099 (v : Nat → Prop) (h : Inputs v) : ¬ v 199 ∨ v 101 := h.g5.c2099
theorem i2100 (v : Nat → Prop) (h : Inputs v) : v 13 ∨ v 195 ∨ v 196 ∨ v 197 ∨ v 198 ∨ v 199 := h.g5.c2100
theorem i2102 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ ¬ v 151 := h.g5.c2102
theorem i2103 (v : Nat → Prop) (h : Inputs v) : ¬ v 200 ∨ v 70 := h.g5.c2103
theorem i2104 (v : Nat → Prop) (h : Inputs v) : ¬ v 201 ∨ v 113 := h.g5.c2104
theorem i2109 (v : Nat → Prop) (h : Inputs v) : ¬ v 202 ∨ v 86 := h.g5.c2109
theorem i2110 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 117 := h.g5.c2110
theorem i2112 (v : Nat → Prop) (h : Inputs v) : ¬ v 203 ∨ v 94 := h.g5.c2112
theorem i2113 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 119 := h.g5.c2113
theorem i2115 (v : Nat → Prop) (h : Inputs v) : ¬ v 204 ∨ v 102 := h.g5.c2115
theorem i2116 (v : Nat → Prop) (h : Inputs v) : v 14 ∨ v 200 ∨ v 201 ∨ v 202 ∨ v 203 ∨ v 204 := h.g5.c2116
theorem i2118 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ ¬ v 161 := h.g5.c2118
theorem i2119 (v : Nat → Prop) (h : Inputs v) : ¬ v 205 ∨ v 71 := h.g5.c2119
theorem i2120 (v : Nat → Prop) (h : Inputs v) : ¬ v 206 ∨ v 113 := h.g5.c2120
theorem i2125 (v : Nat → Prop) (h : Inputs v) : ¬ v 207 ∨ v 87 := h.g5.c2125
theorem i2126 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 117 := h.g5.c2126
theorem i2128 (v : Nat → Prop) (h : Inputs v) : ¬ v 208 ∨ v 95 := h.g5.c2128
theorem i2131 (v : Nat → Prop) (h : Inputs v) : ¬ v 209 ∨ v 103 := h.g5.c2131
theorem i2132 (v : Nat → Prop) (h : Inputs v) : v 15 ∨ v 205 ∨ v 206 ∨ v 207 ∨ v 208 ∨ v 209 := h.g5.c2132
theorem i2149 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 125 := h.g5.c2149
theorem i2150 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 127 := h.g5.c2150
theorem i2151 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 123 ∨ ¬ v 129 := h.g5.c2151
theorem i2152 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 127 := h.g5.c2152
theorem i2153 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 125 ∨ ¬ v 129 := h.g5.c2153
theorem i2154 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 127 ∨ ¬ v 129 := h.g5.c2154
theorem i2155 (v : Nat → Prop) (h : Inputs v) : ¬ v 123 ∨ ¬ v 125 ∨ ¬ v 127 := h.g5.c2155
theorem i2158 (v : Nat → Prop) (h : Inputs v) : ¬ v 125 ∨ ¬ v 127 ∨ ¬ v 129 := h.g5.c2158
theorem i2160 (v : Nat → Prop) (h : Inputs v) : ¬ v 215 ∨ ¬ v 105 := h.g5.c2160
theorem i2162 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ v 123 := h.g5.c2162
theorem i2163 (v : Nat → Prop) (h : Inputs v) : ¬ v 216 ∨ ¬ v 106 := h.g5.c2163
theorem i2165 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 125 := h.g5.c2165
theorem i2166 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ ¬ v 107 := h.g5.c2166
theorem i2167 (v : Nat → Prop) (h : Inputs v) : ¬ v 217 ∨ v 81 := h.g5.c2167
theorem i2168 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 127 := h.g5.c2168
theorem i2169 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ ¬ v 108 := h.g5.c2169
theorem i2170 (v : Nat → Prop) (h : Inputs v) : ¬ v 218 ∨ v 89 := h.g5.c2170
theorem i2171 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 129 := h.g5.c2171
theorem i2172 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ ¬ v 109 := h.g5.c2172
theorem i2173 (v : Nat → Prop) (h : Inputs v) : ¬ v 219 ∨ v 97 := h.g5.c2173
theorem i2174 (v : Nat → Prop) (h : Inputs v) : v 17 ∨ v 215 ∨ v 216 ∨ v 217 ∨ v 218 ∨ v 219 := h.g5.c2174
theorem i2175 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ v 121 := h.g5.c2175
theorem i2176 (v : Nat → Prop) (h : Inputs v) : ¬ v 220 ∨ ¬ v 111 := h.g5.c2176
theorem i2178 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ v 123 := h.g5.c2178
theorem i2179 (v : Nat → Prop) (h : Inputs v) : ¬ v 221 ∨ ¬ v 113 := h.g5.c2179
theorem i2181 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 125 := h.g5.c2181
theorem i2182 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ ¬ v 115 := h.g6.c2182
theorem i2183 (v : Nat → Prop) (h : Inputs v) : ¬ v 222 ∨ v 82 := h.g6.c2183
theorem i2184 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 127 := h.g6.c2184
theorem i2185 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ ¬ v 117 := h.g6.c2185
theorem i2186 (v : Nat → Prop) (h : Inputs v) : ¬ v 223 ∨ v 90 := h.g6.c2186
theorem i2187 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 129 := h.g6.c2187
theorem i2188 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ ¬ v 119 := h.g6.c2188
theorem i2189 (v : Nat → Prop) (h : Inputs v) : ¬ v 224 ∨ v 98 := h.g6.c2189
theorem i2190 (v : Nat → Prop) (h : Inputs v) : v 18 ∨ v 220 ∨ v 221 ∨ v 222 ∨ v 223 ∨ v 224 := h.g6.c2190
theorem i2192 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ ¬ v 131 := h.g6.c2192
theorem i2193 (v : Nat → Prop) (h : Inputs v) : ¬ v 225 ∨ v 68 := h.g6.c2193
theorem i2194 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 123 := h.g6.c2194
theorem i2195 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ ¬ v 133 := h.g6.c2195
theorem i2196 (v : Nat → Prop) (h : Inputs v) : ¬ v 226 ∨ v 76 := h.g6.c2196
theorem i2197 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 125 := h.g6.c2197
theorem i2198 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ ¬ v 135 := h.g6.c2198
theorem i2199 (v : Nat → Prop) (h : Inputs v) : ¬ v 227 ∨ v 84 := h.g6.c2199
theorem i2200 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 127 := h.g6.c2200
theorem i2201 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ ¬ v 137 := h.g6.c2201
theorem i2202 (v : Nat → Prop) (h : Inputs v) : ¬ v 228 ∨ v 92 := h.g6.c2202
theorem i2203 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 129 := h.g6.c2203
theorem i2204 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ ¬ v 139 := h.g6.c2204
theorem i2205 (v : Nat → Prop) (h : Inputs v) : ¬ v 229 ∨ v 100 := h.g6.c2205
theorem i2206 (v : Nat → Prop) (h : Inputs v) : v 20 ∨ v 225 ∨ v 226 ∨ v 227 ∨ v 228 ∨ v 229 := h.g6.c2206
theorem i2207 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 121 := h.g6.c2207
theorem i2208 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ ¬ v 141 := h.g6.c2208
theorem i2209 (v : Nat → Prop) (h : Inputs v) : ¬ v 230 ∨ v 69 := h.g6.c2209
theorem i2210 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ v 123 := h.g6.c2210
theorem i2211 (v : Nat → Prop) (h : Inputs v) : ¬ v 231 ∨ ¬ v 143 := h.g6.c2211
theorem i2213 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 125 := h.g6.c2213
theorem i2214 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ ¬ v 145 := h.g6.c2214
theorem i2215 (v : Nat → Prop) (h : Inputs v) : ¬ v 232 ∨ v 85 := h.g6.c2215
theorem i2216 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 127 := h.g6.c2216
theorem i2217 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ ¬ v 147 := h.g6.c2217
theorem i2218 (v : Nat → Prop) (h : Inputs v) : ¬ v 233 ∨ v 93 := h.g6.c2218
theorem i2219 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 129 := h.g6.c2219
theorem i2220 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ ¬ v 149 := h.g6.c2220
theorem i2221 (v : Nat → Prop) (h : Inputs v) : ¬ v 234 ∨ v 101 := h.g6.c2221
theorem i2222 (v : Nat → Prop) (h : Inputs v) : v 21 ∨ v 230 ∨ v 231 ∨ v 232 ∨ v 233 ∨ v 234 := h.g6.c2222
theorem i2223 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 121 := h.g6.c2223
theorem i2224 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ ¬ v 151 := h.g6.c2224
theorem i2225 (v : Nat → Prop) (h : Inputs v) : ¬ v 235 ∨ v 70 := h.g6.c2225
theorem i2226 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ v 123 := h.g6.c2226
theorem i2227 (v : Nat → Prop) (h : Inputs v) : ¬ v 236 ∨ ¬ v 153 := h.g6.c2227
theorem i2229 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 125 := h.g6.c2229
theorem i2231 (v : Nat → Prop) (h : Inputs v) : ¬ v 237 ∨ v 86 := h.g6.c2231
theorem i2232 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 127 := h.g6.c2232
theorem i2234 (v : Nat → Prop) (h : Inputs v) : ¬ v 238 ∨ v 94 := h.g6.c2234
theorem i2235 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 129 := h.g6.c2235
theorem i2237 (v : Nat → Prop) (h : Inputs v) : ¬ v 239 ∨ v 102 := h.g6.c2237
theorem i2238 (v : Nat → Prop) (h : Inputs v) : v 22 ∨ v 235 ∨ v 236 ∨ v 237 ∨ v 238 ∨ v 239 := h.g6.c2238
theorem i2239 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 121 := h.g6.c2239
theorem i2240 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ ¬ v 161 := h.g6.c2240
theorem i2241 (v : Nat → Prop) (h : Inputs v) : ¬ v 240 ∨ v 71 := h.g6.c2241
theorem i2242 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ v 123 := h.g6.c2242
theorem i2243 (v : Nat → Prop) (h : Inputs v) : ¬ v 241 ∨ ¬ v 163 := h.g6.c2243
theorem i2245 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 125 := h.g6.c2245
theorem i2247 (v : Nat → Prop) (h : Inputs v) : ¬ v 242 ∨ v 87 := h.g6.c2247
theorem i2248 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 127 := h.g6.c2248
theorem i2250 (v : Nat → Prop) (h : Inputs v) : ¬ v 243 ∨ v 95 := h.g6.c2250
theorem i2251 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 129 := h.g6.c2251
theorem i2253 (v : Nat → Prop) (h : Inputs v) : ¬ v 244 ∨ v 103 := h.g6.c2253
theorem i2254 (v : Nat → Prop) (h : Inputs v) : v 23 ∨ v 240 ∨ v 241 ∨ v 242 ∨ v 243 ∨ v 244 := h.g6.c2254
theorem i2257 (v : Nat → Prop) (h : Inputs v) : ¬ v 245 ∨ v 72 := h.g6.c2257
theorem i2258 (v : Nat → Prop) (h : Inputs v) : ¬ v 246 ∨ v 123 := h.g6.c2258
theorem i2263 (v : Nat → Prop) (h : Inputs v) : ¬ v 247 ∨ v 88 := h.g6.c2263
theorem i2266 (v : Nat → Prop) (h : Inputs v) : ¬ v 248 ∨ v 96 := h.g6.c2266
theorem i2269 (v : Nat → Prop) (h : Inputs v) : ¬ v 249 ∨ v 104 := h.g6.c2269
theorem i2270 (v : Nat → Prop) (h : Inputs v) : v 24 ∨ v 245 ∨ v 246 ∨ v 247 ∨ v 248 ∨ v 249 := h.g6.c2270
theorem i2271 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 133 ∨ ¬ v 135 := h.g6.c2271
theorem i2272 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 133 ∨ ¬ v 137 := h.g6.c2272
theorem i2273 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 133 ∨ ¬ v 139 := h.g6.c2273
theorem i2274 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 135 ∨ ¬ v 137 := h.g6.c2274
theorem i2275 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 135 ∨ ¬ v 139 := h.g6.c2275
theorem i2276 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 137 ∨ ¬ v 139 := h.g6.c2276
theorem i2278 (v : Nat → Prop) (h : Inputs v) : ¬ v 133 ∨ ¬ v 135 ∨ ¬ v 139 := h.g6.c2278
theorem i2281 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ v 131 := h.g6.c2281
theorem i2282 (v : Nat → Prop) (h : Inputs v) : ¬ v 250 ∨ ¬ v 105 := h.g6.c2282
theorem i2284 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 133 := h.g6.c2284
theorem i2285 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ ¬ v 106 := h.g6.c2285
theorem i2286 (v : Nat → Prop) (h : Inputs v) : ¬ v 251 ∨ v 73 := h.g7.c2286
theorem i2287 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 135 := h.g7.c2287
theorem i2289 (v : Nat → Prop) (h : Inputs v) : ¬ v 252 ∨ v 81 := h.g7.c2289
theorem i2290 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 137 := h.g7.c2290
theorem i2291 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ ¬ v 108 := h.g7.c2291
theorem i2292 (v : Nat → Prop) (h : Inputs v) : ¬ v 253 ∨ v 89 := h.g7.c2292
theorem i2293 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 139 := h.g7.c2293
theorem i2295 (v : Nat → Prop) (h : Inputs v) : ¬ v 254 ∨ v 97 := h.g7.c2295
theorem i2296 (v : Nat → Prop) (h : Inputs v) : v 25 ∨ v 250 ∨ v 251 ∨ v 252 ∨ v 253 ∨ v 254 := h.g7.c2296
theorem i2297 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ v 131 := h.g7.c2297
theorem i2298 (v : Nat → Prop) (h : Inputs v) : ¬ v 255 ∨ ¬ v 111 := h.g7.c2298
theorem i2300 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 133 := h.g7.c2300
theorem i2301 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ ¬ v 113 := h.g7.c2301
theorem i2302 (v : Nat → Prop) (h : Inputs v) : ¬ v 256 ∨ v 74 := h.g7.c2302
theorem i2303 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 135 := h.g7.c2303
theorem i2304 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ ¬ v 115 := h.g7.c2304
theorem i2305 (v : Nat → Prop) (h : Inputs v) : ¬ v 257 ∨ v 82 := h.g7.c2305
theorem i2306 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 137 := h.g7.c2306
theorem i2307 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ ¬ v 117 := h.g7.c2307
theorem i2308 (v : Nat → Prop) (h : Inputs v) : ¬ v 258 ∨ v 90 := h.g7.c2308
theorem i2309 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 139 := h.g7.c2309
theorem i2310 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ ¬ v 119 := h.g7.c2310
theorem i2311 (v : Nat → Prop) (h : Inputs v) : ¬ v 259 ∨ v 98 := h.g7.c2311
theorem i2312 (v : Nat → Prop) (h : Inputs v) : v 26 ∨ v 255 ∨ v 256 ∨ v 257 ∨ v 258 ∨ v 259 := h.g7.c2312
theorem i2313 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ v 131 := h.g7.c2313
theorem i2314 (v : Nat → Prop) (h : Inputs v) : ¬ v 260 ∨ ¬ v 121 := h.g7.c2314
theorem i2316 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 133 := h.g7.c2316
theorem i2317 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ ¬ v 123 := h.g7.c2317
theorem i2318 (v : Nat → Prop) (h : Inputs v) : ¬ v 261 ∨ v 75 := h.g7.c2318
theorem i2319 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 135 := h.g7.c2319
theorem i2320 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ ¬ v 125 := h.g7.c2320
theorem i2321 (v : Nat → Prop) (h : Inputs v) : ¬ v 262 ∨ v 83 := h.g7.c2321
theorem i2322 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 137 := h.g7.c2322
theorem i2323 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ ¬ v 127 := h.g7.c2323
theorem i2324 (v : Nat → Prop) (h : Inputs v) : ¬ v 263 ∨ v 91 := h.g7.c2324
theorem i2325 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 139 := h.g7.c2325
theorem i2326 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ ¬ v 129 := h.g7.c2326
theorem i2327 (v : Nat → Prop) (h : Inputs v) : ¬ v 264 ∨ v 99 := h.g7.c2327
theorem i2328 (v : Nat → Prop) (h : Inputs v) : v 27 ∨ v 260 ∨ v 261 ∨ v 262 ∨ v 263 ∨ v 264 := h.g7.c2328
theorem i2329 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ v 131 := h.g7.c2329
theorem i2330 (v : Nat → Prop) (h : Inputs v) : ¬ v 265 ∨ ¬ v 141 := h.g7.c2330
theorem i2332 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 133 := h.g7.c2332
theorem i2333 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ ¬ v 143 := h.g7.c2333
theorem i2334 (v : Nat → Prop) (h : Inputs v) : ¬ v 266 ∨ v 77 := h.g7.c2334
theorem i2335 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 135 := h.g7.c2335
theorem i2336 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ ¬ v 145 := h.g7.c2336
theorem i2337 (v : Nat → Prop) (h : Inputs v) : ¬ v 267 ∨ v 85 := h.g7.c2337
theorem i2338 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 137 := h.g7.c2338
theorem i2339 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ ¬ v 147 := h.g7.c2339
theorem i2340 (v : Nat → Prop) (h : Inputs v) : ¬ v 268 ∨ v 93 := h.g7.c2340
theorem i2341 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 139 := h.g7.c2341
theorem i2342 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ ¬ v 149 := h.g7.c2342
theorem i2343 (v : Nat → Prop) (h : Inputs v) : ¬ v 269 ∨ v 101 := h.g7.c2343
theorem i2344 (v : Nat → Prop) (h : Inputs v) : v 29 ∨ v 265 ∨ v 266 ∨ v 267 ∨ v 268 ∨ v 269 := h.g7.c2344
theorem i2345 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 131 := h.g7.c2345
theorem i2346 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ ¬ v 151 := h.g7.c2346
theorem i2347 (v : Nat → Prop) (h : Inputs v) : ¬ v 270 ∨ v 70 := h.g7.c2347
theorem i2348 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ v 133 := h.g7.c2348
theorem i2349 (v : Nat → Prop) (h : Inputs v) : ¬ v 271 ∨ ¬ v 153 := h.g7.c2349
theorem i2351 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 135 := h.g7.c2351
theorem i2353 (v : Nat → Prop) (h : Inputs v) : ¬ v 272 ∨ v 86 := h.g7.c2353
theorem i2355 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ ¬ v 157 := h.g7.c2355
theorem i2356 (v : Nat → Prop) (h : Inputs v) : ¬ v 273 ∨ v 94 := h.g7.c2356
theorem i2357 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 139 := h.g7.c2357
theorem i2359 (v : Nat → Prop) (h : Inputs v) : ¬ v 274 ∨ v 102 := h.g7.c2359
theorem i2360 (v : Nat → Prop) (h : Inputs v) : v 30 ∨ v 270 ∨ v 271 ∨ v 272 ∨ v 273 ∨ v 274 := h.g7.c2360
theorem i2361 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 131 := h.g7.c2361
theorem i2362 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ ¬ v 161 := h.g7.c2362
theorem i2363 (v : Nat → Prop) (h : Inputs v) : ¬ v 275 ∨ v 71 := h.g7.c2363
theorem i2364 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ v 133 := h.g7.c2364
theorem i2365 (v : Nat → Prop) (h : Inputs v) : ¬ v 276 ∨ ¬ v 163 := h.g7.c2365
theorem i2367 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 135 := h.g7.c2367
theorem i2369 (v : Nat → Prop) (h : Inputs v) : ¬ v 277 ∨ v 87 := h.g7.c2369
theorem i2371 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ ¬ v 167 := h.g7.c2371
theorem i2372 (v : Nat → Prop) (h : Inputs v) : ¬ v 278 ∨ v 95 := h.g7.c2372
theorem i2373 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 139 := h.g7.c2373
theorem i2375 (v : Nat → Prop) (h : Inputs v) : ¬ v 279 ∨ v 103 := h.g7.c2375
theorem i2376 (v : Nat → Prop) (h : Inputs v) : v 31 ∨ v 275 ∨ v 276 ∨ v 277 ∨ v 278 ∨ v 279 := h.g7.c2376
theorem i2377 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 131 := h.g7.c2377
theorem i2379 (v : Nat → Prop) (h : Inputs v) : ¬ v 280 ∨ v 72 := h.g7.c2379
theorem i2380 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ v 133 := h.g8.c2380
theorem i2381 (v : Nat → Prop) (h : Inputs v) : ¬ v 281 ∨ ¬ v 173 := h.g8.c2381
theorem i2385 (v : Nat → Prop) (h : Inputs v) : ¬ v 282 ∨ v 88 := h.g8.c2385
theorem i2387 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ ¬ v 177 := h.g8.c2387
theorem i2388 (v : Nat → Prop) (h : Inputs v) : ¬ v 283 ∨ v 96 := h.g8.c2388
theorem i2391 (v : Nat → Prop) (h : Inputs v) : ¬ v 284 ∨ v 104 := h.g8.c2391
theorem i2392 (v : Nat → Prop) (h : Inputs v) : v 32 ∨ v 280 ∨ v 281 ∨ v 282 ∨ v 283 ∨ v 284 := h.g8.c2392
theorem i2393 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 143 ∨ ¬ v 145 := h.g8.c2393
theorem i2394 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 143 ∨ ¬ v 147 := h.g8.c2394
theorem i2395 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 143 ∨ ¬ v 149 := h.g8.c2395
theorem i2396 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 145 ∨ ¬ v 147 := h.g8.c2396
theorem i2397 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 145 ∨ ¬ v 149 := h.g8.c2397
theorem i2398 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 147 ∨ ¬ v 149 := h.g8.c2398
theorem i2400 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 145 ∨ ¬ v 149 := h.g8.c2400
theorem i2401 (v : Nat → Prop) (h : Inputs v) : ¬ v 143 ∨ ¬ v 147 ∨ ¬ v 149 := h.g8.c2401
theorem i2403 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ v 141 := h.g8.c2403
theorem i2404 (v : Nat → Prop) (h : Inputs v) : ¬ v 285 ∨ ¬ v 105 := h.g8.c2404
theorem i2406 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 143 := h.g8.c2406
theorem i2407 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ ¬ v 106 := h.g8.c2407
theorem i2408 (v : Nat → Prop) (h : Inputs v) : ¬ v 286 ∨ v 73 := h.g8.c2408
theorem i2409 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 145 := h.g8.c2409
theorem i2411 (v : Nat → Prop) (h : Inputs v) : ¬ v 287 ∨ v 81 := h.g8.c2411
theorem i2412 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 147 := h.g8.c2412
theorem i2414 (v : Nat → Prop) (h : Inputs v) : ¬ v 288 ∨ v 89 := h.g8.c2414
theorem i2415 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 149 := h.g8.c2415
theorem i2417 (v : Nat → Prop) (h : Inputs v) : ¬ v 289 ∨ v 97 := h.g8.c2417
theorem i2418 (v : Nat → Prop) (h : Inputs v) : v 33 ∨ v 285 ∨ v 286 ∨ v 287 ∨ v 288 ∨ v 289 := h.g8.c2418
theorem i2419 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ v 141 := h.g8.c2419
theorem i2420 (v : Nat → Prop) (h : Inputs v) : ¬ v 290 ∨ ¬ v 111 := h.g8.c2420
theorem i2422 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 143 := h.g8.c2422
theorem i2423 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ ¬ v 113 := h.g8.c2423
theorem i2424 (v : Nat → Prop) (h : Inputs v) : ¬ v 291 ∨ v 74 := h.g8.c2424
theorem i2425 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 145 := h.g8.c2425
theorem i2427 (v : Nat → Prop) (h : Inputs v) : ¬ v 292 ∨ v 82 := h.g8.c2427
theorem i2428 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 147 := h.g8.c2428
theorem i2429 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ ¬ v 117 := h.g8.c2429
theorem i2430 (v : Nat → Prop) (h : Inputs v) : ¬ v 293 ∨ v 90 := h.g8.c2430
theorem i2431 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 149 := h.g8.c2431
theorem i2433 (v : Nat → Prop) (h : Inputs v) : ¬ v 294 ∨ v 98 := h.g8.c2433
theorem i2434 (v : Nat → Prop) (h : Inputs v) : v 34 ∨ v 290 ∨ v 291 ∨ v 292 ∨ v 293 ∨ v 294 := h.g8.c2434
theorem i2435 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ v 141 := h.g8.c2435
theorem i2436 (v : Nat → Prop) (h : Inputs v) : ¬ v 295 ∨ ¬ v 121 := h.g8.c2436
theorem i2438 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 143 := h.g8.c2438
theorem i2439 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ ¬ v 123 := h.g8.c2439
theorem i2440 (v : Nat → Prop) (h : Inputs v) : ¬ v 296 ∨ v 75 := h.g8.c2440
theorem i2441 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 145 := h.g8.c2441
theorem i2442 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ ¬ v 125 := h.g8.c2442
theorem i2443 (v : Nat → Prop) (h : Inputs v) : ¬ v 297 ∨ v 83 := h.g8.c2443
theorem i2444 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 147 := h.g8.c2444
theorem i2445 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ ¬ v 127 := h.g8.c2445
theorem i2446 (v : Nat → Prop) (h : Inputs v) : ¬ v 298 ∨ v 91 := h.g8.c2446
theorem i2447 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 149 := h.g8.c2447
theorem i2448 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ ¬ v 129 := h.g8.c2448
theorem i2449 (v : Nat → Prop) (h : Inputs v) : ¬ v 299 ∨ v 99 := h.g8.c2449
theorem i2450 (v : Nat → Prop) (h : Inputs v) : v 35 ∨ v 295 ∨ v 296 ∨ v 297 ∨ v 298 ∨ v 299 := h.g8.c2450
theorem i2451 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 141 := h.g8.c2451
theorem i2452 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ ¬ v 131 := h.g8.c2452
theorem i2453 (v : Nat → Prop) (h : Inputs v) : ¬ v 300 ∨ v 68 := h.g8.c2453
theorem i2454 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 143 := h.g8.c2454
theorem i2455 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ ¬ v 133 := h.g8.c2455
theorem i2456 (v : Nat → Prop) (h : Inputs v) : ¬ v 301 ∨ v 76 := h.g8.c2456
theorem i2457 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 145 := h.g8.c2457
theorem i2458 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ ¬ v 135 := h.g8.c2458
theorem i2459 (v : Nat → Prop) (h : Inputs v) : ¬ v 302 ∨ v 84 := h.g8.c2459
theorem i2460 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 147 := h.g8.c2460
theorem i2461 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ ¬ v 137 := h.g8.c2461
theorem i2462 (v : Nat → Prop) (h : Inputs v) : ¬ v 303 ∨ v 92 := h.g8.c2462
theorem i2463 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 149 := h.g8.c2463
theorem i2464 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ ¬ v 139 := h.g8.c2464
theorem i2465 (v : Nat → Prop) (h : Inputs v) : ¬ v 304 ∨ v 100 := h.g8.c2465
theorem i2466 (v : Nat → Prop) (h : Inputs v) : v 36 ∨ v 300 ∨ v 301 ∨ v 302 ∨ v 303 ∨ v 304 := h.g8.c2466
theorem i2467 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 141 := h.g8.c2467
theorem i2468 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ ¬ v 151 := h.g8.c2468
theorem i2469 (v : Nat → Prop) (h : Inputs v) : ¬ v 305 ∨ v 70 := h.g8.c2469
theorem i2470 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 143 := h.g8.c2470
theorem i2471 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ ¬ v 153 := h.g8.c2471
theorem i2472 (v : Nat → Prop) (h : Inputs v) : ¬ v 306 ∨ v 78 := h.g8.c2472
theorem i2473 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 145 := h.g8.c2473
theorem i2474 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ ¬ v 155 := h.g8.c2474
theorem i2475 (v : Nat → Prop) (h : Inputs v) : ¬ v 307 ∨ v 86 := h.g8.c2475
theorem i2476 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 147 := h.g9.c2476
theorem i2477 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ ¬ v 157 := h.g9.c2477
theorem i2478 (v : Nat → Prop) (h : Inputs v) : ¬ v 308 ∨ v 94 := h.g9.c2478
theorem i2479 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 149 := h.g9.c2479
theorem i2480 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ ¬ v 159 := h.g9.c2480
theorem i2481 (v : Nat → Prop) (h : Inputs v) : ¬ v 309 ∨ v 102 := h.g9.c2481
theorem i2482 (v : Nat → Prop) (h : Inputs v) : v 38 ∨ v 305 ∨ v 306 ∨ v 307 ∨ v 308 ∨ v 309 := h.g9.c2482
theorem i2483 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 141 := h.g9.c2483
theorem i2484 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ ¬ v 161 := h.g9.c2484
theorem i2485 (v : Nat → Prop) (h : Inputs v) : ¬ v 310 ∨ v 71 := h.g9.c2485
theorem i2486 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ v 143 := h.g9.c2486
theorem i2487 (v : Nat → Prop) (h : Inputs v) : ¬ v 311 ∨ ¬ v 163 := h.g9.c2487
theorem i2489 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 145 := h.g9.c2489
theorem i2491 (v : Nat → Prop) (h : Inputs v) : ¬ v 312 ∨ v 87 := h.g9.c2491
theorem i2492 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 147 := h.g9.c2492
theorem i2494 (v : Nat → Prop) (h : Inputs v) : ¬ v 313 ∨ v 95 := h.g9.c2494
theorem i2495 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 149 := h.g9.c2495
theorem i2497 (v : Nat → Prop) (h : Inputs v) : ¬ v 314 ∨ v 103 := h.g9.c2497
theorem i2498 (v : Nat → Prop) (h : Inputs v) : v 39 ∨ v 310 ∨ v 311 ∨ v 312 ∨ v 313 ∨ v 314 := h.g9.c2498
theorem i2499 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 141 := h.g9.c2499
theorem i2500 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ ¬ v 171 := h.g9.c2500
theorem i2501 (v : Nat → Prop) (h : Inputs v) : ¬ v 315 ∨ v 72 := h.g9.c2501
theorem i2502 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 143 := h.g9.c2502
theorem i2503 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ ¬ v 173 := h.g9.c2503
theorem i2504 (v : Nat → Prop) (h : Inputs v) : ¬ v 316 ∨ v 80 := h.g9.c2504
theorem i2505 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 145 := h.g9.c2505
theorem i2506 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ ¬ v 175 := h.g9.c2506
theorem i2507 (v : Nat → Prop) (h : Inputs v) : ¬ v 317 ∨ v 88 := h.g9.c2507
theorem i2508 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 147 := h.g9.c2508
theorem i2509 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ ¬ v 177 := h.g9.c2509
theorem i2510 (v : Nat → Prop) (h : Inputs v) : ¬ v 318 ∨ v 96 := h.g9.c2510
theorem i2511 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 149 := h.g9.c2511
theorem i2512 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ ¬ v 179 := h.g9.c2512
theorem i2513 (v : Nat → Prop) (h : Inputs v) : ¬ v 319 ∨ v 104 := h.g9.c2513
theorem i2514 (v : Nat → Prop) (h : Inputs v) : v 40 ∨ v 315 ∨ v 316 ∨ v 317 ∨ v 318 ∨ v 319 := h.g9.c2514
theorem i2515 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 155 := h.g9.c2515
theorem i2516 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 153 ∨ ¬ v 157 := h.g9.c2516
theorem i2518 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 155 ∨ ¬ v 157 := h.g9.c2518
theorem i2520 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 157 ∨ ¬ v 159 := h.g9.c2520
theorem i2521 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 155 ∨ ¬ v 157 := h.g9.c2521
theorem i2522 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 155 ∨ ¬ v 159 := h.g9.c2522
theorem i2523 (v : Nat → Prop) (h : Inputs v) : ¬ v 153 ∨ ¬ v 157 ∨ ¬ v 159 := h.g9.c2523
theorem i2525 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ v 151 := h.g9.c2525
theorem i2526 (v : Nat → Prop) (h : Inputs v) : ¬ v 320 ∨ ¬ v 105 := h.g9.c2526
theorem i2528 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 153 := h.g9.c2528
theorem i2529 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ ¬ v 106 := h.g9.c2529
theorem i2530 (v : Nat → Prop) (h : Inputs v) : ¬ v 321 ∨ v 73 := h.g9.c2530
theorem i2531 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 155 := h.g9.c2531
theorem i2533 (v : Nat → Prop) (h : Inputs v) : ¬ v 322 ∨ v 81 := h.g9.c2533
theorem i2534 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 157 := h.g9.c2534
theorem i2536 (v : Nat → Prop) (h : Inputs v) : ¬ v 323 ∨ v 89 := h.g9.c2536
theorem i2537 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 159 := h.g9.c2537
theorem i2539 (v : Nat → Prop) (h : Inputs v) : ¬ v 324 ∨ v 97 := h.g9.c2539
theorem i2540 (v : Nat → Prop) (h : Inputs v) : v 41 ∨ v 320 ∨ v 321 ∨ v 322 ∨ v 323 ∨ v 324 := h.g9.c2540
theorem i2541 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ v 151 := h.g9.c2541
theorem i2542 (v : Nat → Prop) (h : Inputs v) : ¬ v 325 ∨ ¬ v 111 := h.g9.c2542
theorem i2544 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 153 := h.g9.c2544
theorem i2545 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ ¬ v 113 := h.g9.c2545
theorem i2546 (v : Nat → Prop) (h : Inputs v) : ¬ v 326 ∨ v 74 := h.g9.c2546
theorem i2547 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 155 := h.g9.c2547
theorem i2548 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ ¬ v 115 := h.g9.c2548
theorem i2549 (v : Nat → Prop) (h : Inputs v) : ¬ v 327 ∨ v 82 := h.g9.c2549
theorem i2550 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 157 := h.g9.c2550
theorem i2552 (v : Nat → Prop) (h : Inputs v) : ¬ v 328 ∨ v 90 := h.g9.c2552
theorem i2553 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 159 := h.g9.c2553
theorem i2555 (v : Nat → Prop) (h : Inputs v) : ¬ v 329 ∨ v 98 := h.g9.c2555
theorem i2556 (v : Nat → Prop) (h : Inputs v) : v 42 ∨ v 325 ∨ v 326 ∨ v 327 ∨ v 328 ∨ v 329 := h.g9.c2556
theorem i2557 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ v 151 := h.g9.c2557
theorem i2558 (v : Nat → Prop) (h : Inputs v) : ¬ v 330 ∨ ¬ v 121 := h.g9.c2558
theorem i2560 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 153 := h.g9.c2560
theorem i2561 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ ¬ v 123 := h.g9.c2561
theorem i2562 (v : Nat → Prop) (h : Inputs v) : ¬ v 331 ∨ v 75 := h.g9.c2562
theorem i2563 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 155 := h.g9.c2563
theorem i2564 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ ¬ v 125 := h.g9.c2564
theorem i2565 (v : Nat → Prop) (h : Inputs v) : ¬ v 332 ∨ v 83 := h.g9.c2565
theorem i2568 (v : Nat → Prop) (h : Inputs v) : ¬ v 333 ∨ v 91 := h.g9.c2568
theorem i2569 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 159 := h.g9.c2569
theorem i2571 (v : Nat → Prop) (h : Inputs v) : ¬ v 334 ∨ v 99 := h.g9.c2571
theorem i2572 (v : Nat → Prop) (h : Inputs v) : v 43 ∨ v 330 ∨ v 331 ∨ v 332 ∨ v 333 ∨ v 334 := h.g9.c2572
theorem i2573 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ v 151 := h.g9.c2573
theorem i2574 (v : Nat → Prop) (h : Inputs v) : ¬ v 335 ∨ ¬ v 131 := h.g10.c2574
theorem i2576 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 153 := h.g10.c2576
theorem i2577 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ ¬ v 133 := h.g10.c2577
theorem i2578 (v : Nat → Prop) (h : Inputs v) : ¬ v 336 ∨ v 76 := h.g10.c2578
theorem i2581 (v : Nat → Prop) (h : Inputs v) : ¬ v 337 ∨ v 84 := h.g10.c2581
theorem i2582 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 157 := h.g10.c2582
theorem i2584 (v : Nat → Prop) (h : Inputs v) : ¬ v 338 ∨ v 92 := h.g10.c2584
theorem i2585 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 159 := h.g10.c2585
theorem i2587 (v : Nat → Prop) (h : Inputs v) : ¬ v 339 ∨ v 100 := h.g10.c2587
theorem i2588 (v : Nat → Prop) (h : Inputs v) : v 44 ∨ v 335 ∨ v 336 ∨ v 337 ∨ v 338 ∨ v 339 := h.g10.c2588
theorem i2589 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ v 151 := h.g10.c2589
theorem i2590 (v : Nat → Prop) (h : Inputs v) : ¬ v 340 ∨ ¬ v 141 := h.g10.c2590
theorem i2592 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 153 := h.g10.c2592
theorem i2593 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ ¬ v 143 := h.g10.c2593
theorem i2594 (v : Nat → Prop) (h : Inputs v) : ¬ v 341 ∨ v 77 := h.g10.c2594
theorem i2595 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 155 := h.g10.c2595
theorem i2596 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ ¬ v 145 := h.g10.c2596
theorem i2597 (v : Nat → Prop) (h : Inputs v) : ¬ v 342 ∨ v 85 := h.g10.c2597
theorem i2598 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 157 := h.g10.c2598
theorem i2599 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ ¬ v 147 := h.g10.c2599
theorem i2600 (v : Nat → Prop) (h : Inputs v) : ¬ v 343 ∨ v 93 := h.g10.c2600
theorem i2601 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 159 := h.g10.c2601
theorem i2602 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ ¬ v 149 := h.g10.c2602
theorem i2603 (v : Nat → Prop) (h : Inputs v) : ¬ v 344 ∨ v 101 := h.g10.c2603
theorem i2604 (v : Nat → Prop) (h : Inputs v) : v 45 ∨ v 340 ∨ v 341 ∨ v 342 ∨ v 343 ∨ v 344 := h.g10.c2604
theorem i2605 (v : Nat → Prop) (h : Inputs v) : ¬ v 345 ∨ v 151 := h.g10.c2605
theorem i2609 (v : Nat → Prop) (h : Inputs v) : ¬ v 346 ∨ ¬ v 163 := h.g10.c2609
theorem i2611 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 155 := h.g10.c2611
theorem i2612 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ ¬ v 165 := h.g10.c2612
theorem i2613 (v : Nat → Prop) (h : Inputs v) : ¬ v 347 ∨ v 87 := h.g10.c2613
theorem i2614 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 157 := h.g10.c2614
theorem i2615 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ ¬ v 167 := h.g10.c2615
theorem i2616 (v : Nat → Prop) (h : Inputs v) : ¬ v 348 ∨ v 95 := h.g10.c2616
theorem i2617 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 159 := h.g10.c2617
theorem i2619 (v : Nat → Prop) (h : Inputs v) : ¬ v 349 ∨ v 103 := h.g10.c2619
theorem i2620 (v : Nat → Prop) (h : Inputs v) : v 47 ∨ v 345 ∨ v 346 ∨ v 347 ∨ v 348 ∨ v 349 := h.g10.c2620
theorem i2621 (v : Nat → Prop) (h : Inputs v) : ¬ v 350 ∨ v 151 := h.g10.c2621
theorem i2624 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ v 153 := h.g10.c2624
theorem i2625 (v : Nat → Prop) (h : Inputs v) : ¬ v 351 ∨ ¬ v 173 := h.g10.c2625
theorem i2627 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 155 := h.g10.c2627
theorem i2628 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ ¬ v 175 := h.g10.c2628
theorem i2629 (v : Nat → Prop) (h : Inputs v) : ¬ v 352 ∨ v 88 := h.g10.c2629
theorem i2631 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ ¬ v 177 := h.g10.c2631
theorem i2632 (v : Nat → Prop) (h : Inputs v) : ¬ v 353 ∨ v 96 := h.g10.c2632
theorem i2633 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 159 := h.g10.c2633
theorem i2634 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ ¬ v 179 := h.g10.c2634
theorem i2635 (v : Nat → Prop) (h : Inputs v) : ¬ v 354 ∨ v 104 := h.g10.c2635
theorem i2636 (v : Nat → Prop) (h : Inputs v) : v 48 ∨ v 350 ∨ v 351 ∨ v 352 ∨ v 353 ∨ v 354 := h.g10.c2636
theorem i2643 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 167 := h.g10.c2643
theorem i2644 (v : Nat → Prop) (h : Inputs v) : ¬ v 163 ∨ ¬ v 165 ∨ ¬ v 169 := h.g10.c2644
theorem i2647 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ v 161 := h.g10.c2647
theorem i2648 (v : Nat → Prop) (h : Inputs v) : ¬ v 355 ∨ ¬ v 105 := h.g10.c2648
theorem i2650 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 163 := h.g10.c2650
theorem i2651 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ ¬ v 106 := h.g10.c2651
theorem i2652 (v : Nat → Prop) (h : Inputs v) : ¬ v 356 ∨ v 73 := h.g10.c2652
theorem i2653 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 165 := h.g10.c2653
theorem i2655 (v : Nat → Prop) (h : Inputs v) : ¬ v 357 ∨ v 81 := h.g10.c2655
theorem i2656 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 167 := h.g10.c2656
theorem i2658 (v : Nat → Prop) (h : Inputs v) : ¬ v 358 ∨ v 89 := h.g10.c2658
theorem i2659 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 169 := h.g10.c2659
theorem i2661 (v : Nat → Prop) (h : Inputs v) : ¬ v 359 ∨ v 97 := h.g10.c2661
theorem i2662 (v : Nat → Prop) (h : Inputs v) : v 49 ∨ v 355 ∨ v 356 ∨ v 357 ∨ v 358 ∨ v 359 := h.g10.c2662
theorem i2663 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ v 161 := h.g10.c2663
theorem i2664 (v : Nat → Prop) (h : Inputs v) : ¬ v 360 ∨ ¬ v 111 := h.g10.c2664
theorem i2666 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 163 := h.g10.c2666
theorem i2667 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ ¬ v 113 := h.g10.c2667
theorem i2668 (v : Nat → Prop) (h : Inputs v) : ¬ v 361 ∨ v 74 := h.g10.c2668
theorem i2669 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 165 := h.g10.c2669
theorem i2671 (v : Nat → Prop) (h : Inputs v) : ¬ v 362 ∨ v 82 := h.g10.c2671
theorem i2672 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 167 := h.g10.c2672
theorem i2674 (v : Nat → Prop) (h : Inputs v) : ¬ v 363 ∨ v 90 := h.g10.c2674
theorem i2677 (v : Nat → Prop) (h : Inputs v) : ¬ v 364 ∨ v 98 := h.g10.c2677
theorem i2678 (v : Nat → Prop) (h : Inputs v) : v 50 ∨ v 360 ∨ v 361 ∨ v 362 ∨ v 363 ∨ v 364 := h.g10.c2678
theorem i2679 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ v 161 := h.g10.c2679
theorem i2680 (v : Nat → Prop) (h : Inputs v) : ¬ v 365 ∨ ¬ v 121 := h.g10.c2680
theorem i2682 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 163 := h.g10.c2682
theorem i2683 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ ¬ v 123 := h.g10.c2683
theorem i2684 (v : Nat → Prop) (h : Inputs v) : ¬ v 366 ∨ v 75 := h.g10.c2684
theorem i2685 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 165 := h.g10.c2685
theorem i2687 (v : Nat → Prop) (h : Inputs v) : ¬ v 367 ∨ v 83 := h.g10.c2687
theorem i2688 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 167 := h.g11.c2688
theorem i2690 (v : Nat → Prop) (h : Inputs v) : ¬ v 368 ∨ v 91 := h.g11.c2690
theorem i2693 (v : Nat → Prop) (h : Inputs v) : ¬ v 369 ∨ v 99 := h.g11.c2693
theorem i2694 (v : Nat → Prop) (h : Inputs v) : v 51 ∨ v 365 ∨ v 366 ∨ v 367 ∨ v 368 ∨ v 369 := h.g11.c2694
theorem i2695 (v : Nat → Prop) (h : Inputs v) : ¬ v 370 ∨ v 161 := h.g11.c2695
theorem i2698 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 163 := h.g11.c2698
theorem i2699 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ ¬ v 133 := h.g11.c2699
theorem i2700 (v : Nat → Prop) (h : Inputs v) : ¬ v 371 ∨ v 76 := h.g11.c2700
theorem i2701 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 165 := h.g11.c2701
theorem i2703 (v : Nat → Prop) (h : Inputs v) : ¬ v 372 ∨ v 84 := h.g11.c2703
theorem i2704 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 167 := h.g11.c2704
theorem i2706 (v : Nat → Prop) (h : Inputs v) : ¬ v 373 ∨ v 92 := h.g11.c2706
theorem i2709 (v : Nat → Prop) (h : Inputs v) : ¬ v 374 ∨ v 100 := h.g11.c2709
theorem i2710 (v : Nat → Prop) (h : Inputs v) : v 52 ∨ v 370 ∨ v 371 ∨ v 372 ∨ v 373 ∨ v 374 := h.g11.c2710
theorem i2711 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ v 161 := h.g11.c2711
theorem i2712 (v : Nat → Prop) (h : Inputs v) : ¬ v 375 ∨ ¬ v 141 := h.g11.c2712
theorem i2714 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 163 := h.g11.c2714
theorem i2715 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ ¬ v 143 := h.g11.c2715
theorem i2716 (v : Nat → Prop) (h : Inputs v) : ¬ v 376 ∨ v 77 := h.g11.c2716
theorem i2717 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 165 := h.g11.c2717
theorem i2718 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ ¬ v 145 := h.g11.c2718
theorem i2719 (v : Nat → Prop) (h : Inputs v) : ¬ v 377 ∨ v 85 := h.g11.c2719
theorem i2720 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 167 := h.g11.c2720
theorem i2722 (v : Nat → Prop) (h : Inputs v) : ¬ v 378 ∨ v 93 := h.g11.c2722
theorem i2724 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ ¬ v 149 := h.g11.c2724
theorem i2725 (v : Nat → Prop) (h : Inputs v) : ¬ v 379 ∨ v 101 := h.g11.c2725
theorem i2726 (v : Nat → Prop) (h : Inputs v) : v 53 ∨ v 375 ∨ v 376 ∨ v 377 ∨ v 378 ∨ v 379 := h.g11.c2726
theorem i2727 (v : Nat → Prop) (h : Inputs v) : ¬ v 380 ∨ v 161 := h.g11.c2727
theorem i2730 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ v 163 := h.g11.c2730
theorem i2731 (v : Nat → Prop) (h : Inputs v) : ¬ v 381 ∨ ¬ v 153 := h.g11.c2731
theorem i2733 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 165 := h.g11.c2733
theorem i2734 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ ¬ v 155 := h.g11.c2734
theorem i2735 (v : Nat → Prop) (h : Inputs v) : ¬ v 382 ∨ v 86 := h.g11.c2735
theorem i2736 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ v 167 := h.g11.c2736
theorem i2737 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ ¬ v 157 := h.g11.c2737
theorem i2738 (v : Nat → Prop) (h : Inputs v) : ¬ v 383 ∨ v 94 := h.g11.c2738
theorem i2740 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ ¬ v 159 := h.g11.c2740
theorem i2741 (v : Nat → Prop) (h : Inputs v) : ¬ v 384 ∨ v 102 := h.g11.c2741
theorem i2742 (v : Nat → Prop) (h : Inputs v) : v 54 ∨ v 380 ∨ v 381 ∨ v 382 ∨ v 383 ∨ v 384 := h.g11.c2742
theorem i2743 (v : Nat → Prop) (h : Inputs v) : ¬ v 385 ∨ v 161 := h.g11.c2743
theorem i2746 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ v 163 := h.g11.c2746
theorem i2747 (v : Nat → Prop) (h : Inputs v) : ¬ v 386 ∨ ¬ v 173 := h.g11.c2747
theorem i2749 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 165 := h.g11.c2749
theorem i2750 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ ¬ v 175 := h.g11.c2750
theorem i2751 (v : Nat → Prop) (h : Inputs v) : ¬ v 387 ∨ v 88 := h.g11.c2751
theorem i2752 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ v 167 := h.g11.c2752
theorem i2753 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ ¬ v 177 := h.g11.c2753
theorem i2754 (v : Nat → Prop) (h : Inputs v) : ¬ v 388 ∨ v 96 := h.g11.c2754
theorem i2757 (v : Nat → Prop) (h : Inputs v) : ¬ v 389 ∨ v 104 := h.g11.c2757
theorem i2758 (v : Nat → Prop) (h : Inputs v) : v 56 ∨ v 385 ∨ v 386 ∨ v 387 ∨ v 388 ∨ v 389 := h.g11.c2758
theorem i2759 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 173 ∨ ¬ v 175 := h.g11.c2759
theorem i2760 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 173 ∨ ¬ v 177 := h.g11.c2760
theorem i2761 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 173 ∨ ¬ v 179 := h.g11.c2761
theorem i2762 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 175 ∨ ¬ v 177 := h.g11.c2762
theorem i2763 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 175 ∨ ¬ v 179 := h.g11.c2763
theorem i2764 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ ¬ v 177 ∨ ¬ v 179 := h.g11.c2764
theorem i2765 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 175 ∨ ¬ v 177 := h.g11.c2765
theorem i2766 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 175 ∨ ¬ v 179 := h.g11.c2766
theorem i2767 (v : Nat → Prop) (h : Inputs v) : ¬ v 173 ∨ ¬ v 177 ∨ ¬ v 179 := h.g11.c2767
theorem i2768 (v : Nat → Prop) (h : Inputs v) : ¬ v 175 ∨ ¬ v 177 ∨ ¬ v 179 := h.g11.c2768
theorem i2769 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ v 171 := h.g11.c2769
theorem i2770 (v : Nat → Prop) (h : Inputs v) : ¬ v 390 ∨ ¬ v 105 := h.g11.c2770
theorem i2772 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ v 173 := h.g11.c2772
theorem i2773 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ ¬ v 106 := h.g11.c2773
theorem i2774 (v : Nat → Prop) (h : Inputs v) : ¬ v 391 ∨ v 73 := h.g11.c2774
theorem i2775 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 175 := h.g11.c2775
theorem i2777 (v : Nat → Prop) (h : Inputs v) : ¬ v 392 ∨ v 81 := h.g11.c2777
theorem i2778 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 177 := h.g11.c2778
theorem i2780 (v : Nat → Prop) (h : Inputs v) : ¬ v 393 ∨ v 89 := h.g11.c2780
theorem i2781 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 179 := h.g11.c2781
theorem i2783 (v : Nat → Prop) (h : Inputs v) : ¬ v 394 ∨ v 97 := h.g11.c2783
theorem i2784 (v : Nat → Prop) (h : Inputs v) : v 57 ∨ v 390 ∨ v 391 ∨ v 392 ∨ v 393 ∨ v 394 := h.g11.c2784
theorem i2785 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ v 171 := h.g11.c2785
theorem i2786 (v : Nat → Prop) (h : Inputs v) : ¬ v 395 ∨ ¬ v 111 := h.g11.c2786
theorem i2788 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 173 := h.g11.c2788
theorem i2789 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ ¬ v 113 := h.g11.c2789
theorem i2790 (v : Nat → Prop) (h : Inputs v) : ¬ v 396 ∨ v 74 := h.g11.c2790
theorem i2791 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 175 := h.g11.c2791
theorem i2792 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ ¬ v 115 := h.g11.c2792
theorem i2793 (v : Nat → Prop) (h : Inputs v) : ¬ v 397 ∨ v 82 := h.g11.c2793
theorem i2794 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 177 := h.g12.c2794
theorem i2795 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ ¬ v 117 := h.g12.c2795
theorem i2796 (v : Nat → Prop) (h : Inputs v) : ¬ v 398 ∨ v 90 := h.g12.c2796
theorem i2797 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 179 := h.g12.c2797
theorem i2798 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ ¬ v 119 := h.g12.c2798
theorem i2799 (v : Nat → Prop) (h : Inputs v) : ¬ v 399 ∨ v 98 := h.g12.c2799
theorem i2800 (v : Nat → Prop) (h : Inputs v) : v 58 ∨ v 395 ∨ v 396 ∨ v 397 ∨ v 398 ∨ v 399 := h.g12.c2800
theorem i2801 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ v 171 := h.g12.c2801
theorem i2802 (v : Nat → Prop) (h : Inputs v) : ¬ v 400 ∨ ¬ v 121 := h.g12.c2802
theorem i2804 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 173 := h.g12.c2804
theorem i2805 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ ¬ v 123 := h.g12.c2805
theorem i2806 (v : Nat → Prop) (h : Inputs v) : ¬ v 401 ∨ v 75 := h.g12.c2806
theorem i2807 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 175 := h.g12.c2807
theorem i2808 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ ¬ v 125 := h.g12.c2808
theorem i2809 (v : Nat → Prop) (h : Inputs v) : ¬ v 402 ∨ v 83 := h.g12.c2809
theorem i2810 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ v 177 := h.g12.c2810
theorem i2812 (v : Nat → Prop) (h : Inputs v) : ¬ v 403 ∨ v 91 := h.g12.c2812
theorem i2813 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ v 179 := h.g12.c2813
theorem i2814 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ ¬ v 129 := h.g12.c2814
theorem i2815 (v : Nat → Prop) (h : Inputs v) : ¬ v 404 ∨ v 99 := h.g12.c2815
theorem i2816 (v : Nat → Prop) (h : Inputs v) : v 59 ∨ v 400 ∨ v 401 ∨ v 402 ∨ v 403 ∨ v 404 := h.g12.c2816
theorem i2817 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ v 171 := h.g12.c2817
theorem i2818 (v : Nat → Prop) (h : Inputs v) : ¬ v 405 ∨ ¬ v 131 := h.g12.c2818
theorem i2820 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 173 := h.g12.c2820
theorem i2821 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ ¬ v 133 := h.g12.c2821
theorem i2822 (v : Nat → Prop) (h : Inputs v) : ¬ v 406 ∨ v 76 := h.g12.c2822
theorem i2823 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 175 := h.g12.c2823
theorem i2824 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ ¬ v 135 := h.g12.c2824
theorem i2825 (v : Nat → Prop) (h : Inputs v) : ¬ v 407 ∨ v 84 := h.g12.c2825
theorem i2826 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 177 := h.g12.c2826
theorem i2827 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ ¬ v 137 := h.g12.c2827
theorem i2828 (v : Nat → Prop) (h : Inputs v) : ¬ v 408 ∨ v 92 := h.g12.c2828
theorem i2829 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 179 := h.g12.c2829
theorem i2830 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ ¬ v 139 := h.g12.c2830
theorem i2831 (v : Nat → Prop) (h : Inputs v) : ¬ v 409 ∨ v 100 := h.g12.c2831
theorem i2832 (v : Nat → Prop) (h : Inputs v) : v 60 ∨ v 405 ∨ v 406 ∨ v 407 ∨ v 408 ∨ v 409 := h.g12.c2832
theorem i2833 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ v 171 := h.g12.c2833
theorem i2834 (v : Nat → Prop) (h : Inputs v) : ¬ v 410 ∨ ¬ v 141 := h.g12.c2834
theorem i2836 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 173 := h.g12.c2836
theorem i2837 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ ¬ v 143 := h.g12.c2837
theorem i2838 (v : Nat → Prop) (h : Inputs v) : ¬ v 411 ∨ v 77 := h.g12.c2838
theorem i2839 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 175 := h.g12.c2839
theorem i2840 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ ¬ v 145 := h.g12.c2840
theorem i2841 (v : Nat → Prop) (h : Inputs v) : ¬ v 412 ∨ v 85 := h.g12.c2841
theorem i2842 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 177 := h.g12.c2842
theorem i2843 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ ¬ v 147 := h.g12.c2843
theorem i2844 (v : Nat → Prop) (h : Inputs v) : ¬ v 413 ∨ v 93 := h.g12.c2844
theorem i2845 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 179 := h.g12.c2845
theorem i2846 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ ¬ v 149 := h.g12.c2846
theorem i2847 (v : Nat → Prop) (h : Inputs v) : ¬ v 414 ∨ v 101 := h.g12.c2847
theorem i2848 (v : Nat → Prop) (h : Inputs v) : v 61 ∨ v 410 ∨ v 411 ∨ v 412 ∨ v 413 ∨ v 414 := h.g12.c2848
theorem i2849 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ v 171 := h.g12.c2849
theorem i2850 (v : Nat → Prop) (h : Inputs v) : ¬ v 415 ∨ ¬ v 151 := h.g12.c2850
theorem i2852 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ v 173 := h.g12.c2852
theorem i2853 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ ¬ v 153 := h.g12.c2853
theorem i2854 (v : Nat → Prop) (h : Inputs v) : ¬ v 416 ∨ v 78 := h.g12.c2854
theorem i2855 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ v 175 := h.g12.c2855
theorem i2856 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ ¬ v 155 := h.g12.c2856
theorem i2857 (v : Nat → Prop) (h : Inputs v) : ¬ v 417 ∨ v 86 := h.g12.c2857
theorem i2858 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 177 := h.g12.c2858
theorem i2859 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ ¬ v 157 := h.g12.c2859
theorem i2860 (v : Nat → Prop) (h : Inputs v) : ¬ v 418 ∨ v 94 := h.g12.c2860
theorem i2861 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 179 := h.g12.c2861
theorem i2863 (v : Nat → Prop) (h : Inputs v) : ¬ v 419 ∨ v 102 := h.g12.c2863
theorem i2864 (v : Nat → Prop) (h : Inputs v) : v 62 ∨ v 415 ∨ v 416 ∨ v 417 ∨ v 418 ∨ v 419 := h.g12.c2864
theorem i2865 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ v 171 := h.g12.c2865
theorem i2866 (v : Nat → Prop) (h : Inputs v) : ¬ v 420 ∨ ¬ v 161 := h.g12.c2866
theorem i2868 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 173 := h.g12.c2868
theorem i2869 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ ¬ v 163 := h.g12.c2869
theorem i2870 (v : Nat → Prop) (h : Inputs v) : ¬ v 421 ∨ v 79 := h.g12.c2870
theorem i2871 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 175 := h.g12.c2871
theorem i2872 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ ¬ v 165 := h.g12.c2872
theorem i2873 (v : Nat → Prop) (h : Inputs v) : ¬ v 422 ∨ v 87 := h.g12.c2873
theorem i2874 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ v 177 := h.g12.c2874
theorem i2875 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ ¬ v 167 := h.g12.c2875
theorem i2876 (v : Nat → Prop) (h : Inputs v) : ¬ v 423 ∨ v 95 := h.g12.c2876
theorem i2877 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 179 := h.g12.c2877
theorem i2879 (v : Nat → Prop) (h : Inputs v) : ¬ v 424 ∨ v 103 := h.g12.c2879
theorem i2880 (v : Nat → Prop) (h : Inputs v) : v 63 ∨ v 420 ∨ v 421 ∨ v 422 ∨ v 423 ∨ v 424 := h.g12.c2880
theorem i2881 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ v 105 := h.g12.c2881
theorem i2883 (v : Nat → Prop) (h : Inputs v) : ¬ v 105 ∨ ¬ v 111 ∨ ¬ v 113 ∨ v 106 := h.g13.c2883
theorem i2884 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ v 111 := h.g13.c2884
theorem i2886 (v : Nat → Prop) (h : Inputs v) : ¬ v 111 ∨ ¬ v 121 ∨ ¬ v 123 ∨ v 113 := h.g13.c2886
theorem i2887 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ v 121 := h.g13.c2887
theorem i2888 (v : Nat → Prop) (h : Inputs v) : v 121 ∨ v 131 ∨ ¬ v 133 ∨ v 123 := h.g13.c2888
theorem i2889 (v : Nat → Prop) (h : Inputs v) : ¬ v 121 ∨ ¬ v 131 ∨ ¬ v 133 ∨ v 123 := h.g13.c2889
theorem i2890 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ v 131 := h.g13.c2890
theorem i2891 (v : Nat → Prop) (h : Inputs v) : v 131 ∨ v 141 ∨ ¬ v 143 ∨ v 133 := h.g13.c2891
theorem i2892 (v : Nat → Prop) (h : Inputs v) : ¬ v 131 ∨ ¬ v 141 ∨ ¬ v 143 ∨ v 133 := h.g13.c2892
theorem i2893 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ v 141 := h.g13.c2893
theorem i2894 (v : Nat → Prop) (h : Inputs v) : v 141 ∨ v 151 ∨ ¬ v 153 ∨ v 143 := h.g13.c2894
theorem i2895 (v : Nat → Prop) (h : Inputs v) : ¬ v 141 ∨ ¬ v 151 ∨ ¬ v 153 ∨ v 143 := h.g13.c2895
theorem i2896 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ v 151 := h.g13.c2896
theorem i2897 (v : Nat → Prop) (h : Inputs v) : v 151 ∨ v 161 ∨ ¬ v 163 ∨ v 153 := h.g13.c2897
theorem i2898 (v : Nat → Prop) (h : Inputs v) : ¬ v 151 ∨ ¬ v 161 ∨ ¬ v 163 ∨ v 153 := h.g13.c2898
theorem i2899 (v : Nat → Prop) (h : Inputs v) : ¬ v 171 ∨ v 161 := h.g13.c2899
theorem i2900 (v : Nat → Prop) (h : Inputs v) : v 161 ∨ v 171 ∨ ¬ v 173 ∨ v 163 := h.g13.c2900
theorem i2901 (v : Nat → Prop) (h : Inputs v) : ¬ v 161 ∨ ¬ v 171 ∨ ¬ v 173 ∨ v 163 := h.g13.c2901
end Cached8101.TC800Trace
