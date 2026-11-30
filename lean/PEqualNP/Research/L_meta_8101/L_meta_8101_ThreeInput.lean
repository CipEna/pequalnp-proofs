import PEqualNP.Defs

namespace Cached8101.ThreeBackup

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

theorem u12x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

theorem u12x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (False.elim (n11 rest))))))))))))))))))))))))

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

theorem u13x7 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p7 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

theorem u13x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (False.elim (n12 rest))))))))))))))))))))))))))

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

theorem u14x6 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p6 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u14x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) : p9 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (False.elim (n13 rest))))))))))))))))))))))))))))

theorem u15x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x3 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (False.elim (n14 rest))))))))))))))))))))))))))))))

theorem u15x15 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (n14 rest)))))))))))))))))))))))))))))

theorem u16x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x2 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x8 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : p8 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (False.elim (n15 rest))))))))))))))))))))))))))))))))

theorem u16x16 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (n15 rest)))))))))))))))))))))))))))))))

theorem u17x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u17x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (False.elim (n16 rest))))))))))))))))))))))))))))))))))

theorem u18x1 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (Or.elim rest (fun x => False.elim (n10 x)) (fun rest => (Or.elim rest (fun x => False.elim (n11 x)) (fun rest => (Or.elim rest (fun x => False.elim (n12 x)) (fun rest => (Or.elim rest (fun x => False.elim (n13 x)) (fun rest => (Or.elim rest (fun x => False.elim (n14 x)) (fun rest => (Or.elim rest (fun x => False.elim (n15 x)) (fun rest => (Or.elim rest (fun x => False.elim (n16 x)) (fun rest => (False.elim (n17 rest))))))))))))))))))))))))))))))))))))

theorem u18x18 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10 ∨ p11 ∨ p12 ∨ p13 ∨ p14 ∨ p15 ∨ p16 ∨ p17) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) (n11 : ¬ p11) (n12 : ¬ p12) (n13 : ¬ p13) (n14 : ¬ p14) (n15 : ¬ p15) (n16 : ¬ p16) (n17 : ¬ p17) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (Or.elim rest n8 (fun rest => (Or.elim rest n9 (fun rest => (Or.elim rest n10 (fun rest => (Or.elim rest n11 (fun rest => (Or.elim rest n12 (fun rest => (Or.elim rest n13 (fun rest => (Or.elim rest n14 (fun rest => (Or.elim rest n15 (fun rest => (Or.elim rest n16 (fun rest => (n17 rest)))))))))))))))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c12 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c14 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c15 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c17 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12
  c18 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 14
  c21 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 12 ∨ ¬ v 14
  c29 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18
  c31 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20
  c32 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 21
  c38 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 20
  c39 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 21
  c49 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24
  c52 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 27
  c53 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 28
  c57 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 28
  c70 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 31
  c71 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 32
  c73 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34
  c74 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 35
  c75 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32
  c77 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34
  c78 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 35
  c80 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34
  c81 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 35
  c91 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 37 ∨ ¬ v 38
  c92 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 37 ∨ ¬ v 39
  c94 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 37 ∨ ¬ v 41
  c95 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 37 ∨ ¬ v 42
  c96 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 38 ∨ ¬ v 39
  c98 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 38 ∨ ¬ v 41
  c99 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 42
  c101 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 39 ∨ ¬ v 41
  c102 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 39 ∨ ¬ v 42
  c105 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 41 ∨ ¬ v 42
  c112 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 44 ∨ ¬ v 45
  c113 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 44 ∨ ¬ v 46
  c115 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 44 ∨ ¬ v 48
  c116 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 44 ∨ ¬ v 49
  c117 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 45 ∨ ¬ v 46
  c119 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 45 ∨ ¬ v 48
  c120 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 45 ∨ ¬ v 49
  c122 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 46 ∨ ¬ v 48
  c123 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 46 ∨ ¬ v 49
  c126 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 48 ∨ ¬ v 49
  c133 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 51 ∨ ¬ v 52
  c134 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 51 ∨ ¬ v 53
  c136 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 51 ∨ ¬ v 55
  c137 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 51 ∨ ¬ v 56
  c138 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 52 ∨ ¬ v 53
  c140 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 52 ∨ ¬ v 55
  c141 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 52 ∨ ¬ v 56
  c143 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 53 ∨ ¬ v 55
  c144 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 53 ∨ ¬ v 56
  c150 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18
  c152 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20
  c153 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21
  c164 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20
  c165 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 21
  c170 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24
  c173 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27
  c174 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 28
  c183 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28
  c191 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31
  c192 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32
  c193 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 29 ∨ ¬ v 33
  c194 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34
  c195 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 35
  c201 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32
  c203 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 34
  c204 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 35
  c206 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34
  c207 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 35
  c208 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 33 ∨ ¬ v 34
  c212 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38
  c213 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 36 ∨ ¬ v 39
  c215 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 36 ∨ ¬ v 41
  c216 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 36 ∨ ¬ v 42
  c222 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 38 ∨ ¬ v 39
  c224 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 38 ∨ ¬ v 41
  c225 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 38 ∨ ¬ v 42

structure Input1 (v : Nat → Prop) : Prop where
  c227 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 39 ∨ ¬ v 41
  c228 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 39 ∨ ¬ v 42
  c231 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 41 ∨ ¬ v 42
  c233 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 43 ∨ ¬ v 45
  c234 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 43 ∨ ¬ v 46
  c235 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 43 ∨ ¬ v 47
  c236 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 43 ∨ ¬ v 48
  c237 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 43 ∨ ¬ v 49
  c243 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 45 ∨ ¬ v 46
  c245 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 45 ∨ ¬ v 48
  c246 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 45 ∨ ¬ v 49
  c248 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 46 ∨ ¬ v 48
  c249 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 46 ∨ ¬ v 49
  c250 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 47 ∨ ¬ v 48
  c251 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 47 ∨ ¬ v 49
  c252 : ¬ v 12 ∨ ¬ v 14 ∨ ¬ v 48 ∨ ¬ v 49
  c254 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 50 ∨ ¬ v 52
  c255 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 50 ∨ ¬ v 53
  c257 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 50 ∨ ¬ v 55
  c258 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 50 ∨ ¬ v 56
  c264 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 52 ∨ ¬ v 53
  c266 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 52 ∨ ¬ v 55
  c267 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 52 ∨ ¬ v 56
  c269 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 53 ∨ ¬ v 55
  c270 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 53 ∨ ¬ v 56
  c274 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 23
  c295 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30
  c297 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32
  c298 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 29 ∨ ¬ v 33
  c299 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 29 ∨ ¬ v 34
  c300 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 35
  c302 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32
  c304 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 30 ∨ ¬ v 34
  c305 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 30 ∨ ¬ v 35
  c310 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 32 ∨ ¬ v 33
  c311 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34
  c312 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35
  c313 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 33 ∨ ¬ v 34
  c314 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 33 ∨ ¬ v 35
  c316 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 36 ∨ ¬ v 37
  c318 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 36 ∨ ¬ v 39
  c323 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 37 ∨ ¬ v 39
  c325 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 37 ∨ ¬ v 41
  c326 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 37 ∨ ¬ v 42
  c331 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 39 ∨ ¬ v 40
  c335 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 40 ∨ ¬ v 42
  c337 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 43 ∨ ¬ v 44
  c339 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 43 ∨ ¬ v 46
  c341 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 43 ∨ ¬ v 48
  c342 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 43 ∨ ¬ v 49
  c344 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 44 ∨ ¬ v 46
  c346 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 44 ∨ ¬ v 48
  c347 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 44 ∨ ¬ v 49
  c352 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 46 ∨ ¬ v 47
  c353 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 46 ∨ ¬ v 48
  c354 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 46 ∨ ¬ v 49
  c355 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 47 ∨ ¬ v 48
  c356 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 47 ∨ ¬ v 49
  c358 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 50 ∨ ¬ v 51
  c360 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 50 ∨ ¬ v 53
  c361 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 50 ∨ ¬ v 54
  c362 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 50 ∨ ¬ v 55
  c363 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 50 ∨ ¬ v 56
  c365 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 51 ∨ ¬ v 53
  c367 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 51 ∨ ¬ v 55
  c368 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 51 ∨ ¬ v 56
  c373 : ¬ v 18 ∨ ¬ v 19 ∨ ¬ v 53 ∨ ¬ v 54
  c376 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 54 ∨ ¬ v 55
  c377 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 54 ∨ ¬ v 56
  c379 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 30
  c380 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 31
  c382 : ¬ v 22 ∨ ¬ v 26 ∨ ¬ v 29 ∨ ¬ v 33
  c383 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 34
  c384 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 35
  c385 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 31
  c388 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 34
  c389 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 35
  c391 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 31 ∨ ¬ v 33
  c392 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 34
  c393 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 35

structure Input2 (v : Nat → Prop) : Prop where
  c398 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 33 ∨ ¬ v 35
  c400 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 36 ∨ ¬ v 37
  c401 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 36 ∨ ¬ v 38
  c406 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 37 ∨ ¬ v 38
  c412 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 38 ∨ ¬ v 40
  c414 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 38 ∨ ¬ v 42
  c419 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 40 ∨ ¬ v 42
  c421 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 43 ∨ ¬ v 44
  c422 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 43 ∨ ¬ v 45
  c425 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 43 ∨ ¬ v 48
  c426 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 43 ∨ ¬ v 49
  c427 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 44 ∨ ¬ v 45
  c430 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 44 ∨ ¬ v 48
  c431 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 44 ∨ ¬ v 49
  c433 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 45 ∨ ¬ v 47
  c434 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 45 ∨ ¬ v 48
  c435 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 45 ∨ ¬ v 49
  c439 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 47 ∨ ¬ v 48
  c440 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 47 ∨ ¬ v 49
  c442 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 50 ∨ ¬ v 51
  c443 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 50 ∨ ¬ v 52
  c446 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 50 ∨ ¬ v 55
  c447 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 50 ∨ ¬ v 56
  c448 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 51 ∨ ¬ v 52
  c451 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 51 ∨ ¬ v 55
  c452 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 51 ∨ ¬ v 56
  c454 : ¬ v 24 ∨ ¬ v 26 ∨ ¬ v 52 ∨ ¬ v 54
  c456 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 52 ∨ ¬ v 56
  c460 : ¬ v 26 ∨ ¬ v 27 ∨ ¬ v 54 ∨ ¬ v 55
  c461 : ¬ v 26 ∨ ¬ v 28 ∨ ¬ v 54 ∨ ¬ v 56
  c463 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 36 ∨ ¬ v 37
  c465 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 36 ∨ ¬ v 39
  c466 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 36 ∨ ¬ v 40
  c467 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41
  c468 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 36 ∨ ¬ v 42
  c470 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 37 ∨ ¬ v 39
  c472 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 37 ∨ ¬ v 41
  c473 : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 37 ∨ ¬ v 42
  c474 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39
  c475 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 38 ∨ ¬ v 40
  c476 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 38 ∨ ¬ v 41
  c477 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 42
  c478 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 39 ∨ ¬ v 40
  c479 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 39 ∨ ¬ v 41
  c480 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 39 ∨ ¬ v 42
  c481 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 40 ∨ ¬ v 41
  c482 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 40 ∨ ¬ v 42
  c484 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 43 ∨ ¬ v 44
  c485 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 43 ∨ ¬ v 45
  c486 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 43 ∨ ¬ v 46
  c487 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 43 ∨ ¬ v 47
  c488 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 43 ∨ ¬ v 48
  c489 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 43 ∨ ¬ v 49
  c490 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 44 ∨ ¬ v 45
  c491 : ¬ v 30 ∨ ¬ v 32 ∨ ¬ v 44 ∨ ¬ v 46
  c493 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 44 ∨ ¬ v 48
  c494 : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 44 ∨ ¬ v 49
  c495 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 45 ∨ ¬ v 46
  c496 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 45 ∨ ¬ v 47
  c497 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 45 ∨ ¬ v 48
  c498 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 45 ∨ ¬ v 49
  c499 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 46 ∨ ¬ v 47
  c500 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 46 ∨ ¬ v 48
  c501 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 46 ∨ ¬ v 49
  c502 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 47 ∨ ¬ v 48
  c503 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 47 ∨ ¬ v 49
  c504 : ¬ v 34 ∨ ¬ v 35 ∨ ¬ v 48 ∨ ¬ v 49
  c505 : ¬ v 29 ∨ ¬ v 30 ∨ ¬ v 50 ∨ ¬ v 51
  c506 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 50 ∨ ¬ v 52
  c507 : ¬ v 29 ∨ ¬ v 32 ∨ ¬ v 50 ∨ ¬ v 53
  c508 : ¬ v 29 ∨ ¬ v 33 ∨ ¬ v 50 ∨ ¬ v 54
  c509 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 50 ∨ ¬ v 55
  c510 : ¬ v 29 ∨ ¬ v 35 ∨ ¬ v 50 ∨ ¬ v 56
  c511 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 51 ∨ ¬ v 52
  c514 : ¬ v 30 ∨ ¬ v 34 ∨ ¬ v 51 ∨ ¬ v 55
  c515 : ¬ v 30 ∨ ¬ v 35 ∨ ¬ v 51 ∨ ¬ v 56
  c516 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 52 ∨ ¬ v 53
  c517 : ¬ v 31 ∨ ¬ v 33 ∨ ¬ v 52 ∨ ¬ v 54
  c518 : ¬ v 31 ∨ ¬ v 34 ∨ ¬ v 52 ∨ ¬ v 55
  c519 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 52 ∨ ¬ v 56

structure Input3 (v : Nat → Prop) : Prop where
  c520 : ¬ v 32 ∨ ¬ v 33 ∨ ¬ v 53 ∨ ¬ v 54
  c521 : ¬ v 32 ∨ ¬ v 34 ∨ ¬ v 53 ∨ ¬ v 55
  c522 : ¬ v 32 ∨ ¬ v 35 ∨ ¬ v 53 ∨ ¬ v 56
  c523 : ¬ v 33 ∨ ¬ v 34 ∨ ¬ v 54 ∨ ¬ v 55
  c524 : ¬ v 33 ∨ ¬ v 35 ∨ ¬ v 54 ∨ ¬ v 56
  c526 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 43 ∨ ¬ v 44
  c527 : ¬ v 36 ∨ ¬ v 38 ∨ ¬ v 43 ∨ ¬ v 45
  c528 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 43 ∨ ¬ v 46
  c530 : ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 43 ∨ ¬ v 48
  c531 : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 43 ∨ ¬ v 49
  c532 : ¬ v 37 ∨ ¬ v 38 ∨ ¬ v 44 ∨ ¬ v 45
  c533 : ¬ v 37 ∨ ¬ v 39 ∨ ¬ v 44 ∨ ¬ v 46
  c535 : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 44 ∨ ¬ v 48
  c536 : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 44 ∨ ¬ v 49
  c537 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 45 ∨ ¬ v 46
  c538 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 45 ∨ ¬ v 47
  c539 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 45 ∨ ¬ v 48
  c540 : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 45 ∨ ¬ v 49
  c541 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 46 ∨ ¬ v 47
  c542 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 46 ∨ ¬ v 48
  c543 : ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 46 ∨ ¬ v 49
  c544 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 47 ∨ ¬ v 48
  c545 : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 47 ∨ ¬ v 49
  c546 : ¬ v 41 ∨ ¬ v 42 ∨ ¬ v 48 ∨ ¬ v 49
  c547 : ¬ v 36 ∨ ¬ v 37 ∨ ¬ v 50 ∨ ¬ v 51
  c549 : ¬ v 36 ∨ ¬ v 39 ∨ ¬ v 50 ∨ ¬ v 53
  c551 : ¬ v 36 ∨ ¬ v 41 ∨ ¬ v 50 ∨ ¬ v 55
  c552 : ¬ v 36 ∨ ¬ v 42 ∨ ¬ v 50 ∨ ¬ v 56
  c556 : ¬ v 37 ∨ ¬ v 41 ∨ ¬ v 51 ∨ ¬ v 55
  c557 : ¬ v 37 ∨ ¬ v 42 ∨ ¬ v 51 ∨ ¬ v 56
  c558 : ¬ v 38 ∨ ¬ v 39 ∨ ¬ v 52 ∨ ¬ v 53
  c559 : ¬ v 38 ∨ ¬ v 40 ∨ ¬ v 52 ∨ ¬ v 54
  c560 : ¬ v 38 ∨ ¬ v 41 ∨ ¬ v 52 ∨ ¬ v 55
  c561 : ¬ v 38 ∨ ¬ v 42 ∨ ¬ v 52 ∨ ¬ v 56
  c562 : ¬ v 39 ∨ ¬ v 40 ∨ ¬ v 53 ∨ ¬ v 54
  c563 : ¬ v 39 ∨ ¬ v 41 ∨ ¬ v 53 ∨ ¬ v 55
  c564 : ¬ v 39 ∨ ¬ v 42 ∨ ¬ v 53 ∨ ¬ v 56
  c565 : ¬ v 40 ∨ ¬ v 41 ∨ ¬ v 54 ∨ ¬ v 55
  c566 : ¬ v 40 ∨ ¬ v 42 ∨ ¬ v 54 ∨ ¬ v 56
  c568 : ¬ v 43 ∨ ¬ v 44 ∨ ¬ v 50 ∨ ¬ v 51
  c569 : ¬ v 43 ∨ ¬ v 45 ∨ ¬ v 50 ∨ ¬ v 52
  c570 : ¬ v 43 ∨ ¬ v 46 ∨ ¬ v 50 ∨ ¬ v 53
  c571 : ¬ v 43 ∨ ¬ v 47 ∨ ¬ v 50 ∨ ¬ v 54
  c572 : ¬ v 43 ∨ ¬ v 48 ∨ ¬ v 50 ∨ ¬ v 55
  c573 : ¬ v 43 ∨ ¬ v 49 ∨ ¬ v 50 ∨ ¬ v 56
  c574 : ¬ v 44 ∨ ¬ v 45 ∨ ¬ v 51 ∨ ¬ v 52
  c575 : ¬ v 44 ∨ ¬ v 46 ∨ ¬ v 51 ∨ ¬ v 53
  c577 : ¬ v 44 ∨ ¬ v 48 ∨ ¬ v 51 ∨ ¬ v 55
  c578 : ¬ v 44 ∨ ¬ v 49 ∨ ¬ v 51 ∨ ¬ v 56
  c579 : ¬ v 45 ∨ ¬ v 46 ∨ ¬ v 52 ∨ ¬ v 53
  c580 : ¬ v 45 ∨ ¬ v 47 ∨ ¬ v 52 ∨ ¬ v 54
  c581 : ¬ v 45 ∨ ¬ v 48 ∨ ¬ v 52 ∨ ¬ v 55
  c582 : ¬ v 45 ∨ ¬ v 49 ∨ ¬ v 52 ∨ ¬ v 56
  c583 : ¬ v 46 ∨ ¬ v 47 ∨ ¬ v 53 ∨ ¬ v 54
  c584 : ¬ v 46 ∨ ¬ v 48 ∨ ¬ v 53 ∨ ¬ v 55
  c585 : ¬ v 46 ∨ ¬ v 49 ∨ ¬ v 53 ∨ ¬ v 56
  c586 : ¬ v 47 ∨ ¬ v 48 ∨ ¬ v 54 ∨ ¬ v 55
  c587 : ¬ v 47 ∨ ¬ v 49 ∨ ¬ v 54 ∨ ¬ v 56
  c625 : v 5 ∨ ¬ v 58 ∨ v 64 ∨ v 65
  c626 : v 5 ∨ ¬ v 58 ∨ v 64 ∨ ¬ v 62
  c627 : v 5 ∨ ¬ v 58 ∨ v 64 ∨ v 13
  c628 : v 5 ∨ ¬ v 58 ∨ ¬ v 60 ∨ v 65
  c629 : v 5 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 62
  c630 : v 5 ∨ ¬ v 58 ∨ ¬ v 60 ∨ v 13
  c631 : v 5 ∨ ¬ v 58 ∨ v 11 ∨ v 65
  c632 : v 5 ∨ ¬ v 58 ∨ v 11 ∨ ¬ v 62
  c633 : v 5 ∨ ¬ v 58 ∨ v 11 ∨ v 13
  c648 : v 7 ∨ v 66 ∨ ¬ v 60 ∨ v 13
  c649 : v 7 ∨ v 66 ∨ v 11 ∨ v 68
  c652 : v 7 ∨ ¬ v 58 ∨ v 67 ∨ v 68
  c653 : v 7 ∨ ¬ v 58 ∨ v 67 ∨ ¬ v 62
  c654 : v 7 ∨ ¬ v 58 ∨ v 67 ∨ v 13
  c655 : v 7 ∨ ¬ v 58 ∨ ¬ v 60 ∨ v 68
  c656 : v 7 ∨ ¬ v 58 ∨ ¬ v 60 ∨ ¬ v 62
  c657 : v 7 ∨ ¬ v 58 ∨ ¬ v 60 ∨ v 13
  c658 : v 7 ∨ ¬ v 58 ∨ v 11 ∨ v 68
  c659 : v 7 ∨ ¬ v 58 ∨ v 11 ∨ ¬ v 62
  c660 : v 7 ∨ ¬ v 58 ∨ v 11 ∨ v 13
  c702 : v 6 ∨ v 63 ∨ ¬ v 59 ∨ v 14
  c704 : v 6 ∨ v 63 ∨ v 12 ∨ ¬ v 61

structure Input4 (v : Nat → Prop) : Prop where
  c705 : v 6 ∨ v 63 ∨ v 12 ∨ v 14
  c706 : v 6 ∨ ¬ v 57 ∨ v 64 ∨ v 65
  c707 : v 6 ∨ ¬ v 57 ∨ v 64 ∨ ¬ v 61
  c708 : v 6 ∨ ¬ v 57 ∨ v 64 ∨ v 14
  c709 : v 6 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 65
  c710 : v 6 ∨ ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 61
  c711 : v 6 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 14
  c712 : v 6 ∨ ¬ v 57 ∨ v 12 ∨ v 65
  c713 : v 6 ∨ ¬ v 57 ∨ v 12 ∨ ¬ v 61
  c714 : v 6 ∨ ¬ v 57 ∨ v 12 ∨ v 14
  c718 : v 6 ∨ v 10 ∨ ¬ v 59 ∨ v 65
  c720 : v 6 ∨ v 10 ∨ ¬ v 59 ∨ v 14
  c728 : v 8 ∨ v 66 ∨ ¬ v 59 ∨ ¬ v 61
  c733 : v 8 ∨ ¬ v 57 ∨ v 67 ∨ v 68
  c734 : v 8 ∨ ¬ v 57 ∨ v 67 ∨ ¬ v 61
  c735 : v 8 ∨ ¬ v 57 ∨ v 67 ∨ v 14
  c736 : v 8 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 68
  c737 : v 8 ∨ ¬ v 57 ∨ ¬ v 59 ∨ ¬ v 61
  c738 : v 8 ∨ ¬ v 57 ∨ ¬ v 59 ∨ v 14
  c739 : v 8 ∨ ¬ v 57 ∨ v 12 ∨ v 68
  c740 : v 8 ∨ ¬ v 57 ∨ v 12 ∨ ¬ v 61
  c741 : v 8 ∨ ¬ v 57 ∨ v 12 ∨ v 14
  c742 : v 8 ∨ v 10 ∨ v 67 ∨ v 68
  c744 : v 8 ∨ v 10 ∨ v 67 ∨ v 14
  c769 : v 15 ∨ v 19 ∨ v 60 ∨ v 62
  c770 : v 15 ∨ v 19 ∨ v 60 ∨ ¬ v 65
  c771 : v 15 ∨ v 19 ∨ v 60 ∨ v 21
  c772 : v 15 ∨ v 19 ∨ ¬ v 64 ∨ v 62
  c773 : v 15 ∨ v 19 ∨ ¬ v 64 ∨ ¬ v 65
  c774 : v 15 ∨ v 19 ∨ ¬ v 64 ∨ v 21
  c775 : v 15 ∨ v 19 ∨ v 20 ∨ v 62
  c776 : v 15 ∨ v 19 ∨ v 20 ∨ ¬ v 65
  c777 : v 15 ∨ v 19 ∨ v 20 ∨ v 21
  c796 : v 16 ∨ v 19 ∨ v 59 ∨ v 61
  c797 : v 16 ∨ v 19 ∨ v 59 ∨ ¬ v 65
  c798 : v 16 ∨ v 19 ∨ v 59 ∨ v 21
  c799 : v 16 ∨ v 19 ∨ ¬ v 64 ∨ v 61
  c800 : v 16 ∨ v 19 ∨ ¬ v 64 ∨ ¬ v 65
  c801 : v 16 ∨ v 19 ∨ ¬ v 64 ∨ v 21
  c802 : v 16 ∨ v 19 ∨ v 20 ∨ v 61
  c803 : v 16 ∨ v 19 ∨ v 20 ∨ ¬ v 65
  c804 : v 16 ∨ v 19 ∨ v 20 ∨ v 21
  c806 : v 18 ∨ v 66 ∨ v 67 ∨ ¬ v 65
  c807 : v 18 ∨ v 66 ∨ v 67 ∨ v 21
  c808 : v 18 ∨ v 66 ∨ ¬ v 64 ∨ v 68
  c809 : v 18 ∨ v 66 ∨ ¬ v 64 ∨ ¬ v 65
  c810 : v 18 ∨ v 66 ∨ ¬ v 64 ∨ v 21
  c812 : v 18 ∨ v 66 ∨ v 20 ∨ ¬ v 65
  c813 : v 18 ∨ v 66 ∨ v 20 ∨ v 21
  c818 : v 18 ∨ ¬ v 63 ∨ ¬ v 64 ∨ ¬ v 65
  c819 : v 18 ∨ ¬ v 63 ∨ ¬ v 64 ∨ v 21
  c821 : v 18 ∨ ¬ v 63 ∨ v 20 ∨ ¬ v 65
  c822 : v 18 ∨ ¬ v 63 ∨ v 20 ∨ v 21
  c827 : v 18 ∨ v 19 ∨ ¬ v 64 ∨ ¬ v 65
  c828 : v 18 ∨ v 19 ∨ ¬ v 64 ∨ v 21
  c830 : v 18 ∨ v 19 ∨ v 20 ∨ ¬ v 65
  c831 : v 18 ∨ v 19 ∨ v 20 ∨ v 21
  c845 : v 22 ∨ ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 68
  c850 : v 22 ∨ v 26 ∨ v 60 ∨ v 62
  c851 : v 22 ∨ v 26 ∨ v 60 ∨ ¬ v 68
  c852 : v 22 ∨ v 26 ∨ v 60 ∨ v 28
  c853 : v 22 ∨ v 26 ∨ ¬ v 67 ∨ v 62
  c854 : v 22 ∨ v 26 ∨ ¬ v 67 ∨ ¬ v 68
  c855 : v 22 ∨ v 26 ∨ ¬ v 67 ∨ v 28
  c857 : v 22 ∨ v 26 ∨ v 27 ∨ ¬ v 68
  c877 : v 23 ∨ v 26 ∨ v 59 ∨ v 61
  c878 : v 23 ∨ v 26 ∨ v 59 ∨ ¬ v 68
  c880 : v 23 ∨ v 26 ∨ ¬ v 67 ∨ v 61
  c881 : v 23 ∨ v 26 ∨ ¬ v 67 ∨ ¬ v 68
  c882 : v 23 ∨ v 26 ∨ ¬ v 67 ∨ v 28
  c883 : v 23 ∨ v 26 ∨ v 27 ∨ v 61
  c884 : v 23 ∨ v 26 ∨ v 27 ∨ ¬ v 68
  c887 : v 24 ∨ v 63 ∨ v 64 ∨ ¬ v 68
  c888 : v 24 ∨ v 63 ∨ v 64 ∨ v 28
  c889 : v 24 ∨ v 63 ∨ ¬ v 67 ∨ v 65
  c890 : v 24 ∨ v 63 ∨ ¬ v 67 ∨ ¬ v 68
  c891 : v 24 ∨ v 63 ∨ ¬ v 67 ∨ v 28
  c892 : v 24 ∨ v 63 ∨ v 27 ∨ v 65
  c893 : v 24 ∨ v 63 ∨ v 27 ∨ ¬ v 68
  c894 : v 24 ∨ v 63 ∨ v 27 ∨ v 28

structure Input5 (v : Nat → Prop) : Prop where
  c896 : v 24 ∨ ¬ v 66 ∨ v 64 ∨ ¬ v 68
  c898 : v 24 ∨ ¬ v 66 ∨ ¬ v 67 ∨ v 65
  c899 : v 24 ∨ ¬ v 66 ∨ ¬ v 67 ∨ ¬ v 68
  c900 : v 24 ∨ ¬ v 66 ∨ ¬ v 67 ∨ v 28
  c902 : v 24 ∨ ¬ v 66 ∨ v 27 ∨ ¬ v 68
  c903 : v 24 ∨ ¬ v 66 ∨ v 27 ∨ v 28
  c911 : v 24 ∨ v 26 ∨ v 27 ∨ ¬ v 68
  c931 : v 29 ∨ v 33 ∨ v 60 ∨ v 62
  c932 : v 29 ∨ v 33 ∨ v 60 ∨ ¬ v 71
  c933 : v 29 ∨ v 33 ∨ v 60 ∨ v 35
  c934 : v 29 ∨ v 33 ∨ ¬ v 70 ∨ v 62
  c937 : v 29 ∨ v 33 ∨ v 34 ∨ v 62
  c939 : v 29 ∨ v 33 ∨ v 34 ∨ v 35
  c958 : v 30 ∨ v 33 ∨ v 59 ∨ v 61
  c959 : v 30 ∨ v 33 ∨ v 59 ∨ ¬ v 71
  c960 : v 30 ∨ v 33 ∨ v 59 ∨ v 35
  c961 : v 30 ∨ v 33 ∨ ¬ v 70 ∨ v 61
  c963 : v 30 ∨ v 33 ∨ ¬ v 70 ∨ v 35
  c964 : v 30 ∨ v 33 ∨ v 34 ∨ v 61
  c965 : v 30 ∨ v 33 ∨ v 34 ∨ ¬ v 71
  c966 : v 30 ∨ v 33 ∨ v 34 ∨ v 35
  c968 : v 31 ∨ v 63 ∨ v 64 ∨ ¬ v 71
  c969 : v 31 ∨ v 63 ∨ v 64 ∨ v 35
  c970 : v 31 ∨ v 63 ∨ ¬ v 70 ∨ v 65
  c972 : v 31 ∨ v 63 ∨ ¬ v 70 ∨ v 35
  c973 : v 31 ∨ v 63 ∨ v 34 ∨ v 65
  c974 : v 31 ∨ v 63 ∨ v 34 ∨ ¬ v 71
  c975 : v 31 ∨ v 63 ∨ v 34 ∨ v 35
  c978 : v 31 ∨ ¬ v 69 ∨ v 64 ∨ v 35
  c982 : v 31 ∨ ¬ v 69 ∨ v 34 ∨ v 65
  c984 : v 31 ∨ ¬ v 69 ∨ v 34 ∨ v 35
  c985 : v 31 ∨ v 33 ∨ v 64 ∨ v 65
  c986 : v 31 ∨ v 33 ∨ v 64 ∨ ¬ v 71
  c987 : v 31 ∨ v 33 ∨ v 64 ∨ v 35
  c988 : v 31 ∨ v 33 ∨ ¬ v 70 ∨ v 65
  c990 : v 31 ∨ v 33 ∨ ¬ v 70 ∨ v 35
  c991 : v 31 ∨ v 33 ∨ v 34 ∨ v 65
  c992 : v 31 ∨ v 33 ∨ v 34 ∨ ¬ v 71
  c993 : v 31 ∨ v 33 ∨ v 34 ∨ v 35
  c996 : v 32 ∨ v 66 ∨ v 67 ∨ v 35
  c999 : v 32 ∨ v 66 ∨ ¬ v 70 ∨ v 35
  c1000 : v 32 ∨ v 66 ∨ v 34 ∨ v 68
  c1001 : v 32 ∨ v 66 ∨ v 34 ∨ ¬ v 71
  c1002 : v 32 ∨ v 66 ∨ v 34 ∨ v 35
  c1005 : v 32 ∨ ¬ v 69 ∨ v 67 ∨ v 35
  c1009 : v 32 ∨ ¬ v 69 ∨ v 34 ∨ v 68
  c1011 : v 32 ∨ ¬ v 69 ∨ v 34 ∨ v 35
  c1012 : v 32 ∨ v 33 ∨ v 67 ∨ v 68
  c1013 : v 32 ∨ v 33 ∨ v 67 ∨ ¬ v 71
  c1014 : v 32 ∨ v 33 ∨ v 67 ∨ v 35
  c1015 : v 32 ∨ v 33 ∨ ¬ v 70 ∨ v 68
  c1017 : v 32 ∨ v 33 ∨ ¬ v 70 ∨ v 35
  c1018 : v 32 ∨ v 33 ∨ v 34 ∨ v 68
  c1019 : v 32 ∨ v 33 ∨ v 34 ∨ ¬ v 71
  c1020 : v 32 ∨ v 33 ∨ v 34 ∨ v 35
  c1039 : v 36 ∨ v 40 ∨ v 60 ∨ v 62
  c1040 : v 36 ∨ v 40 ∨ v 60 ∨ ¬ v 74
  c1041 : v 36 ∨ v 40 ∨ v 60 ∨ v 42
  c1042 : v 36 ∨ v 40 ∨ ¬ v 73 ∨ v 62
  c1045 : v 36 ∨ v 40 ∨ v 41 ∨ v 62
  c1046 : v 36 ∨ v 40 ∨ v 41 ∨ ¬ v 74
  c1047 : v 36 ∨ v 40 ∨ v 41 ∨ v 42
  c1066 : v 37 ∨ v 40 ∨ v 59 ∨ v 61
  c1067 : v 37 ∨ v 40 ∨ v 59 ∨ ¬ v 74
  c1068 : v 37 ∨ v 40 ∨ v 59 ∨ v 42
  c1069 : v 37 ∨ v 40 ∨ ¬ v 73 ∨ v 61
  c1071 : v 37 ∨ v 40 ∨ ¬ v 73 ∨ v 42
  c1072 : v 37 ∨ v 40 ∨ v 41 ∨ v 61
  c1073 : v 37 ∨ v 40 ∨ v 41 ∨ ¬ v 74
  c1074 : v 37 ∨ v 40 ∨ v 41 ∨ v 42
  c1076 : v 38 ∨ v 63 ∨ v 64 ∨ ¬ v 74
  c1077 : v 38 ∨ v 63 ∨ v 64 ∨ v 42
  c1078 : v 38 ∨ v 63 ∨ ¬ v 73 ∨ v 65
  c1080 : v 38 ∨ v 63 ∨ ¬ v 73 ∨ v 42
  c1081 : v 38 ∨ v 63 ∨ v 41 ∨ v 65
  c1082 : v 38 ∨ v 63 ∨ v 41 ∨ ¬ v 74
  c1083 : v 38 ∨ v 63 ∨ v 41 ∨ v 42
  c1086 : v 38 ∨ ¬ v 72 ∨ v 64 ∨ v 42
  c1090 : v 38 ∨ ¬ v 72 ∨ v 41 ∨ v 65
  c1092 : v 38 ∨ ¬ v 72 ∨ v 41 ∨ v 42

structure Input6 (v : Nat → Prop) : Prop where
  c1093 : v 38 ∨ v 40 ∨ v 64 ∨ v 65
  c1094 : v 38 ∨ v 40 ∨ v 64 ∨ ¬ v 74
  c1095 : v 38 ∨ v 40 ∨ v 64 ∨ v 42
  c1096 : v 38 ∨ v 40 ∨ ¬ v 73 ∨ v 65
  c1098 : v 38 ∨ v 40 ∨ ¬ v 73 ∨ v 42
  c1099 : v 38 ∨ v 40 ∨ v 41 ∨ v 65
  c1101 : v 38 ∨ v 40 ∨ v 41 ∨ v 42
  c1103 : v 39 ∨ v 66 ∨ v 67 ∨ ¬ v 74
  c1104 : v 39 ∨ v 66 ∨ v 67 ∨ v 42
  c1105 : v 39 ∨ v 66 ∨ ¬ v 73 ∨ v 68
  c1107 : v 39 ∨ v 66 ∨ ¬ v 73 ∨ v 42
  c1108 : v 39 ∨ v 66 ∨ v 41 ∨ v 68
  c1109 : v 39 ∨ v 66 ∨ v 41 ∨ ¬ v 74
  c1110 : v 39 ∨ v 66 ∨ v 41 ∨ v 42
  c1113 : v 39 ∨ ¬ v 72 ∨ v 67 ∨ v 42
  c1117 : v 39 ∨ ¬ v 72 ∨ v 41 ∨ v 68
  c1119 : v 39 ∨ ¬ v 72 ∨ v 41 ∨ v 42
  c1125 : v 39 ∨ v 40 ∨ ¬ v 73 ∨ v 42
  c1126 : v 39 ∨ v 40 ∨ v 41 ∨ v 68
  c1127 : v 39 ∨ v 40 ∨ v 41 ∨ ¬ v 74
  c1128 : v 39 ∨ v 40 ∨ v 41 ∨ v 42
  c1147 : v 43 ∨ v 47 ∨ v 60 ∨ v 62
  c1148 : v 43 ∨ v 47 ∨ v 60 ∨ ¬ v 77
  c1149 : v 43 ∨ v 47 ∨ v 60 ∨ v 49
  c1150 : v 43 ∨ v 47 ∨ ¬ v 76 ∨ v 62
  c1152 : v 43 ∨ v 47 ∨ ¬ v 76 ∨ v 49
  c1153 : v 43 ∨ v 47 ∨ v 48 ∨ v 62
  c1154 : v 43 ∨ v 47 ∨ v 48 ∨ ¬ v 77
  c1155 : v 43 ∨ v 47 ∨ v 48 ∨ v 49
  c1174 : v 44 ∨ v 47 ∨ v 59 ∨ v 61
  c1175 : v 44 ∨ v 47 ∨ v 59 ∨ ¬ v 77
  c1176 : v 44 ∨ v 47 ∨ v 59 ∨ v 49
  c1177 : v 44 ∨ v 47 ∨ ¬ v 76 ∨ v 61
  c1179 : v 44 ∨ v 47 ∨ ¬ v 76 ∨ v 49
  c1180 : v 44 ∨ v 47 ∨ v 48 ∨ v 61
  c1181 : v 44 ∨ v 47 ∨ v 48 ∨ ¬ v 77
  c1182 : v 44 ∨ v 47 ∨ v 48 ∨ v 49
  c1184 : v 45 ∨ v 63 ∨ v 64 ∨ ¬ v 77
  c1185 : v 45 ∨ v 63 ∨ v 64 ∨ v 49
  c1186 : v 45 ∨ v 63 ∨ ¬ v 76 ∨ v 65
  c1188 : v 45 ∨ v 63 ∨ ¬ v 76 ∨ v 49
  c1189 : v 45 ∨ v 63 ∨ v 48 ∨ v 65
  c1190 : v 45 ∨ v 63 ∨ v 48 ∨ ¬ v 77
  c1191 : v 45 ∨ v 63 ∨ v 48 ∨ v 49
  c1198 : v 45 ∨ ¬ v 75 ∨ v 48 ∨ v 65
  c1200 : v 45 ∨ ¬ v 75 ∨ v 48 ∨ v 49
  c1201 : v 45 ∨ v 47 ∨ v 64 ∨ v 65
  c1202 : v 45 ∨ v 47 ∨ v 64 ∨ ¬ v 77
  c1203 : v 45 ∨ v 47 ∨ v 64 ∨ v 49
  c1204 : v 45 ∨ v 47 ∨ ¬ v 76 ∨ v 65
  c1206 : v 45 ∨ v 47 ∨ ¬ v 76 ∨ v 49
  c1207 : v 45 ∨ v 47 ∨ v 48 ∨ v 65
  c1208 : v 45 ∨ v 47 ∨ v 48 ∨ ¬ v 77
  c1209 : v 45 ∨ v 47 ∨ v 48 ∨ v 49
  c1211 : v 46 ∨ v 66 ∨ v 67 ∨ ¬ v 77
  c1212 : v 46 ∨ v 66 ∨ v 67 ∨ v 49
  c1213 : v 46 ∨ v 66 ∨ ¬ v 76 ∨ v 68
  c1215 : v 46 ∨ v 66 ∨ ¬ v 76 ∨ v 49
  c1216 : v 46 ∨ v 66 ∨ v 48 ∨ v 68
  c1217 : v 46 ∨ v 66 ∨ v 48 ∨ ¬ v 77
  c1218 : v 46 ∨ v 66 ∨ v 48 ∨ v 49
  c1225 : v 46 ∨ ¬ v 75 ∨ v 48 ∨ v 68
  c1227 : v 46 ∨ ¬ v 75 ∨ v 48 ∨ v 49
  c1228 : v 46 ∨ v 47 ∨ v 67 ∨ v 68
  c1229 : v 46 ∨ v 47 ∨ v 67 ∨ ¬ v 77
  c1230 : v 46 ∨ v 47 ∨ v 67 ∨ v 49
  c1231 : v 46 ∨ v 47 ∨ ¬ v 76 ∨ v 68
  c1233 : v 46 ∨ v 47 ∨ ¬ v 76 ∨ v 49
  c1234 : v 46 ∨ v 47 ∨ v 48 ∨ v 68
  c1236 : v 46 ∨ v 47 ∨ v 48 ∨ v 49
  c1255 : v 50 ∨ v 54 ∨ v 60 ∨ v 62
  c1256 : v 50 ∨ v 54 ∨ v 60 ∨ ¬ v 80
  c1257 : v 50 ∨ v 54 ∨ v 60 ∨ v 56
  c1258 : v 50 ∨ v 54 ∨ ¬ v 79 ∨ v 62
  c1260 : v 50 ∨ v 54 ∨ ¬ v 79 ∨ v 56
  c1261 : v 50 ∨ v 54 ∨ v 55 ∨ v 62
  c1262 : v 50 ∨ v 54 ∨ v 55 ∨ ¬ v 80
  c1263 : v 50 ∨ v 54 ∨ v 55 ∨ v 56
  c1282 : v 51 ∨ v 54 ∨ v 59 ∨ v 61
  c1283 : v 51 ∨ v 54 ∨ v 59 ∨ ¬ v 80

structure Input7 (v : Nat → Prop) : Prop where
  c1284 : v 51 ∨ v 54 ∨ v 59 ∨ v 56
  c1285 : v 51 ∨ v 54 ∨ ¬ v 79 ∨ v 61
  c1287 : v 51 ∨ v 54 ∨ ¬ v 79 ∨ v 56
  c1288 : v 51 ∨ v 54 ∨ v 55 ∨ v 61
  c1289 : v 51 ∨ v 54 ∨ v 55 ∨ ¬ v 80
  c1290 : v 51 ∨ v 54 ∨ v 55 ∨ v 56
  c1293 : v 52 ∨ v 63 ∨ v 64 ∨ v 56
  c1294 : v 52 ∨ v 63 ∨ ¬ v 79 ∨ v 65
  c1296 : v 52 ∨ v 63 ∨ ¬ v 79 ∨ v 56
  c1297 : v 52 ∨ v 63 ∨ v 55 ∨ v 65
  c1298 : v 52 ∨ v 63 ∨ v 55 ∨ ¬ v 80
  c1299 : v 52 ∨ v 63 ∨ v 55 ∨ v 56
  c1306 : v 52 ∨ ¬ v 78 ∨ v 55 ∨ v 65
  c1308 : v 52 ∨ ¬ v 78 ∨ v 55 ∨ v 56
  c1309 : v 52 ∨ v 54 ∨ v 64 ∨ v 65
  c1310 : v 52 ∨ v 54 ∨ v 64 ∨ ¬ v 80
  c1311 : v 52 ∨ v 54 ∨ v 64 ∨ v 56
  c1312 : v 52 ∨ v 54 ∨ ¬ v 79 ∨ v 65
  c1314 : v 52 ∨ v 54 ∨ ¬ v 79 ∨ v 56
  c1315 : v 52 ∨ v 54 ∨ v 55 ∨ v 65
  c1316 : v 52 ∨ v 54 ∨ v 55 ∨ ¬ v 80
  c1317 : v 52 ∨ v 54 ∨ v 55 ∨ v 56
  c1319 : v 53 ∨ v 66 ∨ v 67 ∨ ¬ v 80
  c1320 : v 53 ∨ v 66 ∨ v 67 ∨ v 56
  c1321 : v 53 ∨ v 66 ∨ ¬ v 79 ∨ v 68
  c1322 : v 53 ∨ v 66 ∨ ¬ v 79 ∨ ¬ v 80
  c1323 : v 53 ∨ v 66 ∨ ¬ v 79 ∨ v 56
  c1324 : v 53 ∨ v 66 ∨ v 55 ∨ v 68
  c1325 : v 53 ∨ v 66 ∨ v 55 ∨ ¬ v 80
  c1326 : v 53 ∨ v 66 ∨ v 55 ∨ v 56
  c1335 : v 53 ∨ ¬ v 78 ∨ v 55 ∨ v 56
  c1336 : v 53 ∨ v 54 ∨ v 67 ∨ v 68
  c1337 : v 53 ∨ v 54 ∨ v 67 ∨ ¬ v 80
  c1338 : v 53 ∨ v 54 ∨ v 67 ∨ v 56
  c1339 : v 53 ∨ v 54 ∨ ¬ v 79 ∨ v 68
  c1341 : v 53 ∨ v 54 ∨ ¬ v 79 ∨ v 56
  c1342 : v 53 ∨ v 54 ∨ v 55 ∨ v 68
  c1344 : v 53 ∨ v 54 ∨ v 55 ∨ v 56
  c1346 : ¬ v 81 ∨ v 58
  c1347 : ¬ v 81 ∨ ¬ v 57 ∨ v 3
  c1348 : ¬ v 81 ∨ ¬ v 63 ∨ v 15
  c1349 : ¬ v 81 ∨ ¬ v 66 ∨ v 22
  c1350 : ¬ v 81 ∨ ¬ v 69 ∨ v 29
  c1351 : ¬ v 81 ∨ ¬ v 72 ∨ v 36
  c1352 : ¬ v 81 ∨ ¬ v 75 ∨ v 43
  c1353 : ¬ v 81 ∨ ¬ v 78 ∨ v 50
  c1371 : ¬ v 84 ∨ v 57
  c1372 : ¬ v 84 ∨ ¬ v 58 ∨ v 2
  c1373 : ¬ v 84 ∨ ¬ v 63 ∨ v 16
  c1374 : ¬ v 84 ∨ ¬ v 66 ∨ v 23
  c1375 : ¬ v 84 ∨ ¬ v 69 ∨ v 30
  c1376 : ¬ v 84 ∨ ¬ v 72 ∨ v 37
  c1377 : ¬ v 84 ∨ ¬ v 75 ∨ v 44
  c1378 : ¬ v 84 ∨ ¬ v 78 ∨ v 51
  c1395 : v 87 ∨ v 88 ∨ v 89
  c1396 : ¬ v 87 ∨ v 63
  c1397 : ¬ v 87 ∨ ¬ v 58 ∨ v 5
  c1398 : ¬ v 87 ∨ ¬ v 57 ∨ v 6
  c1400 : ¬ v 87 ∨ ¬ v 69 ∨ v 31
  c1403 : ¬ v 87 ∨ ¬ v 78 ∨ v 52
  c1404 : ¬ v 88 ∨ v 64
  c1405 : ¬ v 88 ∨ ¬ v 60 ∨ v 5
  c1406 : ¬ v 88 ∨ ¬ v 59 ∨ v 6
  c1407 : ¬ v 88 ∨ ¬ v 67 ∨ v 24
  c1408 : ¬ v 88 ∨ ¬ v 70 ∨ v 31
  c1409 : ¬ v 88 ∨ ¬ v 73 ∨ v 38
  c1410 : ¬ v 88 ∨ ¬ v 76 ∨ v 45
  c1411 : ¬ v 88 ∨ ¬ v 79 ∨ v 52
  c1412 : ¬ v 89 ∨ v 65
  c1413 : ¬ v 89 ∨ ¬ v 62 ∨ v 5
  c1414 : ¬ v 89 ∨ ¬ v 61 ∨ v 6
  c1415 : ¬ v 89 ∨ ¬ v 68 ∨ v 24
  c1416 : ¬ v 89 ∨ ¬ v 71 ∨ v 31
  c1417 : ¬ v 89 ∨ ¬ v 74 ∨ v 38
  c1418 : ¬ v 89 ∨ ¬ v 77 ∨ v 45
  c1419 : ¬ v 89 ∨ ¬ v 80 ∨ v 52
  c1420 : v 90 ∨ v 91 ∨ v 92
  c1421 : ¬ v 90 ∨ v 66
  c1422 : ¬ v 90 ∨ ¬ v 58 ∨ v 7
  c1423 : ¬ v 90 ∨ ¬ v 57 ∨ v 8

structure Input8 (v : Nat → Prop) : Prop where
  c1427 : ¬ v 90 ∨ ¬ v 75 ∨ v 46
  c1428 : ¬ v 90 ∨ ¬ v 78 ∨ v 53
  c1429 : ¬ v 91 ∨ v 67
  c1430 : ¬ v 91 ∨ ¬ v 60 ∨ v 7
  c1431 : ¬ v 91 ∨ ¬ v 59 ∨ v 8
  c1432 : ¬ v 91 ∨ ¬ v 64 ∨ v 18
  c1433 : ¬ v 91 ∨ ¬ v 70 ∨ v 32
  c1434 : ¬ v 91 ∨ ¬ v 73 ∨ v 39
  c1435 : ¬ v 91 ∨ ¬ v 76 ∨ v 46
  c1436 : ¬ v 91 ∨ ¬ v 79 ∨ v 53
  c1437 : ¬ v 92 ∨ v 68
  c1438 : ¬ v 92 ∨ ¬ v 62 ∨ v 7
  c1439 : ¬ v 92 ∨ ¬ v 61 ∨ v 8
  c1440 : ¬ v 92 ∨ ¬ v 65 ∨ v 18
  c1441 : ¬ v 92 ∨ ¬ v 71 ∨ v 32
  c1442 : ¬ v 92 ∨ ¬ v 74 ∨ v 39
  c1443 : ¬ v 92 ∨ ¬ v 77 ∨ v 46
  c1444 : ¬ v 92 ∨ ¬ v 80 ∨ v 53
  c1445 : v 69 ∨ v 70 ∨ v 71
  c1446 : v 72 ∨ v 73 ∨ v 74
  c1447 : v 75 ∨ v 76 ∨ v 77
  c1448 : v 78 ∨ v 79 ∨ v 80
  c1449 : v 81
  c1450 : v 84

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

end Cached8101.ThreeBackup
