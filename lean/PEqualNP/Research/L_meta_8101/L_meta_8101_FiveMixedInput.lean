import PEqualNP.Defs

namespace Cached8101.FiveSixSeven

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

theorem u6x4 {p0 p1 p2 p3 p4 p5 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (False.elim (n5 rest))))))))))))

theorem u7x0 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x1 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p1 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x2 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x3 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : p3 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (False.elim (n6 rest))))))))))))))

theorem u7x7 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (n6 rest)))))))))))))

theorem u8x0 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x2 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : p2 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x5 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n6 : ¬ p6) (n7 : ¬ p7) : p5 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (False.elim (n7 rest))))))))))))))))

theorem u8x8 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (n7 rest)))))))))))))))

theorem u9x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (False.elim (n8 rest))))))))))))))))))

theorem u9x9 {p0 p1 p2 p3 p4 p5 p6 p7 p8 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) : False :=
  (Or.elim h n0 (fun rest => (Or.elim rest n1 (fun rest => (Or.elim rest n2 (fun rest => (Or.elim rest n3 (fun rest => (Or.elim rest n4 (fun rest => (Or.elim rest n5 (fun rest => (Or.elim rest n6 (fun rest => (Or.elim rest n7 (fun rest => (n8 rest)))))))))))))))))

theorem u10x0 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n4 : ¬ p4) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) : p0 :=
  (Or.elim h (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => False.elim (n4 x)) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (False.elim (n9 rest))))))))))))))))))))

theorem u11x4 {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 : Prop} (h : p0 ∨ p1 ∨ p2 ∨ p3 ∨ p4 ∨ p5 ∨ p6 ∨ p7 ∨ p8 ∨ p9 ∨ p10) (n0 : ¬ p0) (n1 : ¬ p1) (n2 : ¬ p2) (n3 : ¬ p3) (n5 : ¬ p5) (n6 : ¬ p6) (n7 : ¬ p7) (n8 : ¬ p8) (n9 : ¬ p9) (n10 : ¬ p10) : p4 :=
  (Or.elim h (fun x => False.elim (n0 x)) (fun rest => (Or.elim rest (fun x => False.elim (n1 x)) (fun rest => (Or.elim rest (fun x => False.elim (n2 x)) (fun rest => (Or.elim rest (fun x => False.elim (n3 x)) (fun rest => (Or.elim rest (fun x => x) (fun rest => (Or.elim rest (fun x => False.elim (n5 x)) (fun rest => (Or.elim rest (fun x => False.elim (n6 x)) (fun rest => (Or.elim rest (fun x => False.elim (n7 x)) (fun rest => (Or.elim rest (fun x => False.elim (n8 x)) (fun rest => (Or.elim rest (fun x => False.elim (n9 x)) (fun rest => (False.elim (n10 rest))))))))))))))))))))))

structure Input0 (v : Nat → Prop) : Prop where
  c12 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 6 ∨ ¬ v 8
  c13 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 6 ∨ ¬ v 10
  c14 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 6 ∨ ¬ v 12
  c15 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 6 ∨ ¬ v 14
  c16 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 8 ∨ ¬ v 10
  c17 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 8 ∨ ¬ v 12
  c18 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 8 ∨ ¬ v 14
  c19 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 10 ∨ ¬ v 12
  c20 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 10 ∨ ¬ v 14
  c29 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 16 ∨ ¬ v 18
  c30 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 16 ∨ ¬ v 19
  c31 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 16 ∨ ¬ v 20
  c32 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 16 ∨ ¬ v 21
  c37 : ¬ v 7 ∨ ¬ v 9 ∨ ¬ v 18 ∨ ¬ v 19
  c38 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 18 ∨ ¬ v 20
  c39 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 18 ∨ ¬ v 21
  c40 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 19 ∨ ¬ v 20
  c41 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 19 ∨ ¬ v 21
  c49 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 23 ∨ ¬ v 24
  c51 : ¬ v 2 ∨ ¬ v 9 ∨ ¬ v 23 ∨ ¬ v 26
  c52 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 23 ∨ ¬ v 27
  c53 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 23 ∨ ¬ v 28
  c55 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 24 ∨ ¬ v 26
  c56 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 24 ∨ ¬ v 27
  c57 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 24 ∨ ¬ v 28
  c61 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 26 ∨ ¬ v 27
  c62 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 26 ∨ ¬ v 28
  c63 : ¬ v 11 ∨ ¬ v 13 ∨ ¬ v 27 ∨ ¬ v 28
  c70 : ¬ v 2 ∨ ¬ v 5 ∨ ¬ v 30 ∨ ¬ v 31
  c71 : ¬ v 2 ∨ ¬ v 7 ∨ ¬ v 30 ∨ ¬ v 32
  c73 : ¬ v 2 ∨ ¬ v 11 ∨ ¬ v 30 ∨ ¬ v 34
  c74 : ¬ v 2 ∨ ¬ v 13 ∨ ¬ v 30 ∨ ¬ v 35
  c75 : ¬ v 5 ∨ ¬ v 7 ∨ ¬ v 31 ∨ ¬ v 32
  c77 : ¬ v 5 ∨ ¬ v 11 ∨ ¬ v 31 ∨ ¬ v 34
  c78 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 31 ∨ ¬ v 35
  c80 : ¬ v 7 ∨ ¬ v 11 ∨ ¬ v 32 ∨ ¬ v 34
  c81 : ¬ v 7 ∨ ¬ v 13 ∨ ¬ v 32 ∨ ¬ v 35
  c97 : ¬ v 5 ∨ ¬ v 9 ∨ ¬ v 38 ∨ ¬ v 40
  c99 : ¬ v 5 ∨ ¬ v 13 ∨ ¬ v 38 ∨ ¬ v 42
  c103 : ¬ v 9 ∨ ¬ v 11 ∨ ¬ v 40 ∨ ¬ v 41
  c104 : ¬ v 9 ∨ ¬ v 13 ∨ ¬ v 40 ∨ ¬ v 42
  c108 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 15 ∨ ¬ v 18
  c109 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 15 ∨ ¬ v 19
  c110 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 15 ∨ ¬ v 20
  c111 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 15 ∨ ¬ v 21
  c121 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 18 ∨ ¬ v 19
  c122 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 18 ∨ ¬ v 20
  c123 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 18 ∨ ¬ v 21
  c124 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 19 ∨ ¬ v 20
  c125 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 19 ∨ ¬ v 21
  c128 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 22 ∨ ¬ v 24
  c130 : ¬ v 3 ∨ ¬ v 10 ∨ ¬ v 22 ∨ ¬ v 26
  c131 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 22 ∨ ¬ v 27
  c132 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 22 ∨ ¬ v 28
  c139 : ¬ v 6 ∨ ¬ v 10 ∨ ¬ v 24 ∨ ¬ v 26
  c140 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 24 ∨ ¬ v 27
  c141 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 24 ∨ ¬ v 28
  c145 : ¬ v 10 ∨ ¬ v 12 ∨ ¬ v 26 ∨ ¬ v 27
  c146 : ¬ v 10 ∨ ¬ v 14 ∨ ¬ v 26 ∨ ¬ v 28
  c149 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 29 ∨ ¬ v 31
  c150 : ¬ v 3 ∨ ¬ v 8 ∨ ¬ v 29 ∨ ¬ v 32
  c152 : ¬ v 3 ∨ ¬ v 12 ∨ ¬ v 29 ∨ ¬ v 34
  c153 : ¬ v 3 ∨ ¬ v 14 ∨ ¬ v 29 ∨ ¬ v 35
  c159 : ¬ v 6 ∨ ¬ v 8 ∨ ¬ v 31 ∨ ¬ v 32
  c161 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 31 ∨ ¬ v 34
  c162 : ¬ v 6 ∨ ¬ v 14 ∨ ¬ v 31 ∨ ¬ v 35
  c164 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 32 ∨ ¬ v 34
  c165 : ¬ v 8 ∨ ¬ v 14 ∨ ¬ v 32 ∨ ¬ v 35
  c170 : ¬ v 3 ∨ ¬ v 6 ∨ ¬ v 36 ∨ ¬ v 38
  c182 : ¬ v 6 ∨ ¬ v 12 ∨ ¬ v 38 ∨ ¬ v 41
  c184 : ¬ v 8 ∨ ¬ v 10 ∨ ¬ v 39 ∨ ¬ v 40
  c185 : ¬ v 8 ∨ ¬ v 12 ∨ ¬ v 39 ∨ ¬ v 41
  c190 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 22 ∨ ¬ v 23
  c193 : ¬ v 15 ∨ ¬ v 19 ∨ ¬ v 22 ∨ ¬ v 26
  c194 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 22 ∨ ¬ v 27
  c195 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 22 ∨ ¬ v 28
  c198 : ¬ v 16 ∨ ¬ v 19 ∨ ¬ v 23 ∨ ¬ v 26
  c199 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 23 ∨ ¬ v 27
  c200 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 23 ∨ ¬ v 28
  c208 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 26 ∨ ¬ v 27

structure Input1 (v : Nat → Prop) : Prop where
  c209 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 26 ∨ ¬ v 28
  c211 : ¬ v 15 ∨ ¬ v 16 ∨ ¬ v 29 ∨ ¬ v 30
  c213 : ¬ v 15 ∨ ¬ v 18 ∨ ¬ v 29 ∨ ¬ v 32
  c215 : ¬ v 15 ∨ ¬ v 20 ∨ ¬ v 29 ∨ ¬ v 34
  c216 : ¬ v 15 ∨ ¬ v 21 ∨ ¬ v 29 ∨ ¬ v 35
  c218 : ¬ v 16 ∨ ¬ v 18 ∨ ¬ v 30 ∨ ¬ v 32
  c220 : ¬ v 16 ∨ ¬ v 20 ∨ ¬ v 30 ∨ ¬ v 34
  c221 : ¬ v 16 ∨ ¬ v 21 ∨ ¬ v 30 ∨ ¬ v 35
  c227 : ¬ v 18 ∨ ¬ v 20 ∨ ¬ v 32 ∨ ¬ v 34
  c228 : ¬ v 18 ∨ ¬ v 21 ∨ ¬ v 32 ∨ ¬ v 35
  c250 : ¬ v 19 ∨ ¬ v 20 ∨ ¬ v 40 ∨ ¬ v 41
  c251 : ¬ v 19 ∨ ¬ v 21 ∨ ¬ v 40 ∨ ¬ v 42
  c253 : ¬ v 22 ∨ ¬ v 23 ∨ ¬ v 29 ∨ ¬ v 30
  c254 : ¬ v 22 ∨ ¬ v 24 ∨ ¬ v 29 ∨ ¬ v 31
  c257 : ¬ v 22 ∨ ¬ v 27 ∨ ¬ v 29 ∨ ¬ v 34
  c258 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 29 ∨ ¬ v 35
  c259 : ¬ v 23 ∨ ¬ v 24 ∨ ¬ v 30 ∨ ¬ v 31
  c262 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 30 ∨ ¬ v 34
  c263 : ¬ v 23 ∨ ¬ v 28 ∨ ¬ v 30 ∨ ¬ v 35
  c266 : ¬ v 24 ∨ ¬ v 27 ∨ ¬ v 31 ∨ ¬ v 34
  c267 : ¬ v 24 ∨ ¬ v 28 ∨ ¬ v 31 ∨ ¬ v 35
  c279 : ¬ v 22 ∨ ¬ v 28 ∨ ¬ v 36 ∨ ¬ v 42
  c283 : ¬ v 23 ∨ ¬ v 27 ∨ ¬ v 37 ∨ ¬ v 41
  c296 : ¬ v 29 ∨ ¬ v 31 ∨ ¬ v 36 ∨ ¬ v 38
  c299 : ¬ v 29 ∨ ¬ v 34 ∨ ¬ v 36 ∨ ¬ v 41
  c301 : ¬ v 30 ∨ ¬ v 31 ∨ ¬ v 37 ∨ ¬ v 38
  c306 : ¬ v 31 ∨ ¬ v 32 ∨ ¬ v 38 ∨ ¬ v 39
  c309 : ¬ v 31 ∨ ¬ v 35 ∨ ¬ v 38 ∨ ¬ v 42
  c316 : v 3 ∨ v 43 ∨ v 45
  c317 : v 3 ∨ v 43 ∨ ¬ v 46
  c318 : v 3 ∨ v 43 ∨ v 14
  c319 : v 3 ∨ ¬ v 44 ∨ v 45
  c320 : v 3 ∨ ¬ v 44 ∨ ¬ v 46
  c321 : v 3 ∨ ¬ v 44 ∨ v 14
  c322 : v 3 ∨ v 12 ∨ v 45
  c323 : v 3 ∨ v 12 ∨ ¬ v 46
  c324 : v 3 ∨ v 12 ∨ v 14
  c325 : v 15 ∨ v 43 ∨ v 45
  c326 : v 15 ∨ v 43 ∨ ¬ v 48
  c327 : v 15 ∨ v 43 ∨ v 21
  c328 : v 15 ∨ ¬ v 47 ∨ v 45
  c331 : v 15 ∨ v 20 ∨ v 45
  c332 : v 15 ∨ v 20 ∨ ¬ v 48
  c333 : v 15 ∨ v 20 ∨ v 21
  c334 : v 22 ∨ v 43 ∨ v 45
  c335 : v 22 ∨ v 43 ∨ ¬ v 50
  c336 : v 22 ∨ v 43 ∨ v 28
  c337 : v 22 ∨ ¬ v 49 ∨ v 45
  c338 : v 22 ∨ ¬ v 49 ∨ ¬ v 50
  c339 : v 22 ∨ ¬ v 49 ∨ v 28
  c340 : v 22 ∨ v 27 ∨ v 45
  c341 : v 22 ∨ v 27 ∨ ¬ v 50
  c342 : v 22 ∨ v 27 ∨ v 28
  c343 : v 29 ∨ v 43 ∨ v 45
  c344 : v 29 ∨ v 43 ∨ ¬ v 52
  c345 : v 29 ∨ v 43 ∨ v 35
  c346 : v 29 ∨ ¬ v 51 ∨ v 45
  c348 : v 29 ∨ ¬ v 51 ∨ v 35
  c350 : v 29 ∨ v 34 ∨ ¬ v 52
  c352 : v 36 ∨ v 43 ∨ v 45
  c358 : v 36 ∨ v 41 ∨ v 45
  c361 : v 2 ∨ v 44 ∨ v 46
  c362 : v 2 ∨ v 44 ∨ ¬ v 45
  c363 : v 2 ∨ v 44 ∨ v 13
  c364 : v 2 ∨ ¬ v 43 ∨ v 46
  c366 : v 2 ∨ ¬ v 43 ∨ v 13
  c367 : v 2 ∨ v 11 ∨ v 46
  c368 : v 2 ∨ v 11 ∨ ¬ v 45
  c369 : v 2 ∨ v 11 ∨ v 13
  c370 : v 16 ∨ v 44 ∨ v 46
  c371 : v 16 ∨ v 44 ∨ ¬ v 48
  c372 : v 16 ∨ v 44 ∨ v 21
  c373 : v 16 ∨ ¬ v 47 ∨ v 46
  c375 : v 16 ∨ ¬ v 47 ∨ v 21
  c376 : v 16 ∨ v 20 ∨ v 46
  c377 : v 16 ∨ v 20 ∨ ¬ v 48
  c378 : v 16 ∨ v 20 ∨ v 21
  c379 : v 23 ∨ v 44 ∨ v 46
  c380 : v 23 ∨ v 44 ∨ ¬ v 50
  c381 : v 23 ∨ v 44 ∨ v 28

structure Input2 (v : Nat → Prop) : Prop where
  c382 : v 23 ∨ ¬ v 49 ∨ v 46
  c383 : v 23 ∨ ¬ v 49 ∨ ¬ v 50
  c384 : v 23 ∨ ¬ v 49 ∨ v 28
  c385 : v 23 ∨ v 27 ∨ v 46
  c386 : v 23 ∨ v 27 ∨ ¬ v 50
  c388 : v 30 ∨ v 44 ∨ v 46
  c389 : v 30 ∨ v 44 ∨ ¬ v 52
  c390 : v 30 ∨ v 44 ∨ v 35
  c391 : v 30 ∨ ¬ v 51 ∨ v 46
  c393 : v 30 ∨ ¬ v 51 ∨ v 35
  c394 : v 30 ∨ v 34 ∨ v 46
  c395 : v 30 ∨ v 34 ∨ ¬ v 52
  c397 : v 37 ∨ v 44 ∨ v 46
  c406 : v 5 ∨ v 47 ∨ v 48
  c407 : v 5 ∨ v 47 ∨ ¬ v 45
  c408 : v 5 ∨ v 47 ∨ v 13
  c409 : v 5 ∨ ¬ v 43 ∨ v 48
  c412 : v 5 ∨ v 11 ∨ v 48
  c414 : v 5 ∨ v 11 ∨ v 13
  c415 : v 6 ∨ v 47 ∨ v 48
  c416 : v 6 ∨ v 47 ∨ ¬ v 46
  c418 : v 6 ∨ ¬ v 44 ∨ v 48
  c419 : v 6 ∨ ¬ v 44 ∨ ¬ v 46
  c420 : v 6 ∨ ¬ v 44 ∨ v 14
  c421 : v 6 ∨ v 12 ∨ v 48
  c424 : v 24 ∨ v 47 ∨ v 48
  c425 : v 24 ∨ v 47 ∨ ¬ v 50
  c426 : v 24 ∨ v 47 ∨ v 28
  c427 : v 24 ∨ ¬ v 49 ∨ v 48
  c428 : v 24 ∨ ¬ v 49 ∨ ¬ v 50
  c430 : v 24 ∨ v 27 ∨ v 48
  c431 : v 24 ∨ v 27 ∨ ¬ v 50
  c432 : v 24 ∨ v 27 ∨ v 28
  c433 : v 31 ∨ v 47 ∨ v 48
  c434 : v 31 ∨ v 47 ∨ ¬ v 52
  c435 : v 31 ∨ v 47 ∨ v 35
  c436 : v 31 ∨ ¬ v 51 ∨ v 48
  c437 : v 31 ∨ ¬ v 51 ∨ ¬ v 52
  c438 : v 31 ∨ ¬ v 51 ∨ v 35
  c439 : v 31 ∨ v 34 ∨ v 48
  c440 : v 31 ∨ v 34 ∨ ¬ v 52
  c442 : v 38 ∨ v 47 ∨ v 48
  c448 : v 38 ∨ v 41 ∨ v 48
  c450 : v 38 ∨ v 41 ∨ v 42
  c451 : v 7 ∨ v 49 ∨ v 50
  c452 : v 7 ∨ v 49 ∨ ¬ v 45
  c453 : v 7 ∨ v 49 ∨ v 13
  c454 : v 7 ∨ ¬ v 43 ∨ v 50
  c456 : v 7 ∨ ¬ v 43 ∨ v 13
  c457 : v 7 ∨ v 11 ∨ v 50
  c459 : v 7 ∨ v 11 ∨ v 13
  c460 : v 8 ∨ v 49 ∨ v 50
  c461 : v 8 ∨ v 49 ∨ ¬ v 46
  c462 : v 8 ∨ v 49 ∨ v 14
  c463 : v 8 ∨ ¬ v 44 ∨ v 50
  c464 : v 8 ∨ ¬ v 44 ∨ ¬ v 46
  c465 : v 8 ∨ ¬ v 44 ∨ v 14
  c466 : v 8 ∨ v 12 ∨ v 50
  c467 : v 8 ∨ v 12 ∨ ¬ v 46
  c468 : v 8 ∨ v 12 ∨ v 14
  c469 : v 18 ∨ v 49 ∨ v 50
  c470 : v 18 ∨ v 49 ∨ ¬ v 48
  c471 : v 18 ∨ v 49 ∨ v 21
  c472 : v 18 ∨ ¬ v 47 ∨ v 50
  c473 : v 18 ∨ ¬ v 47 ∨ ¬ v 48
  c474 : v 18 ∨ ¬ v 47 ∨ v 21
  c475 : v 18 ∨ v 20 ∨ v 50
  c476 : v 18 ∨ v 20 ∨ ¬ v 48
  c477 : v 18 ∨ v 20 ∨ v 21
  c479 : v 32 ∨ v 49 ∨ ¬ v 52
  c480 : v 32 ∨ v 49 ∨ v 35
  c481 : v 32 ∨ ¬ v 51 ∨ v 50
  c482 : v 32 ∨ ¬ v 51 ∨ ¬ v 52
  c483 : v 32 ∨ ¬ v 51 ∨ v 35
  c484 : v 32 ∨ v 34 ∨ v 50
  c485 : v 32 ∨ v 34 ∨ ¬ v 52
  c487 : v 39 ∨ v 49 ∨ v 50
  c489 : v 39 ∨ v 49 ∨ v 42
  c493 : v 39 ∨ v 41 ∨ v 50
  c495 : v 39 ∨ v 41 ∨ v 42

structure Input3 (v : Nat → Prop) : Prop where
  c496 : v 9 ∨ v 51 ∨ v 52
  c497 : v 9 ∨ v 51 ∨ ¬ v 45
  c498 : v 9 ∨ v 51 ∨ v 13
  c499 : v 9 ∨ ¬ v 43 ∨ v 52
  c500 : v 9 ∨ ¬ v 43 ∨ ¬ v 45
  c501 : v 9 ∨ ¬ v 43 ∨ v 13
  c502 : v 9 ∨ v 11 ∨ v 52
  c503 : v 9 ∨ v 11 ∨ ¬ v 45
  c506 : v 10 ∨ v 51 ∨ ¬ v 46
  c507 : v 10 ∨ v 51 ∨ v 14
  c508 : v 10 ∨ ¬ v 44 ∨ v 52
  c509 : v 10 ∨ ¬ v 44 ∨ ¬ v 46
  c510 : v 10 ∨ ¬ v 44 ∨ v 14
  c512 : v 10 ∨ v 12 ∨ ¬ v 46
  c513 : v 10 ∨ v 12 ∨ v 14
  c515 : v 19 ∨ v 51 ∨ ¬ v 48
  c516 : v 19 ∨ v 51 ∨ v 21
  c517 : v 19 ∨ ¬ v 47 ∨ v 52
  c518 : v 19 ∨ ¬ v 47 ∨ ¬ v 48
  c519 : v 19 ∨ ¬ v 47 ∨ v 21
  c520 : v 19 ∨ v 20 ∨ v 52
  c521 : v 19 ∨ v 20 ∨ ¬ v 48
  c522 : v 19 ∨ v 20 ∨ v 21
  c524 : v 26 ∨ v 51 ∨ ¬ v 50
  c525 : v 26 ∨ v 51 ∨ v 28
  c526 : v 26 ∨ ¬ v 49 ∨ v 52
  c527 : v 26 ∨ ¬ v 49 ∨ ¬ v 50
  c528 : v 26 ∨ ¬ v 49 ∨ v 28
  c529 : v 26 ∨ v 27 ∨ v 52
  c530 : v 26 ∨ v 27 ∨ ¬ v 50
  c531 : v 26 ∨ v 27 ∨ v 28
  c540 : v 40 ∨ v 41 ∨ v 42
  c541 : v 55 ∨ v 56 ∨ v 57
  c542 : ¬ v 57 ∨ v 3
  c543 : ¬ v 55 ∨ ¬ v 44 ∨ v 3
  c544 : ¬ v 56 ∨ ¬ v 46 ∨ v 3
  c545 : ¬ v 57 ∨ v 15
  c546 : ¬ v 55 ∨ ¬ v 47 ∨ v 15
  c547 : ¬ v 56 ∨ ¬ v 48 ∨ v 15
  c548 : ¬ v 57 ∨ v 22
  c549 : ¬ v 55 ∨ ¬ v 49 ∨ v 22
  c550 : ¬ v 56 ∨ ¬ v 50 ∨ v 22
  c551 : ¬ v 57 ∨ v 29
  c552 : ¬ v 55 ∨ ¬ v 51 ∨ v 29
  c553 : ¬ v 56 ∨ ¬ v 52 ∨ v 29
  c557 : ¬ v 55 ∨ v 43
  c558 : ¬ v 56 ∨ v 45
  c559 : v 58 ∨ v 59 ∨ v 60
  c560 : ¬ v 60 ∨ v 2
  c561 : ¬ v 58 ∨ ¬ v 43 ∨ v 2
  c562 : ¬ v 59 ∨ ¬ v 45 ∨ v 2
  c563 : ¬ v 60 ∨ v 16
  c564 : ¬ v 58 ∨ ¬ v 47 ∨ v 16
  c565 : ¬ v 59 ∨ ¬ v 48 ∨ v 16
  c566 : ¬ v 60 ∨ v 23
  c567 : ¬ v 58 ∨ ¬ v 49 ∨ v 23
  c568 : ¬ v 59 ∨ ¬ v 50 ∨ v 23
  c569 : ¬ v 60 ∨ v 30
  c570 : ¬ v 58 ∨ ¬ v 51 ∨ v 30
  c571 : ¬ v 59 ∨ ¬ v 52 ∨ v 30
  c575 : ¬ v 58 ∨ v 44
  c576 : ¬ v 59 ∨ v 46
  c577 : v 61 ∨ v 62 ∨ v 63
  c578 : ¬ v 63 ∨ v 5
  c579 : ¬ v 61 ∨ ¬ v 43 ∨ v 5
  c580 : ¬ v 62 ∨ ¬ v 45 ∨ v 5
  c581 : ¬ v 63 ∨ v 6
  c582 : ¬ v 61 ∨ ¬ v 44 ∨ v 6
  c583 : ¬ v 62 ∨ ¬ v 46 ∨ v 6
  c584 : ¬ v 63 ∨ v 24
  c585 : ¬ v 61 ∨ ¬ v 49 ∨ v 24
  c586 : ¬ v 62 ∨ ¬ v 50 ∨ v 24
  c587 : ¬ v 63 ∨ v 31
  c588 : ¬ v 61 ∨ ¬ v 51 ∨ v 31
  c589 : ¬ v 62 ∨ ¬ v 52 ∨ v 31
  c593 : ¬ v 61 ∨ v 47
  c595 : v 64 ∨ v 65 ∨ v 66
  c596 : ¬ v 66 ∨ v 7
  c597 : ¬ v 64 ∨ ¬ v 43 ∨ v 7
  c598 : ¬ v 65 ∨ ¬ v 45 ∨ v 7

structure Input4 (v : Nat → Prop) : Prop where
  c599 : ¬ v 66 ∨ v 8
  c600 : ¬ v 64 ∨ ¬ v 44 ∨ v 8
  c601 : ¬ v 65 ∨ ¬ v 46 ∨ v 8
  c602 : ¬ v 66 ∨ v 18
  c603 : ¬ v 64 ∨ ¬ v 47 ∨ v 18
  c604 : ¬ v 65 ∨ ¬ v 48 ∨ v 18
  c605 : ¬ v 66 ∨ v 32
  c606 : ¬ v 64 ∨ ¬ v 51 ∨ v 32
  c607 : ¬ v 65 ∨ ¬ v 52 ∨ v 32
  c613 : v 67 ∨ v 68 ∨ v 69
  c614 : ¬ v 69 ∨ v 9
  c615 : ¬ v 67 ∨ ¬ v 43 ∨ v 9
  c616 : ¬ v 68 ∨ ¬ v 45 ∨ v 9
  c617 : ¬ v 69 ∨ v 10
  c618 : ¬ v 67 ∨ ¬ v 44 ∨ v 10
  c619 : ¬ v 68 ∨ ¬ v 46 ∨ v 10
  c620 : ¬ v 69 ∨ v 19
  c621 : ¬ v 67 ∨ ¬ v 47 ∨ v 19
  c622 : ¬ v 68 ∨ ¬ v 48 ∨ v 19
  c623 : ¬ v 69 ∨ v 26
  c624 : ¬ v 67 ∨ ¬ v 49 ∨ v 26
  c625 : ¬ v 68 ∨ ¬ v 50 ∨ v 26
  c626 : ¬ v 69 ∨ v 40
  c629 : ¬ v 67 ∨ v 51
  c630 : ¬ v 68 ∨ v 52

structure Inputs (v : Nat → Prop) : Prop where
  g0 : Input0 v
  g1 : Input1 v
  g2 : Input2 v
  g3 : Input3 v
  g4 : Input4 v

end Cached8101.FiveSixSeven
