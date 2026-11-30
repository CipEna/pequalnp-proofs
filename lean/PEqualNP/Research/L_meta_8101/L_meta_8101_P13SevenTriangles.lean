import PEqualNP.Research.L_meta_8101.L_meta_8101_P13SevenSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13TriangleBand
namespace Cached8101.Cross
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] near core pureSigns vertices
set_option maxHeartbeats 1400000
theorem TriangleFrame.fringeExact {c P L A B} (F:TriangleFrame c P L) (ap:A⊆sameColor c) (bp:B⊆sameColor (!c)) (pa:P⊆A) (lb:L⊆B)
    (aa:A.card=10) (bb:B.card=10) (e:edges A B=15) {Y} (ys:Y⊆B\L): edges P Y+Y.card=edges A Y:=by
  have matching:=F.squareMatching ap bp pa lb aa bb e
  have rem:edges (A\P) Y=Y.card:=by
    unfold edges;rw [Finset.sum_congr rfl (fun v vm=>matching.2 v (ys vm)),Finset.sum_const,smul_eq_mul,Nat.mul_one]
  have split:=splitShore pa Y
  omega
namespace BlockBudget
theorem sevenTrianglePlacement {K f S c D P L} (C:State K f S c 7 10 10 2 2 1 D) (e:edges (core K.A K.B c) (core K.A K.B (!c))=15)
    (F:TriangleFrame c P L) (pt:P⊆tagged f c) (lt:L⊆tagged f (!c)):
    (D=⟨9,2,2,2⟩ ∧ edges P (fringe K f (!c))=1 ∧ edges L (fringe K f c)=1) ∨
    (D=⟨10,2,2,1⟩ ∧ edges P (fringe K f (!c))=0 ∧ edges L (fringe K f c)=0):=by
  let A:=core K.A K.B c;let B:=core K.A K.B (!c)
  have ac:A⊆sameColor c:=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
  have bc:B⊆sameColor (!c):=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
  have ta:=taggedInCore C.owns C.prefers c
  have tb:=taggedInCore C.owns C.prefers (!c)
  have r:=F.fringeExact ac bc (pt.trans ta) (lt.trans tb) C.leftSize C.rightSize e (Y:=fringe K f (!c))
    (fun _ m=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp m).1,fun lm=>(Finset.mem_sdiff.mp m).2 (lt lm)⟩)
  have l:=F.flip.fringeExact bc (by simpa only [Bool.not_not] using ac) (lt.trans tb) (pt.trans ta) C.rightSize C.leftSize ((symmetric B A).trans e) (Y:=fringe K f c)
    (fun _ m=>Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp m).1,fun pm=>(Finset.mem_sdiff.mp m).2 (pt pm)⟩)
  have count (d) (sz:(core K.A K.B d).card=10):(fringe K f d).card=3:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore C.owns C.prefers d),sz,taggedCount C.owns,C.shared]
  rw [count _ C.leftSize] at l
  rw [count _ C.rightSize] at r
  have rs:=splitShore ta (fringe K f (!c))
  change (actual K f c).w+(actual K f c).y=edges A (fringe K f (!c)) at rs
  have ls:=splitShore tb (fringe K f c)
  rw [symmetric (core K.A K.B (!c)\tagged f (!c)) (fringe K f c),symmetric (tagged f (!c)) (fringe K f c)] at ls
  change (actual K f c).w+(actual K f c).x=edges B (fringe K f c) at ls
  rw [C.allocation] at rs ls
  have band:=taggedTriangleBand C.owns C.prefers F pt lt C.leftSize C.rightSize e
  rw [C.shared,C.allocation] at band
  have mem:=(sevenState C e).1
  have chk:sevenLeft.all (fun d=>decide (TripleBand 3 d → d=⟨9,2,2,2⟩ ∨ d=⟨10,2,2,1⟩))=true:=by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp chk D mem) band with h|h
  · subst D;exact Or.inl ⟨rfl,by change 2+2=_ at rs;omega,by change 2+2=_ at ls;omega⟩
  · subst D;exact Or.inr ⟨rfl,by change 1+2=_ at rs;omega,by change 1+2=_ at ls;omega⟩
end BlockBudget
end Cached8101.Cross
#print axioms Cached8101.Cross.BlockBudget.sevenTrianglePlacement

