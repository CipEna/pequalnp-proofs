import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FringeCapacity
namespace Cached8101.Cross.Aligned19
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000

/-- Keep a primary assignment whenever its sign is pure. Its full localization already
implies the backup obligations and its opposite-shore blocker set is empty. -/
theorem chooseAligned {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c):∃F:FreeRoute K f c R,∀p∈tagged f c,
    R.toPacking.label p∈pureSigns K f c → F.label p=R.toPacking.label p:=by
  classical
  obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  let lab:=fun p=>if R.toPacking.label p∈pureSigns K f c then R.toPacking.label p else F.label p
  have pos (p) (pt:p∈tagged f c):lab p∈freeFor K f c:=by
    dsimp [lab];split
    · exact pureSubsetFree ‹_›
    · exact F.labels p pt
  have hold (p) (pt:p∈tagged f c):p∈vertices K.A K.B (lab p):=by
    dsimp [lab];split
    · exact R.holds p pt
    · exact F.holds p pt
  have loc (p) (pt:p∈tagged f c) (q) (qc:q∈clearOf (core K.A K.B c) (fringe K f (!c)))
      (qh:q∈vertices K.A K.B (lab p)) (ne:q≠p):q∈near (R.toPacking.mate p):=by
    by_cases yes:R.toPacking.label p∈pureSigns K f c
    · rw [show lab p=R.toPacking.label p from if_pos yes] at qh
      exact R.localize p pt q (Finset.mem_inter.mpr ⟨qh,mem_sameColor.mpr (coreMem.mp (Finset.mem_sdiff.mp qc).1).1⟩) ne
    · rw [show lab p=F.label p from if_neg yes] at qh
      exact F.clear p pt q qc qh ne
  have avoids (p) (pt:p∈tagged f c):Disjoint (vertices K.A K.B (lab p)) (fringe K f (!c)):=by
    by_cases yes:R.toPacking.label p∈pureSigns K f c
    · rw [show lab p=R.toPacking.label p from if_pos yes]
      apply Finset.disjoint_left.mpr;intro q held fr
      have hp:=yes
      unfold pureSigns at hp
      have cq:=mem_sameColor.mp ((Finset.mem_filter.mp hp).2.2 held)
      have op:color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp fr).1).1
      exact negFlip c (op.symm.trans cq)
    · rw [show lab p=F.label p from if_neg yes];exact F.avoids p pt
  exact ⟨⟨lab,pos,hold,loc,avoids⟩,fun p _ yes=>if_pos yes⟩

def Agrees {K f c} (R:ProfileRoute K f c) (F:FreeRoute K f c R):Prop:=
  ∀p∈tagged f c,R.toPacking.label p∈pureSigns K f c → F.label p=R.toPacking.label p

theorem primarySubset {K f c s} {R:ProfileRoute K f c} {F:FreeRoute K f c R}
    (agree:Agrees R F) (pure:s∈pureSigns K f c):R.toPacking.group s⊆F.group s:=by
  intro p pm;obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pm
  exact Finset.mem_filter.mpr ⟨pt,(agree p pt (eq ▸ pure)).trans eq⟩
end Cached8101.Cross.Aligned19
#print axioms Cached8101.Cross.Aligned19.chooseAligned
