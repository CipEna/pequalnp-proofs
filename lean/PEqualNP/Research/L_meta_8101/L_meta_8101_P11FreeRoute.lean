import PEqualNP.Research.L_meta_8101.L_meta_8101_P10JointProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P8AllCore
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 750000

/-- Choose the spare label on each tag after blocking the actual mate and
every unpaired opposite core vertex. Clear holders need not have chosen
that label themselves. -/
def FreeRoute (K : Candidate) (f : V→OperandId 20) (c : Bool) (R : ProfileRoute K f c) :=
  {lab : V→OperandId 20 //
    (∀p∈tagged f c,lab p∈freeFor K f c) ∧
    (∀p∈tagged f c,p∈vertices K.A K.B (lab p)) ∧
    (∀p∈tagged f c,∀q∈clearOf (core K.A K.B c) (fringe K f (!c)),
      q∈vertices K.A K.B (lab p) → q≠p → q∈near (R.toPacking.mate p)) ∧
    (∀p∈tagged f c,Disjoint (vertices K.A K.B (lab p)) (fringe K f (!c)))}
namespace FreeRoute
variable {K f c} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
abbrev label := F.val
abbrev labels := F.property.1
abbrev holds := F.property.2.1
abbrev clear := F.property.2.2.1
abbrev avoids := F.property.2.2.2
end FreeRoute

theorem blockedFreeRoute (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {c} (R : ProfileRoute K f c) : Nonempty (FreeRoute K f c R) := by
  classical
  let T:=tagged f c; let U:=fringe K f (!c)
  have ex (p : V) : ∃s, p∈T → s∈freeFor K f c ∧ p∈vertices K.A K.B s ∧
      (∀q∈clearOf (core K.A K.B c) U,q∈vertices K.A K.B s → q≠p → q∈near (R.toPacking.mate p)) ∧
      Disjoint (vertices K.A K.B s) U:=by
    by_cases pt : p∈T
    · let m:=R.toPacking.mate p
      have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
      have mt:=R.toPacking.mates p pt
      have mc:=mem_sameColor.mp (Finset.mem_filter.mp mt).1
      have diff : ∀l∈insert m U,color l≠color p:=by
        intro l hl col
        have lc : color l=(!c):=by
          rcases Finset.mem_insert.mp hl with rfl|u
          · exact mc
          · exact (coreMem.mp (Finset.mem_sdiff.mp u).1).1
        exact negFlip c (lc.symm.trans (col.trans pc))
      obtain ⟨s,sp,dis,loc⟩:=backup K.disjoint K.width K.covers p (insert m U) diff
      have nf : s≠f p:=by
        intro eq
        have me : m∈vertices K.A K.B s:=by rw [eq,←R.same p pt]; exact (ho m).1
        exact Finset.disjoint_left.mp dis me (Finset.mem_insert_self ..)
      have ps:=mem_positions.mp sp
      have free : s∈freeFor K f c:=by
        rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ps nf) with ok|owned
        · exact ok
        · obtain ⟨u,um,eq⟩:=Finset.mem_image.mp owned
          exact (Finset.disjoint_left.mp dis (eq ▸ (ho u).1) (Finset.mem_insert_of_mem um)).elim
      refine ⟨s,fun _ => ⟨free,ps,?_,Finset.disjoint_left.mpr (fun _ mem um => Finset.disjoint_left.mp dis mem (Finset.mem_insert_of_mem um))⟩⟩
      intro q qm hit ne
      obtain ⟨qa,qclear⟩:=Finset.mem_sdiff.mp qm
      obtain ⟨l,lm,adj⟩:=loc q hit ((coreMem.mp qa).1.trans pc.symm) ne
      rcases Finset.mem_insert.mp lm with rfl|inU
      · exact near_mem.mpr adj.symm
      · exact (qclear (Finset.mem_biUnion.mpr ⟨l,inU,near_mem.mpr adj.symm⟩)).elim
    · exact ⟨(0,false),fun h => (pt h).elim⟩
  choose lab h using ex
  exact ⟨⟨lab,fun _ pt => (h _ pt).1,fun _ pt => (h _ pt).2.1,fun _ pt => (h _ pt).2.2.1,fun _ pt => (h _ pt).2.2.2⟩⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.blockedFreeRoute

