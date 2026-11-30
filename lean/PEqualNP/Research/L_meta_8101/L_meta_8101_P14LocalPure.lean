import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Anchor
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] vertices near core pureSigns
set_option maxHeartbeats 900000

noncomputable def heldFringe (K:Candidate) (f:V→OperandId 20) (c:Bool) (p:V):=
  (fringe K f (!c)).filter fun y=>p∈vertices K.A K.B (f y)

/-- Every chosen sign is an actual pure operand. Extra opposite blockers
may depend on the requesting tag, so an unused mixed sign costs no blocker. -/
def LocalPureRoute (K:Candidate) (f:V→OperandId 20) (c:Bool) (R:ProfileRoute K f c) (H:V→Finset V) :=
  {lab:V→OperandId 20 //
  (∀q∈core K.A K.B c,lab q∈pureSigns K f c) ∧
  (∀q∈core K.A K.B c,q∈vertices K.A K.B (lab q)) ∧
  (∀p∈tagged f c,∀q∈clearOf (core K.A K.B c) (H p ∪ heldFringe K f c p),
    q∈vertices K.A K.B (lab p) → q≠p → q∈near (R.toPacking.mate p))}
namespace LocalPureRoute
variable {K f c} {R:ProfileRoute K f c} {H} (G:LocalPureRoute K f c R H)
abbrev lab:=G.val
abbrev pure:=G.property.1
abbrev holds:=G.property.2.1
abbrev route:=G.property.2.2
end LocalPureRoute

theorem localPureEscape (K:Candidate) {f c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (R:ProfileRoute K f c) (H:V→Finset V)
    (opp:∀p∈tagged f c,H p⊆sameColor (!c))
    (hits:∀p∈tagged f c,∀s∈mixed K f c,p∈vertices K.A K.B s →
      ∃y∈H p,y∈vertices K.A K.B s) : Nonempty (LocalPureRoute K f c R H):=by
  classical
  let T:=tagged f c
  let U:=fun p=>heldFringe K f c p
  let A:=core K.A K.B c
  have ex (p:V):∃s,(p∈A → s∈pureSigns K f c ∧ p∈vertices K.A K.B s) ∧
      (p∈T → ∀q∈clearOf A (H p ∪ U p),q∈vertices K.A K.B s → q≠p → q∈near (R.toPacking.mate p)):=by
    by_cases pt:p∈T
    · let m:=R.toPacking.mate p
      have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
      have mc:=mem_sameColor.mp (Finset.mem_filter.mp (R.toPacking.mates p pt)).1
      have diff:∀l∈insert m (H p ∪ U p),color l≠color p:=by
        intro l hl col
        have lc:color l=(!c):=by
          rcases Finset.mem_insert.mp hl with rfl|o
          · exact mc
          rcases Finset.mem_union.mp o with b|u
          · exact mem_sameColor.mp (opp p pt b)
          · exact (coreMem.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp u).1).1).1
        exact negFlip c (lc.symm.trans (col.trans pc))
      obtain ⟨s,sp,dis,loc⟩:=backup K.disjoint K.width K.covers p _ diff
      have ps:=mem_positions.mp sp
      have nf:s≠f p:=by
        intro eq
        have me:m∈vertices K.A K.B s:=by rw [eq,←R.same p pt];exact (ho m).1
        exact Finset.disjoint_left.mp dis me (Finset.mem_insert_self ..)
      have free:s∈freeFor K f c:=by
        rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ps nf) with ok|owned
        · exact ok
        obtain ⟨u,um,eq⟩:=Finset.mem_image.mp owned
        exact (Finset.disjoint_left.mp dis (eq ▸ (ho u).1)
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨um,eq ▸ ps⟩)))).elim
      have pure:s∈pureSigns K f c:=by
        by_contra no
        obtain ⟨y,ym,hit⟩:=hits p pt s (Finset.mem_sdiff.mpr ⟨free,no⟩) ps
        exact Finset.disjoint_left.mp dis hit (Finset.mem_insert_of_mem (Finset.mem_union_left _ ym))
      refine ⟨s,fun _=>⟨pure,ps⟩,?_⟩
      intro _ q qm hit ne
      obtain ⟨qa,qclear⟩:=Finset.mem_sdiff.mp qm
      obtain ⟨l,lm,adj⟩:=loc q hit ((coreMem.mp qa).1.trans pc.symm) ne
      rcases Finset.mem_insert.mp lm with rfl|lU
      · exact near_mem.mpr adj.symm
      · exact (qclear (Finset.mem_biUnion.mpr ⟨l,lU,near_mem.mpr adj.symm⟩)).elim
    · by_cases pa:p∈A
      · obtain ⟨s,sm,_,ps⟩:=corePureSign K ho pa
        exact ⟨s,fun _=>⟨sm,(Finset.mem_inter.mp ps).1⟩,fun h=>(pt h).elim⟩
      · exact ⟨(0,false),fun h=>(pa h).elim,fun h=>(pt h).elim⟩
  choose lab h using ex
  exact ⟨⟨lab,fun q qc=>((h q).1 qc).1,fun q qc=>((h q).1 qc).2,fun p pt=>(h p).2 pt⟩⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.localPureEscape
