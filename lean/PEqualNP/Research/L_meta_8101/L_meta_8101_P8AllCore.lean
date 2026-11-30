import PEqualNP.Research.L_meta_8101.L_meta_8101_P8GuardBudget
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 600000
/-- A single label for each core vertex. Even a tag lying on a pencil
which was removed still constrains every surviving vertex of its label. -/
theorem allCoreLabel (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c : Bool) :
    ∃s : V→OperandId 20,
      (∀p∈core K.A K.B c,s p∈freeFor K f c ∧ p∈vertices K.A K.B (s p)) ∧
      ∀p∈tagged f c,∀m∈tagged f (!c),f m=f p → ∀q∈core K.A K.B c,
        (∀u∈unpairedVertices K f c,q∉near u) → s p=s q → q≠p → q∈near m := by
  classical
  let U:=unpairedVertices K f c
  have ex (p : V) : ∃s, (p∈core K.A K.B c → s∈freeFor K f c ∧ p∈vertices K.A K.B s) ∧
      (p∈tagged f c → ∀m∈tagged f (!c),f m=f p → ∀q∈core K.A K.B c,
        (∀u∈U,q∉near u) → q∈vertices K.A K.B s → q≠p → q∈near m) := by
    by_cases pt : p∈tagged f c
    · have pc := mem_sameColor.mp (Finset.mem_filter.mp pt).1
      obtain ⟨m,mc,mp,_⟩:=tagPartner ho pt
      have op : ∀y∈insert m U,color y≠color p := by
        intro y ym eq
        have col : color y=(!c) := by
          rcases Finset.mem_insert.mp ym with rfl|h
          · exact mc
          · exact (coreMem.mp (Finset.mem_sdiff.mp h).1).1
        exact negFlip c (col.symm.trans (eq.trans pc))
      obtain ⟨s,sp,dis,loc⟩:=backup K.disjoint K.width K.covers p (insert m U) op
      have ps:=mem_positions.mp sp
      have nf : s≠f p:=fun eq => Finset.disjoint_left.mp dis (eq ▸ mp ▸ (ho m).1) (Finset.mem_insert_self ..)
      have free : s∈freeFor K f c := by
        rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ps nf) with fr|owner
        · exact fr
        · obtain ⟨u,um,us⟩:=Finset.mem_image.mp owner
          exact (Finset.disjoint_left.mp dis (us ▸ (ho u).1) (Finset.mem_insert_of_mem um)).elim
      refine ⟨s,fun _ => ⟨free,ps⟩,?_⟩
      intro _ n nt np q qd clear hit ne
      have eq:=sameOwnerInjective ho (mc.trans (mem_sameColor.mp (Finset.mem_filter.mp nt).1).symm) (mp.trans np.symm)
      obtain ⟨y,ym,adj⟩:=loc q hit ((coreMem.mp qd).1.trans pc.symm) ne
      rcases Finset.mem_insert.mp ym with rfl|h
      · exact eq ▸ near_mem.mpr adj.symm
      · exact (clear y h (near_mem.mpr adj.symm)).elim
    · by_cases pd : p∈core K.A K.B c
      · obtain ⟨s,_,fr,pm⟩:=corePureSign K ho pd
        exact ⟨s,fun _ => ⟨fr,(Finset.mem_inter.mp pm).1⟩,fun t => (pt t).elim⟩
      · exact ⟨(0,false),fun h => (pd h).elim,fun t => (pt t).elim⟩
  choose s spec using ex
  exact ⟨s,fun p pm => (spec p).1 pm,fun p pt m mt mp q qd clear eq ne =>
    (spec p).2 pt m mt mp q qd clear (eq ▸ ((spec q).1 qd).2) ne⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.allCoreLabel
