import PEqualNP.Research.L_meta_8101.L_meta_8101_P19WeightedBackupCost
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1100000

/-- Distinct signed positions, eligible before a specific opposite holder is chosen. -/
noncomputable def eligible (K:Candidate) (f:V→OperandId 20) (c:Bool) (p:V):Finset (OperandId 20):=by
  classical
  exact (freeFor K f c).filter fun s=>p∈vertices K.A K.B s ∧
    Disjoint (vertices K.A K.B s) (fringe K f (!c))

/-- Applies to a tagged or a fringe owner and every opposite holder of its sign. -/
theorem ownerWitness {K f c p y} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (pc:color p=c) (yh:y∈vertices K.A K.B (f p))
    (yc:color y≠c):
    ∃s∈eligible K f c p,y∉vertices K.A K.B s ∧
      ∀v∈clearOf (core K.A K.B c) (fringe K f (!c)),v∈vertices K.A K.B s → v≠p → v∈near y:=by
  classical
  let U:=fringe K f (!c)
  have colors:∀v∈insert y U,color v≠color p:=by
    intro v vm;rw [pc]
    rcases Finset.mem_insert.mp vm with rfl|u;exact yc
    exact fun eq=>negFlip c ((coreMem.mp (Finset.mem_sdiff.mp u).1).1.symm.trans eq)
  obtain ⟨s,sp,ds,localize⟩:=backup K.disjoint K.width K.covers p (insert y U) colors
  have ph:=mem_positions.mp sp
  have ne:s≠f p:=fun eq=>Finset.disjoint_left.mp ds (eq ▸ yh) (Finset.mem_insert_self ..)
  have free:s∈freeFor K f c:=by
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ph ne) with yes|owned
    · exact yes
    obtain ⟨v,vm,ev⟩:=Finset.mem_image.mp owned
    exact (Finset.disjoint_left.mp ds (ev ▸ (ho v).1) (Finset.mem_insert_of_mem vm)).elim
  refine ⟨s,Finset.mem_filter.mpr ⟨free,ph,ds.mono_right (Finset.subset_insert _ _)⟩,
    fun h=>Finset.disjoint_left.mp ds h (Finset.mem_insert_self ..),?_⟩
  intro v vm vh different
  obtain ⟨base,clear⟩:=Finset.mem_sdiff.mp vm
  obtain ⟨w,wm,hit⟩:=localize v vh ((coreMem.mp base).1.trans pc.symm) different
  rcases Finset.mem_insert.mp wm with rfl|u
  · exact near_mem.mpr hit.symm
  · exact (clear (Finset.mem_biUnion.mpr ⟨_,u,near_mem.mpr hit.symm⟩)).elim

theorem forcedHolder {K f c p y v} (ho:∀x,Owns K.A K.B x (f x))
    (pref:PrefersSingles K.A K.B f) (pc:color p=c) (yh:y∈vertices K.A K.B (f p))
    (yc:color y≠c) (vc:v∈clearOf (core K.A K.B c) (fringe K f (!c))) (ne:v≠p)
    (all:∀s∈eligible K f c p,y∉vertices K.A K.B s → v∈vertices K.A K.B s):v∈near y:=by
  obtain ⟨s,eligible,absent,force⟩:=ownerWitness ho pref pc yh yc
  exact force v vc (all s eligible absent) ne
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.forcedHolder
