import PEqualNP.Research.L_meta_8101.L_meta_8101_P17CleanTwelve
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core coreMem taggedInCore)
open FreeRoute (G B)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000

/-- Block the opposite fringe and an arbitrary opposite holder of the fringe vertex's own sign. -/
theorem witness (K:Candidate) {f c p y} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (pu:p∈fringe K f c)
    (yh:y∈vertices K.A K.B (f p)) (yc:color y≠c):
    ∃s∈freeFor K f c,p∈vertices K.A K.B s ∧
      Disjoint (vertices K.A K.B s) (insert y (fringe K f (!c))) ∧
      (G K f c s∪B K f c s).erase p ⊆ near y:=by
  classical
  let U:=fringe K f (!c)
  have pc:color p=c:=(coreMem.mp (Finset.mem_sdiff.mp pu).1).1
  have colors:∀q∈insert y U,color q≠color p:=by
    intro q qm
    rcases Finset.mem_insert.mp qm with rfl|u
    · simpa only [pc] using yc
    · have qc:color q=(!c):=(coreMem.mp (Finset.mem_sdiff.mp u).1).1
      intro bad;exact negFlip c (qc.symm.trans (bad.trans pc))
  obtain ⟨s,sp,ds,localize⟩:=backup K.disjoint K.width K.covers p (insert y U) colors
  have ph:=mem_positions.mp sp
  have ne:s≠f p:=fun eq=>Finset.disjoint_left.mp ds (eq ▸ yh) (Finset.mem_insert_self ..)
  have free:s∈freeFor K f c:=by
    rcases Finset.mem_union.mp (backupSignDestination K ho pref pc ph ne) with yes|other
    · exact yes
    obtain ⟨v,vm,ve⟩:=Finset.mem_image.mp other
    exact (Finset.disjoint_left.mp ds (ve ▸ (ho v).1) (Finset.mem_insert_of_mem vm)).elim
  refine ⟨s,free,ph,ds,?_⟩
  intro q qm;obtain ⟨qp,mem⟩:=Finset.mem_erase.mp qm
  have eq:color q=c ∧ q∈vertices K.A K.B s ∧ q∉U.biUnion near:=by
    rcases Finset.mem_union.mp mem with h|h
    · obtain ⟨m,clear⟩:=Finset.mem_sdiff.mp h;obtain ⟨qt,qs⟩:=Finset.mem_inter.mp m
      exact ⟨mem_sameColor.mp (Finset.mem_filter.mp qt).1,qs,clear⟩
    · obtain ⟨m,clear⟩:=Finset.mem_sdiff.mp h;obtain ⟨qu,qs⟩:=Finset.mem_inter.mp m
      exact ⟨(coreMem.mp (Finset.mem_sdiff.mp qu).1).1,qs,clear⟩
  obtain ⟨v,vm,adj⟩:=localize q eq.2.1 (eq.1.trans pc.symm) qp
  rcases Finset.mem_insert.mp vm with rfl|u
  · exact near_mem.mpr adj.symm
  · exact (eq.2.2 (Finset.mem_biUnion.mpr ⟨v,u,near_mem.mpr adj.symm⟩)).elim

theorem tagSubset {K f c s p y} (pu:p∈fringe K f c)
    (line:(G K f c s∪B K f c s).erase p ⊆ near y):G K f c s⊆near y:=by
  intro q qm
  have qp:q≠p:=fun eq=>(Finset.mem_sdiff.mp pu).2 (eq ▸ FreeRoute.taggedClearMem qm)
  exact line (Finset.mem_erase.mpr ⟨qp,Finset.mem_union_left _ qm⟩)

theorem pencilLimit {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {s y}
    (has:2≤F.t s) (inside:G K f c s⊆near y):FreeRoute.g K f c s≤2:=by
  classical
  have big:1<(F.group s).card:=has
  obtain ⟨p,pm,q,qm,ne⟩:=Finset.one_lt_card.mp big
  have unique:R.toPacking.mate p≠R.toPacking.mate q:=fun eq=>ne (R.toPacking.unique
    (Finset.mem_filter.mp pm).1 (Finset.mem_filter.mp qm).1 eq)
  have ex:∃v∈F.group s,R.toPacking.mate v≠y:=by
    by_cases py:R.toPacking.mate p=y
    · exact ⟨q,qm,fun qy=>unique (py.trans qy.symm)⟩
    · exact ⟨p,pm,py⟩
  obtain ⟨v,vm,diff⟩:=ex
  let X:=G K f c s
  have sub:X.erase v ⊆ near (R.toPacking.mate v)∩near y:=by
    intro a am;obtain ⟨av,ax⟩:=Finset.mem_erase.mp am
    exact Finset.mem_inter.mpr ⟨F.forces ho pref vm (Finset.mem_union_left _ ax) av,inside ax⟩
  have le:=(Finset.card_le_card sub).trans (commonSmall _ _ diff)
  change X.card≤2
  by_cases vx:v∈X
  · have z:=Finset.card_erase_add_one vx;omega
  · rw [Finset.erase_eq_of_notMem vx] at le;omega

theorem coveredWeak {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) {p} (pu:p∈fringe K f c):
    ∃s∈freeFor K f c,p∈vertices K.A K.B s ∧ (F.t s≤1 ∨ FreeRoute.g K f c s≤2):=by
  obtain ⟨y,yh,yc⟩:=otherOnOwned ho (Finset.mem_sdiff.mp pu).1
  obtain ⟨s,sp,ps,_,line⟩:=witness K ho pref pu yh yc
  exact ⟨s,sp,ps,or_iff_not_imp_left.mpr fun more=>pencilLimit F ho pref (by omega) (tagSubset pu line)⟩

theorem noIsolated {K:Candidate} {f c} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (p:(pureSigns K f c).card=2)
    (nil:(mixed K f c).card=0) (alloc:actual K f c=SqBare17.isolated):False:=by
  classical
  have uc:(fringe K f c).card=3:=by
    unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),a,taggedCount ho,k]
  obtain ⟨u,um⟩:=Finset.card_pos.mp (show 0<(fringe K f c).card by omega)
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  obtain ⟨s,free,_,weak⟩:=coveredWeak F ho pref um
  have pure:s∈pureSigns K f c:=by
    by_contra no;have bad:s∈mixed K f c:=Finset.mem_sdiff.mpr ⟨free,no⟩
    rw [Finset.card_eq_zero.mp nil] at bad;exact Finset.notMem_empty _ bad
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp p
  obtain ⟨rr,ss,both⟩:=SqBare17.pairData ho pref k a ij pair nil alloc R F
  obtain ⟨fi,fj⟩:=SqBare17.actualTriples rr ss both
  have fs:Bare16.pureBack F s=SqBare17.fullTriple:=by
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at pure
    rcases pure with rfl|rfl;exact fi;exact fj
  have t:F.t s=3:=congrArg Bare16.BRow.t fs
  have g:FreeRoute.g K f c s=3:=congrArg Bare16.BRow.g fs
  omega
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.noIsolated
