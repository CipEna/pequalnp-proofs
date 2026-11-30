import PEqualNP.Research.L_meta_8101.L_meta_8101_P19CommonHolder
namespace Cached8101.Cross.BlockBudget.Owner19
open FreeRoute (G B)
attribute [local irreducible] vertices near
set_option maxHeartbeats 1200000

private theorem outsideSupport {A U T H:Finset V} (sub:T⊆U)
    (cov:H⊆T.biUnion fun v=>A.filter fun y=>y∈near v):
    H.card+(depth A U 1 \ T).card≤edges A U:=by
  classical
  have served:H.card≤∑v∈T,degree A v:=(Finset.card_le_card cov).trans Finset.card_biUnion_le
  let Z:=depth A U 1 \ T
  have rest:Z⊆U \ T:=by
    intro v vm
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp vm).1).1,(Finset.mem_sdiff.mp vm).2⟩
  have one:Z.card≤∑v∈Z,degree A v:=by
    simpa using Finset.sum_le_sum (s:=Z) (fun v vm=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp vm).1).2)
  have remaining:=one.trans (Finset.sum_le_sum_of_subset (f:=degree A) rest)
  have split:=Finset.sum_sdiff (f:=degree A) sub
  change (∑v∈U \ T,degree A v)+(∑v∈T,degree A v)=edges A U at split
  change H.card+Z.card≤edges A U
  omega

/-- A cover of the possible backup groups bounds distinct holders of all owned signs
in Q at once. Eligible backups must avoid the entire opposite fringe, and the test
center can be either another clear fringe vertex or a clear tag. -/
theorem collectiveBackupCost {K f c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) {A U Q T:Finset V}
    (opposite:∀y∈A,color y≠c) (qs:Q⊆fringe K f c) (sub:T⊆U)
    (hit:∀q∈Q,∀s∈freeFor K f c,q∈vertices K.A K.B s →
      Disjoint (vertices K.A K.B s) (fringe K f (!c)) →
      ∃v∈T,v∈(G K f c s∪B K f c s).erase q):
    (A∩Q.biUnion fun q=>vertices K.A K.B (f q)).card+
      (depth A U 1 \ T).card≤edges A U:=by
  apply outsideSupport sub
  intro y ym
  obtain ⟨ya,yq⟩:=Finset.mem_inter.mp ym
  obtain ⟨q,qq,yh⟩:=Finset.mem_biUnion.mp yq
  obtain ⟨s,free,held,disj,line⟩:=Fringe18.witness K ho pref (qs qq) yh (opposite y ya)
  obtain ⟨v,vt,vs⟩:=hit q qq s free held (disj.mono_right (Finset.subset_insert _ _))
  exact Finset.mem_biUnion.mpr ⟨v,vt,Finset.mem_filter.mpr
    ⟨ya,near_mem.mpr (near_mem.mp (line vs)).symm⟩⟩

/-- For tag centers and opposite tagged holders this gives a tag-to-tag price,
with no restriction on the sizes of the cores or the numbers of signs. -/
theorem collectivePencils {K f c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) {Q T:Finset V}
    (qs:Q⊆fringe K f c) (sub:T⊆tagged f c)
    (hit:∀q∈Q,∀s∈freeFor K f c,q∈vertices K.A K.B s →
      Disjoint (vertices K.A K.B s) (fringe K f (!c)) → ∃v∈T,v∈G K f c s):
    (Q.biUnion fun q=>tagHeld K f (!c) (f q)).card+
      (depth (tagged f (!c)) (tagged f c) 1 \ T).card≤(actual K f c).z:=by
  classical
  let A:=tagged f (!c)
  have opp:∀y∈A,color y≠c:=by
    intro y ym h
    exact negFlip c ((mem_sameColor.mp (Finset.mem_filter.mp ym).1).symm.trans h)
  have charge:=collectiveBackupCost ho pref opp qs sub (by
    intro q qq s sm hold disj
    obtain ⟨v,vt,vs⟩:=hit q qq s sm hold disj
    have ne:v≠q:=fun e=>(Finset.mem_sdiff.mp (qs qq)).2 (e ▸ FreeRoute.taggedClearMem vs)
    exact ⟨v,vt,Finset.mem_erase.mpr ⟨ne,Finset.mem_union_left _ vs⟩⟩)
  have le:(Q.biUnion fun q=>tagHeld K f (!c) (f q))⊆A∩Q.biUnion fun q=>vertices K.A K.B (f q):=by
    intro y ym
    obtain ⟨q,qq,held⟩:=Finset.mem_biUnion.mp ym
    obtain ⟨tag,ys⟩:=Finset.mem_inter.mp held
    exact Finset.mem_inter.mpr ⟨tag,Finset.mem_biUnion.mpr ⟨q,qq,ys⟩⟩
  exact (Nat.add_le_add_right (Finset.card_le_card le) _).trans (charge.trans_eq (symmetric _ _))
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.collectiveBackupCost
#print axioms Cached8101.Cross.BlockBudget.Owner19.collectivePencils
