import PEqualNP.Research.L_meta_8101.L_meta_8101_P19CollectivePencils
namespace Cached8101.Cross.BlockBudget.Owner19
open FreeRoute (G B)
attribute [local irreducible] vertices near
set_option maxHeartbeats 1200000

/-- For each opposite vertex choose its strongest owned-sign witness. Each valid
backup must contain enough distinct test centers. Their numbers may differ by
vertex; summing the prices counts each tagged or fringe incidence at most once. -/
theorem weightedBackupCost {K f c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) {A U T:Finset V}
    (opposite:∀y∈A,color y≠c) (sub:T⊆U) (price:V→Nat)
    (priced:∀y∈A,0<price y → ∃q∈fringe K f c,y∈vertices K.A K.B (f q) ∧
      ∀s∈freeFor K f c,q∈vertices K.A K.B s →
        Disjoint (vertices K.A K.B s) (insert y (fringe K f (!c))) →
        price y≤(((G K f c s∪B K f c s).erase q)∩T).card):
    (∑y∈A,price y)+(depth A U 1 \ T).card≤edges A U:=by
  classical
  have localPrice:∀y∈A,price y≤degree T y:=by
    intro y ya
    by_cases positive:0<price y
    · obtain ⟨q,fringeQ,yh,threshold⟩:=priced y ya positive
      obtain ⟨s,free,held,disj,line⟩:=Fringe18.witness K ho pref fringeQ yh (opposite y ya)
      apply (threshold s free held disj).trans
      apply Finset.card_le_card
      intro v vm
      obtain ⟨valid,vt⟩:=Finset.mem_inter.mp vm
      exact Finset.mem_filter.mpr ⟨vt,line valid⟩
    · omega
  have total: (∑y∈A,price y)≤edges A T:=(Finset.sum_le_sum localPrice).trans_eq (symmetric T A)
  let Z:=depth A U 1 \ T
  have rest:Z⊆U \ T:=by
    intro v vm
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp vm).1).1,(Finset.mem_sdiff.mp vm).2⟩
  have one:Z.card≤∑v∈Z,degree A v:=by
    simpa using Finset.sum_le_sum (s:=Z) (fun v vm=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp vm).1).2)
  have remaining:=one.trans (Finset.sum_le_sum_of_subset (f:=degree A) rest)
  have split:=Finset.sum_sdiff (f:=degree A) sub
  change (∑v∈U \ T,degree A v)+edges A T=edges A U at split
  change (∑y∈A,price y)+Z.card≤edges A U
  omega

/-- All prices up to the number of test centers backed by at least one actual
owned sign, uniformly over every backup still available against this opponent. -/
noncomputable def priceOptions (K:Candidate) (f:V→OperandId 20) (c:Bool)
    (T:Finset V) (y:V):Finset Nat:=by
  classical
  exact (Finset.range (T.card+1)).filter fun d=>
    ∃q∈fringe K f c,y∈vertices K.A K.B (f q) ∧
      ∀s∈freeFor K f c,q∈vertices K.A K.B s →
        Disjoint (vertices K.A K.B s) (insert y (fringe K f (!c))) →
        d≤(((G K f c s∪B K f c s).erase q)∩T).card

noncomputable def backupPrice (K:Candidate) (f:V→OperandId 20) (c:Bool)
    (T:Finset V) (y:V):Nat:=by
  classical
  let options:=priceOptions K f c T y
  exact if nonempty:options.Nonempty then options.max' nonempty else 0

theorem canonicalBackupCost {K f c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) {A U T:Finset V}
    (opposite:∀y∈A,color y≠c) (sub:T⊆U):
    (∑y∈A,backupPrice K f c T y)+(depth A U 1 \ T).card≤edges A U:=by
  classical
  apply weightedBackupCost ho pref opposite sub
  intro y _ positive
  by_cases nonempty:(priceOptions K f c T y).Nonempty
  · have mem:backupPrice K f c T y∈priceOptions K f c T y:=by
      simp only [backupPrice,dite_eq_left nonempty]
      exact Finset.max'_mem _ nonempty
    exact (Finset.mem_filter.mp mem).2
  · simp [backupPrice,nonempty] at positive
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.weightedBackupCost
#print axioms Cached8101.Cross.BlockBudget.Owner19.canonicalBackupCost
