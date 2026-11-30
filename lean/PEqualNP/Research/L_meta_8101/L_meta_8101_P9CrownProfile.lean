import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Crown
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core
set_option maxHeartbeats 850000
theorem crownProfile (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (k : (paired f).card=9) :
    let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    (∀p∈tagged f (!c),1≤degree A p) ∧
      ((frequency A B 0=0 ∧ frequency A B 2=3 ∧ (wrong A B 1).card=3) ∨
       (frequency A B 0=1 ∧ frequency A B 2=4 ∧ (wrong A B 1).card=5)) := by
  classical
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  let T:=tagged f (!c)
  have tc : T.card=9:=(taggedCount ho _).trans k
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (SixCore.coreMem.mp h).1
  obtain ⟨U,D,sz,th,tw,_⟩:=exactBoundaryCrown K ho pref a b e k
  let L:=U.filter (fun s => (D.group s).card=2)
  let R:=U.filter (fun s => (D.group s).card=3)
  have apart : Disjoint L R:=Finset.disjoint_left.mpr (fun s sl sr => by
    have l:=(Finset.mem_filter.mp sl).2; have r:=(Finset.mem_filter.mp sr).2; omega)
  have union : L∪R=U:=by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint apart,sz]; change 4≤(U.filter _).card+(U.filter _).card; omega
  have pos (p) (pt : p∈T) : 1≤degree A p:=by
    have sl : D.label p∈L∪R:=union.ge (D.labels _ pt)
    have pg : p∈D.group (D.label p):=Finset.mem_filter.mpr ⟨pt,rfl⟩
    have lo:=D.groupIn pg
    have upper:=Packing.degreeMono (taggedInCore ho pref c) p
    change degree (tagged f c) p≤degree A p at upper
    rcases Finset.mem_union.mp sl with g|g <;> have h:=(Finset.mem_filter.mp g).2 <;> omega
  have mb : T⊆B:=taggedInCore ho pref (!c)
  have sub : B.filter (fun p => degree A p=0)⊆B \ T := by
    intro p pg; obtain ⟨pb,deg⟩:=Finset.mem_filter.mp pg
    exact Finset.mem_sdiff.mpr ⟨pb,fun pt => by have h:=pos p pt; omega⟩
  have zero:=Finset.card_le_card sub; rw [Finset.card_sdiff_of_subset mb,tc,b] at zero
  change frequency A B 0≤1 at zero
  have cap:=(thirteenProfile ap bp a b e).inside
  have split (y) (ym : y∈B) : (if degree A y%2≠1 then 1 else 0)=(if degree A y=0 then 1 else 0)+(if degree A y=2 then 1 else 0) := by
    have h:=cap _ ym; interval_cases k : degree A y <;> decide
  have eq:=Finset.sum_congr rfl split
  rw [Finset.sum_add_distrib,←Finset.card_filter,←Finset.card_filter,←Finset.card_filter] at eq
  change (wrong A B 1).card=frequency A B 0+frequency A B 2 at eq
  have vals (y) (ym : y∈B) : degree A y+(if degree A y=0 then 1 else 0)=1+(if degree A y=2 then 1 else 0) := by
    have h:=cap _ ym; interval_cases k : degree A y <;> decide
  have m:=Finset.sum_congr rfl vals
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.card_filter,←Finset.card_filter,Finset.sum_const,smul_eq_mul] at m
  change edges A B+frequency A B 0=B.card*1+frequency A B 2 at m
  change edges A B=13 at e; change B.card=10 at b
  refine ⟨pos,?_⟩
  change (frequency A B 0=0 ∧ frequency A B 2=3 ∧ (wrong A B 1).card=3) ∨ (frequency A B 0=1 ∧ frequency A B 2=4 ∧ (wrong A B 1).card=5)
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.crownProfile

