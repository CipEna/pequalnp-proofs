import PEqualNP.Research.L_meta_8101.L_meta_8101_P7PlaneCode
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 700000
def gapSquare (d m : Nat) := (d-m)*(d-m)+(m-d)*(m-d)
def squareMass (A S : Finset V) (m : Nat) := ∑y∈S,gapSquare (degree A y) m
def wrong (A S : Finset V) (m : Nat) := S.filter fun y => degree A y%2≠m%2

theorem centeredMoment (A S : Finset V) (m : Fin 6) :
    squareMass A S m.val+(2*m.val)*edges A S=2*pairSum A S+edges A S+S.card*(m.val*m.val) := by
  have id : ∀i j : Fin 6,gapSquare i.val j.val+(2*j.val)*i.val=2*i.val.choose 2+i.val+j.val*j.val:=by decide
  have h:=Finset.sum_congr (s₂:=S) rfl (fun y _ => id ⟨_,Nat.lt_succ_of_le (maxDegree A y)⟩ m)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul] at h
  unfold squareMass edges pairSum
  linear_combination h

theorem errorBound (A S : Finset V) (m : Fin 6) : (wrong A S m.val).card≤squareMass A S m.val := by
  have tab : ∀d j : Fin 6,(if d.val%2≠j.val%2 then 1 else 0)≤gapSquare d.val j.val:=by decide
  have h:=Finset.sum_le_sum (s:=S) (fun y _ => tab ⟨_,Nat.lt_succ_of_le (maxDegree A y)⟩ m)
  simpa only [wrong,Finset.card_filter,squareMass] using h

theorem tightError {A S : Finset V} (m : Fin 6) (tight : (wrong A S m.val).card=squareMass A S m.val) :
    ∀y∈S,degree A y≤m.val+1 ∧ m.val≤degree A y+1 := by
  classical
  intro y ym
  have eb:=errorBound A (S.erase y) m
  let lo (z : V) : Nat := if degree A z%2≠m.val%2 then 1 else 0
  have eql : ∑z∈S,lo z=squareMass A S m.val:=by simpa only [wrong,Finset.card_filter,lo] using tight
  have el : ∑z∈S.erase y,lo z≤squareMass A (S.erase y) m.val:=by simpa only [wrong,Finset.card_filter,lo] using eb
  have il:=Finset.sum_erase_add S lo ym
  have ir:=Finset.sum_erase_add S (fun z => gapSquare (degree A z) m.val) ym
  change squareMass A (S.erase y) m.val+gapSquare (degree A y) m.val=squareMass A S m.val at ir
  have room : gapSquare (degree A y) m.val≤lo y := by omega
  have tab : ∀d j : Fin 6, gapSquare d.val j.val ≤ (if d.val%2≠j.val%2 then 1 else 0) →
    d.val≤j.val+1 ∧ j.val≤d.val+1:=by decide
  exact tab ⟨_,Nat.lt_succ_of_le (maxDegree A y)⟩ m room

theorem wholeMoment {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c)) (m n : Fin 6) :
    let a:=A.card; let b:=B.card; let e:=edges A B; let R:=sameColor (!c) \ B
    squareMass A B m+squareMass A R n+(2*m.val)*e+(2*n.val)*(5*a-e)=
      2*a.choose 2+5*a+b*(m.val*m.val)+(21-b)*(n.val*n.val) := by
  let R:=sameColor (!c) \ B
  have x:=centeredMoment A B m
  have y:=centeredMoment A R n
  have p : pairSum A R+pairSum A B=A.card.choose 2:=(Finset.sum_sdiff bp).trans (totalPairs ap)
  have t : edges A R+edges A B=5*A.card:=(Finset.sum_sdiff bp).trans (total ap)
  have u : R.card+B.card=21:=(Finset.card_sdiff_add_card_eq_card bp).trans ((by decide : ∀d,(sameColor d).card=21) _)
  have rc : 21-B.card=R.card:=by omega
  have re : 5*A.card-edges A B=edges A R:=by omega
  dsimp only
  rw [rc,re]
  change squareMass A B _+squareMass A R _+_+_ = _
  omega

theorem wrongPartition {A B : Finset V} {c} (bp : B⊆sameColor (!c)) {m n : Nat}
    (hm : m%2=A.card%2) (hn : n%2=A.card%2) :
    (wrong A B m).card+(wrong A (sameColor (!c) \ B) n).card=(exceptions A c).card := by
  let P (y : V) := degree A y%2≠A.card%2
  have sub : B.filter P⊆(sameColor (!c)).filter P:=Finset.filter_subset_filter _ bp
  have eq : ((sameColor (!c)) \ B).filter P=(sameColor (!c)).filter P \ B.filter P := by
    ext x; simp only [Finset.mem_filter,Finset.mem_sdiff]; tauto
  have z:=Finset.card_sdiff_add_card_eq_card sub
  rw [←eq] at z
  unfold wrong exceptions
  rw [hm,hn]
  exact (Nat.add_comm ..).trans z
end Cached8101.Cross
#print axioms Cached8101.Cross.wholeMoment
#print axioms Cached8101.Cross.tightError

