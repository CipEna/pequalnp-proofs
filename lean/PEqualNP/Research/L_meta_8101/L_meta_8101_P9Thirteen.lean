import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Moment
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ParityFamily
namespace Cached8101.Cross
attribute [local irreducible] near
set_option maxHeartbeats 700000
theorem errorParity (A D : Finset V) (m : Nat) :
    (edges A D+(wrong A D m).card)%2=(D.card*(m%2))%2 := by
  classical
  have per (y : V) (_ : y∈D) :
      degree A y+(if degree A y%2≠m%2 then 1 else 0)=
      m%2+2*((degree A y+(if degree A y%2≠m%2 then 1 else 0))/2) := by
    split_ifs <;> omega
  have s:=Finset.sum_congr rfl per
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,smul_eq_mul,←Finset.card_filter] at s
  change edges A D+(wrong A D m).card=D.card*(m%2)+2*_ at s
  omega

structure Thirteen (A B : Finset V) (c : Bool) : Prop where
  eight : (exceptions A c).card=8
  two : (hubs (exceptions A c) c).card=2
  split : ∀y∈exceptions A c,degree (hubs (exceptions A c) c) y=1
  inside : ∀y∈B,degree A y≤2
  outside : ∀y∈sameColor (!c) \ B,2≤degree A y ∧ degree A y≤4
  evenSelected : (wrong A B 1).card=3 ∨ (wrong A B 1).card=5 ∨ (wrong A B 1).card=7
  double : frequency A B 2≤5

theorem thirteenProfile {A B : Finset V} {c} (ap : A⊆sameColor c) (bp : B⊆sameColor (!c))
    (a : A.card=9) (b : B.card=10) (e : edges A B=13) : Thirteen A B c := by
  classical
  let R:=sameColor (!c) \ B
  have mass:=wholeMoment ap bp 1 3
  rw [a,b,e] at mass
  change squareMass A B 1+squareMass A R 3+2*13+6*32=2*36+45+10*1+11*9 at mass
  have sb:=errorBound A B (1:Fin 6); have sr:=errorBound A R (3:Fin 6)
  change (wrong A B 1).card≤squareMass A B 1 at sb
  change (wrong A R 3).card≤squareMass A R 3 at sr
  have part : (wrong A B 1).card+(wrong A R 3).card=(exceptions A c).card:=
    wrongPartition bp (by simp [a]) (by simp [a])
  have par:=errorParity A B 1
  rw [b,e] at par
  have gap:=exceptionGap ap
  have eight : (exceptions A c).card=8 := by
    rcases gap.2 with h|h
    · rw [h,Finset.card_empty] at part; omega
    · omega
  have small:=tightError (1:Fin 6) (by omega : (wrong A B 1).card=squareMass A B 1)
  have big:=tightError (3:Fin 6) (by omega : (wrong A R 3).card=squareMass A R 3)
  have cap : ∀y∈B,degree A y≤2:=fun y ym => (small y ym).1
  have rp : ∀y∈R,2≤degree A y ∧ degree A y≤4 := by
    intro y ym
    have ⟨q,h⟩:=big y ym
    change degree A y≤4 at q; change 3≤degree A y+1 at h; omega
  have hs:=twoHubs (c:=c) (Finset.filter_subset _ _ : exceptions A c⊆sameColor (!c)) eight
    (fun _ hx => evenExceptionDegree ap hx)
  have eq : (wrong A B 1).card=frequency A B 0+frequency A B 2 := by
    have split (y) (ym : y∈B) : (if degree A y%2≠1 then 1 else 0)=(if degree A y=0 then 1 else 0)+(if degree A y=2 then 1 else 0) := by
      have h:=cap _ ym; interval_cases k : degree A y <;> decide
    have h:=Finset.sum_congr rfl split
    rw [Finset.sum_add_distrib,←Finset.card_filter,←Finset.card_filter,←Finset.card_filter] at h
    exact h
  have vals (y) (ym : y∈B) :
      degree A y+(if degree A y=0 then 1 else 0) = 1+(if degree A y=2 then 1 else 0) := by
    have h:=cap _ ym; interval_cases k : degree A y <;> decide
  have m:=Finset.sum_congr rfl vals
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.card_filter,←Finset.card_filter,Finset.sum_const,smul_eq_mul] at m
  change edges A B+frequency A B 0=B.card*1+frequency A B 2 at m
  exact ⟨eight,hs.1,hs.2,cap,rp,by omega,by omega⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.thirteenProfile

