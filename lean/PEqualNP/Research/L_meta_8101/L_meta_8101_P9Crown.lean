import PEqualNP.Research.L_meta_8101.L_meta_8101_P9LargeHolder
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] near core pureSigns
set_option maxHeartbeats 800000
namespace Packing
theorem nineCrown {T M : Finset V} {J : Finset (OperandId 20)} (D : Packing T M J)
    (t : T.card=9) (size : J.card≤4) (budget : edges T M≤13) :
    J.card=4 ∧ (J.filter (fun s => (D.group s).card=3)).card=1 ∧ (J.filter (fun s => (D.group s).card=2)).card=3 := by
  classical
  let n (s):=(D.group s).card
  let freq (v : Nat):=(J.filter (fun s => n s=v)).card
  have key (s) : n s=(if n s=1 then 1 else 0)+2*(if n s=2 then 1 else 0)+3*(if n s=3 then 1 else 0) ∧
      n s*(n s-1)=2*(if n s=2 then 1 else 0)+6*(if n s=3 then 1 else 0) ∧
      (if n s=1 then 1 else 0)+(if n s=2 then 1 else 0)+(if n s=3 then 1 else 0)≤1 := by
    have cap : n s≤3:=D.groupCapThree s; generalize n s=x at cap ⊢; interval_cases x <;> decide
  have pop:=Finset.sum_congr (s₁:=J) rfl (fun s _ => (key s).1)
  have e:=Finset.sum_congr (s₁:=J) rfl (fun s _ => (key s).2.1)
  have z:=Finset.sum_le_sum (s:=J) (fun s _ => (key s).2.2)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,Finset.sum_const,smul_eq_mul,Nat.mul_one] at pop e z
  change (∑s∈J,n s)=freq 1+2*freq 2+3*freq 3 at pop
  change (∑s∈J,n s*(n s-1))=2*freq 2+6*freq 3 at e
  change freq 1+freq 2+freq 3≤J.card at z
  have sum : (∑s∈J,n s)=T.card:=D.groupSum
  have cap : (∑s∈J,n s*(n s-1))≤edges T M:=D.groupEnergy
  change J.card=4 ∧ freq 3=1 ∧ freq 2=3
  omega
end Packing

theorem exactBoundaryCrown (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (k : (paired f).card=9) :
    ∃(U : Finset (OperandId 20)) (D : Packing (tagged f (!c)) (tagged f c) U), U.card=4 ∧
      (U.filter (fun s => (D.group s).card=3)).card=1 ∧ (U.filter (fun s => (D.group s).card=2)).card=3 ∧
        ∀p∈tagged f (!c),f (D.mate p)=f p := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have cap (p) (pt : p∈tagged f c) : degree (tagged f (!c)) p≤3:=by
    have tab:=selectedDegree bp (by simpa only [Bool.not_not] using ap) (taggedInCore ho pref c pt)
    rw [symmetric B A,b,a,e] at tab
    exact (Packing.degreeMono (taggedInCore ho pref (!c)) p).trans ((by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ tab)
  have nine:=nineAtThirteen K ho pref a b e k
  have t : (tagged f (!c)).card=9:=(taggedCount ho _).trans k
  have normalized (d : Bool) (cap' : ∀m∈tagged f d,degree (tagged f (!d)) m≤3)
      (big : (pureSigns K f (!d)).card*(1+3)<(tagged f (!d)).card) :
      ∃(U : Finset (OperandId 20)) (D : Packing (tagged f (!d)) (tagged f d) U),
        U.card<(liveLabels K f (!d) ∪ unpairedCoreSigns K f (!d)).card ∧ ∀p∈tagged f (!d),f (D.mate p)=f p := by
    cases d
    · exact oversizePure K ho pref true cap' big
    · exact oversizePure K ho pref false cap' big
  obtain ⟨U,D,u,eq⟩:=normalized c cap (by rw [t,nine.1]; decide)
  have v:=unpairedSize K ho pref (!c); simp only [Bool.not_not] at v
  have n : (unpairedCoreSigns K f (!c)).card≤(unpairedVertices K f (!c)).card:=Finset.card_image_le
  have sum:=Finset.card_union_le (liveLabels K f (!c)) (unpairedCoreSigns K f (!c))
  have live:=(nineThirteenLive K ho pref a b e k).1
  have upper:=edgesMono (taggedInCore ho pref (!c)) (taggedInCore ho pref c)
  change edges (tagged f (!c)) (tagged f c)≤edges B A at upper
  have crown:=D.nineCrown t (by omega) (upper.trans ((symmetric B A).trans e).le)
  exact ⟨U,D,crown.1,crown.2.1,crown.2.2,eq⟩
end Cached8101.Cross
#print axioms Cached8101.Cross.exactBoundaryCrown

