import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K8P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K8P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K6P1Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K6P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K6P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Table10X10K6P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12ActualScores
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11NineGlobal
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 800000
def twelveRest (k p q : Nat) : List Caps :=
  if k=8 ∧ p=2 ∧ q=2 then T1010K8P2Q2.leftOver else
  if k=8 ∧ p=3 ∧ q=3 then T1010K8P3Q3.leftOver else
  if k=7 ∧ p=2 ∧ q=2 then T1010K7P2Q2.leftOver else
  if k=6 ∧ p=1 ∧ q=1 then T1010K6P1Q1.leftOver else
  if k=6 ∧ p=1 ∧ q=2 then T1010K6P1Q2.leftOver else
  if k=6 ∧ p=2 ∧ q=2 then T1010K6P2Q2.leftOver else
  []
theorem coarse12 {k p q m : Nat} (lo : 6≤k) (up : k≤8) (po : 1≤p) (sort : p≤q) (big : 7≤k → 2≤p) (parts:p+q+m+2=k) :
    Table (twelveRest k p q) k 10 10 p q m 3 3 15:=by
  by_cases e6:k=6
  · subst k
    by_cases p1:p=1
    · subst p
      by_cases q1:q=1
      · subst q; have zz:m=2:=by omega
        subst m; exact T1010K6P1Q1.checked
      by_cases q2:q=2
      · subst q; have zz:m=1:=by omega
        subst m; exact T1010K6P1Q2.checked
      by_cases q3:q=3
      · subst q; have zz:m=0:=by omega
        subst m; exact T1010K6P1Q3.checked
      omega
    by_cases p2:p=2
    · subst p
      by_cases q2:q=2
      · subst q; have zz:m=0:=by omega
        subst m; exact T1010K6P2Q2.checked
      omega
    omega
  by_cases e7:k=7
  · subst k
    by_cases p2:p=2
    · subst p
      by_cases q2:q=2
      · subst q; have zz:m=1:=by omega
        subst m; exact T1010K7P2Q2.checked
      by_cases q3:q=3
      · subst q; have zz:m=0:=by omega
        subst m; exact T1010K7P2Q3.checked
      omega
    omega
  by_cases e8:k=8
  · subst k
    by_cases p2:p=2
    · subst p
      by_cases q2:q=2
      · subst q; have zz:m=2:=by omega
        subst m; exact T1010K8P2Q2.checked
      by_cases q3:q=3
      · subst q; have zz:m=1:=by omega
        subst m; exact T1010K8P2Q3.checked
      by_cases q4:q=4
      · subst q; have zz:m=0:=by omega
        subst m; exact T1010K8P2Q4.checked
      omega
    by_cases p3:p=3
    · subst p
      by_cases q3:q=3
      · subst q; have zz:m=0:=by omega
        subst m; exact T1010K8P3Q3.checked
      omega
    omega
  omega
theorem square15Degrees (K : Candidate) (c : Bool) (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) :
    (∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤3) ∧ (∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤3):=by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have tab : ∀d : Fin 6,admissibleDegree 10 10 15 d.val=true → d.val≤3:=by decide
  have col (v) (vb : v∈B) : degree A v≤3:=by
    have z:=selectedDegree ap bp vb
    change admissibleDegree (core K.A K.B c).card (core K.A K.B (!c)).card (edges A B) _=true at z
    change edges A B=15 at e; rw [a,b,e] at z
    exact tab ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ z
  have row (v) (va : v∈A) : degree B v≤3:=by
    have z:=selectedDegree bp (by simpa only [Bool.not_not] using ap) va
    change admissibleDegree (core K.A K.B (!c)).card (core K.A K.B c).card (edges B A) _=true at z
    change edges A B=15 at e; rw [b,a,symmetric B A,e] at z
    exact tab ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ z

  exact ⟨col,row⟩
theorem square15Coarse (K : Candidate) {f} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    {S} (tight:Matching.TightSet K (paired f).card S) (c : Bool) (a:(core K.A K.B c).card=10) (b:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15) (sort:(pureSigns K f c).card≤(pureSigns K f (!c)).card) :
    actual K f c∈twelveRest (paired f).card (pureSigns K f c).card (pureSigns K f (!c)).card:=by
  have lo:=allAtLeastSix K ho pref
  have up:(paired f).card≤8:=by by_contra! nine; have h:=manyShared K ho pref tight c nine; omega
  have big:=fun z=>twoOnLargeCore K ho pref tight c a.ge z
  have parts:=partsCount K ho c
  obtain ⟨col,row⟩:=square15Degrees K c a b e
  exact applyTable K ho pref tight c (coarse12 lo up (positivePure K ho pref c (by omega)) sort big parts) rfl a b rfl rfl rfl col row e
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.square15Coarse
