import PEqualNP.Research.L_meta_8101.L_meta_8101_P21CountGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21JointTail
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11WindowFacts
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixOrMore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K6P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K6P2Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X10K6P2Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K6P3Q1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K7P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K7P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K7P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P1Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K8P4Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P1Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P1Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P1Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P1Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P1Q6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P2Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P2Q5
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P3Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P3Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P3Q4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P4Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P4Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K9P5Q2
namespace Cached8101.Cross.BlockBudget.Front21.P21FamiliesTenOnly
namespace KShape9X10K6
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] core near vertices pureSigns paired actual countTypes mixed
set_option maxHeartbeats 1700000
def counts:List (Nat×Nat×Nat):=[(1,1,2),(1,2,1),(1,3,0),(2,1,1),(2,2,0),(3,1,0)]
def leftOver:List (Nat×Nat):=[(1,1),(1,2),(2,2)]
theorem checked {K f S c p q m} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=6)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q) (hm:(mixed K f c).card=m)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) :
    (p,q)∈leftOver:=by
  have pp:=positivePure K ho pref c (by omega)
  have qq:=positivePure K ho pref (!c) (by omega)
  have sum:=partsCount K ho c
  rw [hp] at pp;rw [hq] at qq;rw [hp,hq,hm,hk] at sum
  have opt:(p,q,m)∈counts:=ofGrid (k:=6) (lp:=1) (lq:=1) (sorted:=false) (by decide +kernel) (by omega) (by omega) sum (by simp)
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=geo.2 v vm
  have coarse {ls} (tab:Table ls 6 9 10 p q m 4 5 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 6 9 10 p q m 4 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 6 9 10 p q 4 5) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at opt
  rcases opt with opt|opt|opt|opt|opt|opt
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K6P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K6P2Q1.checked
    have occ:=typed P21Typed9X10K6P2Q1.checked base
    exact (List.not_mem_nil occ).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K6P3Q1.checked
    exact (List.not_mem_nil base).elim
end KShape9X10K6
namespace KShape9X10K7
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] core near vertices pureSigns paired actual countTypes mixed
set_option maxHeartbeats 1700000
def counts:List (Nat×Nat×Nat):=[(1,2,2),(1,3,1),(1,4,0),(2,2,1),(2,3,0),(3,2,0)]
def leftOver:List (Nat×Nat):=[(1,2),(2,2),(2,3)]
theorem checked {K f S c p q m} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q) (hm:(mixed K f c).card=m)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) :
    (p,q)∈leftOver:=by
  have pp:=positivePure K ho pref c (by omega)
  have qq:=positivePure K ho pref (!c) (by omega)
  have sum:=partsCount K ho c
  have big:=twoOnLargeCore K ho pref tight (!c) (by omega) (by omega)
  rw [hp] at pp;rw [hq] at qq;rw [hp,hq,hm,hk] at sum
  rw [hq] at big
  have opt:(p,q,m)∈counts:=ofGrid (k:=7) (lp:=1) (lq:=2) (sorted:=false) (by decide +kernel) (by omega) (by omega) sum (by simp)
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=geo.2 v vm
  have coarse {ls} (tab:Table ls 7 9 10 p q m 4 5 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 7 9 10 p q m 4 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 7 9 10 p q 4 5) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at opt
  rcases opt with opt|opt|opt|opt|opt|opt
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K7P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K7P1Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K7P3Q2.checked
    exact (List.not_mem_nil base).elim
end KShape9X10K7
namespace KShape9X10K8
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] core near vertices pureSigns paired actual countTypes mixed
set_option maxHeartbeats 1700000
def counts:List (Nat×Nat×Nat):=[(1,2,3),(1,3,2),(1,4,1),(1,5,0),(2,2,2),(2,3,1),(2,4,0),(3,2,1),(3,3,0),(4,2,0)]
def leftOver:List (Nat×Nat):=[(2,2),(2,3),(3,3)]
theorem checked {K f S c p q m} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=8)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q) (hm:(mixed K f c).card=m)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) :
    (p,q)∈leftOver:=by
  have pp:=positivePure K ho pref c (by omega)
  have qq:=positivePure K ho pref (!c) (by omega)
  have sum:=partsCount K ho c
  have big:=twoOnLargeCore K ho pref tight (!c) (by omega) (by omega)
  rw [hp] at pp;rw [hq] at qq;rw [hp,hq,hm,hk] at sum
  rw [hq] at big
  have opt:(p,q,m)∈counts:=ofGrid (k:=8) (lp:=1) (lq:=2) (sorted:=false) (by decide +kernel) (by omega) (by omega) sum (by simp)
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=geo.2 v vm
  have coarse {ls} (tab:Table ls 8 9 10 p q m 4 5 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 8 9 10 p q m 4 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 8 9 10 p q 4 5) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have vc:=valid C cm;rw [←hk,←ha,←hb,←hp,←hq] at vc
    have excl:=markerSound K ho pref tight c C col row vc;rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at opt
  rcases opt with opt|opt|opt|opt|opt|opt|opt|opt|opt|opt
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P1Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P1Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P1Q5.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P2Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P3Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    decide
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K8P4Q2.checked
    exact (List.not_mem_nil base).elim
end KShape9X10K8
namespace KShape9X10K9
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] core near vertices pureSigns paired actual countTypes mixed
set_option maxHeartbeats 1700000
def counts:List (Nat×Nat×Nat):=[(1,2,4),(1,3,3),(1,4,2),(1,5,1),(1,6,0),(2,2,3),(2,3,2),(2,4,1),(2,5,0),(3,2,2),(3,3,1),(3,4,0),(4,2,1),(4,3,0),(5,2,0)]
def leftOver:List (Nat×Nat):=[]
theorem checked {K f S c p q m} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=9)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q) (hm:(mixed K f c).card=m)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) :
    (p,q)∈leftOver:=by
  have pp:=positivePure K ho pref c (by omega)
  have qq:=positivePure K ho pref (!c) (by omega)
  have sum:=partsCount K ho c
  have big:=twoOnLargeCore K ho pref tight (!c) (by omega) (by omega)
  rw [hp] at pp;rw [hq] at qq;rw [hp,hq,hm,hk] at sum
  rw [hq] at big
  have opt:(p,q,m)∈counts:=ofGrid (k:=9) (lp:=1) (lq:=2) (sorted:=false) (by decide +kernel) (by omega) (by omega) sum (by simp)
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=geo.2 v vm
  have coarse {ls} (tab:Table ls 9 9 10 p q m 4 5 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 9 9 10 p q m 4 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 9 9 10 p q 4 5) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  simp only [counts,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at opt
  rcases opt with opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt|opt
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P1Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P1Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P1Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P1Q5.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P1Q6.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P2Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P2Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P2Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P2Q5.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P3Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P3Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P3Q4.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P4Q2.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P4Q3.checked
    exact (List.not_mem_nil base).elim
  · obtain ⟨rfl,rfl,rfl⟩:=opt
    have base:=coarse T21A910K9P5Q2.checked
    exact (List.not_mem_nil base).elim
end KShape9X10K9
open SixCore (core)
attribute [local irreducible] core paired pureSigns
def win9x10 (k:Nat):List (Nat×Nat):=
  match k with
  | 6=>KShape9X10K6.leftOver
  | 7=>KShape9X10K7.leftOver
  | 8=>KShape9X10K8.leftOver
  | 9=>KShape9X10K9.leftOver
  | _=>[]
def condition9x10 (K:Candidate) (f:V→OperandId 20):Prop:=∀c,(core K.A K.B c).card=9 → (core K.A K.B (!c)).card=10 → edges (core K.A K.B c) (core K.A K.B (!c))=16 → ((pureSigns K f c).card,(pureSigns K f (!c)).card)∈win9x10 (paired f).card
theorem prove9x10 {K f S} (o:∀v,Owns K.A K.B v (f v)) (p:PrefersSingles K.A K.B f) (t:Matching.TightSet K (paired f).card S):condition9x10 K f:=by
  intro c a b e
  have hi:=Finset.card_le_card (SixCore.taggedInCore o p c);rw [taggedCount o,a] at hi
  have bot:=allAtLeastSix K o p
  rcases (show (paired f).card=6 ∨ (paired f).card=7 ∨ (paired f).card=8 ∨ (paired f).card=9 by omega) with h|h|h|h
  · rw [h];exact KShape9X10K6.checked o p t h a b rfl rfl rfl e
  · rw [h];exact KShape9X10K7.checked o p t h a b rfl rfl rfl e
  · rw [h];exact KShape9X10K8.checked o p t h a b rfl rfl rfl e
  · rw [h];exact KShape9X10K9.checked o p t h a b rfl rfl rfl e
end Cached8101.Cross.BlockBudget.Front21.P21FamiliesTenOnly
#print axioms Cached8101.Cross.BlockBudget.Front21.P21FamiliesTenOnly.prove9x10
