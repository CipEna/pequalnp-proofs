import PEqualNP.Research.L_meta_8101.L_meta_8101_P21CountGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21JointTail
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15MarkerCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeCoverage
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11WindowFacts
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101SixOrMore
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
namespace Cached8101.Cross.BlockBudget.Front21.P21Inv9X10K9
open SixCore (core taggedInCore coreMem)
attribute [local irreducible] core near vertices pureSigns paired actual countTypes mixed
set_option maxHeartbeats 1700000
def counts:List (Nat×Nat×Nat):=[(1,2,4),(1,3,3),(1,4,2),(1,5,1),(1,6,0),(2,2,3),(2,3,2),(2,4,1),(2,5,0),(3,2,2),(3,3,1),(3,4,0),(4,2,1),(4,3,0),(5,2,0)]
def leftOver:List (Nat×Nat×TypeCount×Caps):=[]
theorem checked {K f S c p q m} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=9)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (hp:(pureSigns K f c).card=p) (hq:(pureSigns K f (!c)).card=q) (hm:(mixed K f c).card=m)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) :
    (p,q,countTypes K f c,actual K f c)∈leftOver:=by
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
end Cached8101.Cross.BlockBudget.Front21.P21Inv9X10K9
#print axioms Cached8101.Cross.BlockBudget.Front21.P21Inv9X10K9.checked
