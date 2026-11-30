import PEqualNP.Research.L_meta_8101.L_meta_8101_P24ThresholdCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22ClearFringeCover
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget.P27PrivateT21A1010K6P1Q3
set_option maxHeartbeats 25000000
set_option maxRecDepth 100000
def c0 : Cert := ⟨⟨16,16,16,16⟩,⟨⟨12,0,6,1,4,0,2,72,16,114,114⟩,8,3,3,0,0⟩,⟨⟨0,0,0,0,0,0,0,0,0,0,114⟩,0,0,0,0,0⟩,114⟩
theorem valid0 : Checked c0 6 10 10 4 4 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide⟩
def leftOver : List Caps := []
def tickets : List Cert := [c0]
theorem checked : Table leftOver 6 10 10 1 3 0 4 4 16 := by
  refine ⟨tickets,?_,by decide +kernel⟩
  intro C cm
  simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at cm
  subst C; exact valid0
end Cached8101.Cross.BlockBudget.P27PrivateT21A1010K6P1Q3
namespace Cached8101.Cross.BlockBudget.Front21.P27SquareCutK6P1Q3
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
set_option maxHeartbeats 100000000
set_option maxRecDepth 65000
def rows : List SignedRow := []
theorem covered {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=6)
    (ha:(core K.A K.B c).card=10) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=1) (hq:(pureSigns K f (!c)).card=3):actualRow K f c∈rows:=by
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=0:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  have coarse {ls} (tab:Table ls 6 10 10 1 3 0 4 4 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm col row e
  have typed {ls base} (tab:TypesTable ls base 6 10 10 1 3 0 4 4) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 6 10 10 1 3 4 4) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse P27PrivateT21A1010K6P1Q3.checked
  exact (List.not_mem_nil base).elim
theorem excluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=6)
    (ha:(core K.A K.B c).card=10) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=1) (hq:(pureSigns K f (!c)).card=3):False:=by
  have mem := covered ho pref tight hk ha hb e hp hq
  exact List.not_mem_nil mem
end Cached8101.Cross.BlockBudget.Front21.P27SquareCutK6P1Q3
#print axioms Cached8101.Cross.BlockBudget.Front21.P27SquareCutK6P1Q3.excluded
