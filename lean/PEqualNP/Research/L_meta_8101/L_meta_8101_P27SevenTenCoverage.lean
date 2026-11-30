import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22ClearFringeCover
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X10K7P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X10K7P2Q2
namespace Cached8101.Cross.BlockBudget.Front21.P27SevenTenCoverage
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def rows:List SignedRow:=[(7,2,2,⟨0,0,1⟩,⟨8,4,2,2⟩),
(7,2,2,⟨0,0,1⟩,⟨8,4,3,1⟩),
(7,2,2,⟨0,0,1⟩,⟨8,5,2,1⟩),
(7,2,2,⟨0,0,1⟩,⟨8,5,3,0⟩),
(7,2,2,⟨0,0,1⟩,⟨9,2,2,3⟩),
(7,2,2,⟨0,0,1⟩,⟨9,2,3,2⟩),
(7,2,2,⟨0,0,1⟩,⟨9,3,2,2⟩),
(7,2,2,⟨0,0,1⟩,⟨9,3,3,1⟩),
(7,2,2,⟨0,0,1⟩,⟨9,4,2,1⟩),
(7,2,2,⟨0,0,1⟩,⟨9,4,3,0⟩),
(7,2,2,⟨0,0,1⟩,⟨9,5,2,0⟩),
(7,2,2,⟨0,0,1⟩,⟨10,2,1,3⟩),
(7,2,2,⟨0,0,1⟩,⟨10,2,2,2⟩),
(7,2,2,⟨0,0,1⟩,⟨10,2,3,1⟩),
(7,2,2,⟨0,0,1⟩,⟨10,2,4,0⟩),
(7,2,2,⟨0,0,1⟩,⟨10,3,1,2⟩),
(7,2,2,⟨0,0,1⟩,⟨10,3,2,1⟩),
(7,2,2,⟨0,0,1⟩,⟨10,3,3,0⟩),
(7,2,2,⟨0,0,1⟩,⟨10,4,1,1⟩),
(7,2,2,⟨0,0,1⟩,⟨10,4,2,0⟩),
(7,2,2,⟨0,0,1⟩,⟨11,1,1,3⟩),
(7,2,2,⟨0,0,1⟩,⟨11,1,2,2⟩),
(7,2,2,⟨0,0,1⟩,⟨11,1,3,1⟩),
(7,2,2,⟨0,0,1⟩,⟨11,2,1,2⟩),
(7,2,2,⟨0,0,1⟩,⟨11,2,2,1⟩),
(7,2,2,⟨0,0,1⟩,⟨11,2,3,0⟩),
(7,2,2,⟨0,0,1⟩,⟨11,3,1,1⟩),
(7,2,2,⟨0,0,1⟩,⟨11,3,2,0⟩),
(7,2,2,⟨0,0,1⟩,⟨12,1,1,2⟩),
(7,2,2,⟨0,0,1⟩,⟨12,1,2,1⟩),
(7,2,2,⟨0,0,1⟩,⟨12,2,1,1⟩),
(7,2,2,⟨0,0,1⟩,⟨12,3,1,0⟩),
(7,2,2,⟨0,0,1⟩,⟨13,1,1,1⟩),
(7,2,2,⟨0,1,0⟩,⟨8,2,5,1⟩),
(7,2,2,⟨0,1,0⟩,⟨9,1,3,3⟩),
(7,2,2,⟨0,1,0⟩,⟨9,1,4,2⟩),
(7,2,2,⟨0,1,0⟩,⟨9,2,3,2⟩),
(7,2,2,⟨0,1,0⟩,⟨9,2,4,1⟩),
(7,2,2,⟨0,1,0⟩,⟨10,1,3,2⟩),
(7,2,2,⟨0,1,0⟩,⟨10,1,4,1⟩)]
theorem covered {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=2):actualRow K f c∈rows:=by
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=1:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤4:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤5:=geo.2 v vm
  have coarse {ls} (tab:Table ls 7 9 10 2 2 1 4 5 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm col row e
  have typed {ls base} (tab:TypesTable ls base 7 9 10 2 2 1 4 5) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 7 9 10 2 2 4 5) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse T21A910K7P2Q2.checked
  have ty:=typed P21Typed9X10K7P2Q2.checked base
  have last:=marker P21Marker9X10K7P2Q2.checked ty
  unfold actualRow;rw [hk,hp,hq]
  exact (by decide +kernel : ∀w∈P21Marker9X10K7P2Q2.rest,(7,2,2,w.1,w.2)∈rows) _ last
end Cached8101.Cross.BlockBudget.Front21.P27SevenTenCoverage
#print axioms Cached8101.Cross.BlockBudget.Front21.P27SevenTenCoverage.covered
