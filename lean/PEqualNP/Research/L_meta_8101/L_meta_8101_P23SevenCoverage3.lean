import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22ClearFringeCover
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X11K7P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K7P2Q3
namespace Cached8101.Cross.BlockBudget.Front21.P23SevenCoverage3
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def rows:List SignedRow:=[(7,2,3,⟨0,0,0⟩,⟨7,2,6,1⟩),
(7,2,3,⟨0,0,0⟩,⟨8,2,6,0⟩),
(7,2,3,⟨0,0,0⟩,⟨10,0,4,2⟩),
(7,2,3,⟨0,0,0⟩,⟨11,0,4,1⟩),
(7,2,3,⟨0,0,0⟩,⟨6,2,5,3⟩),
(7,2,3,⟨0,0,0⟩,⟨6,2,6,2⟩),
(7,2,3,⟨0,0,0⟩,⟨6,3,5,2⟩),
(7,2,3,⟨0,0,0⟩,⟨6,3,6,1⟩),
(7,2,3,⟨0,0,0⟩,⟨7,4,4,1⟩),
(7,2,3,⟨0,0,0⟩,⟨8,1,4,3⟩),
(7,2,3,⟨0,0,0⟩,⟨8,1,5,2⟩),
(7,2,3,⟨0,0,0⟩,⟨8,2,5,1⟩),
(7,2,3,⟨0,0,0⟩,⟨9,1,3,3⟩),
(7,2,3,⟨0,0,0⟩,⟨9,1,5,1⟩),
(7,2,3,⟨0,0,0⟩,⟨9,2,3,2⟩),
(7,2,3,⟨0,0,0⟩,⟨9,2,4,1⟩),
(7,2,3,⟨0,0,0⟩,⟨10,0,3,3⟩),
(7,2,3,⟨0,0,0⟩,⟨10,1,3,2⟩),
(7,2,3,⟨0,0,0⟩,⟨10,1,4,1⟩),
(7,2,3,⟨0,0,0⟩,⟨11,0,3,2⟩),
(7,2,3,⟨0,0,0⟩,⟨6,4,5,1⟩),
(7,2,3,⟨0,0,0⟩,⟨7,2,4,3⟩),
(7,2,3,⟨0,0,0⟩,⟨7,3,4,2⟩),
(7,2,3,⟨0,0,0⟩,⟨8,3,4,1⟩),
(7,2,3,⟨0,0,0⟩,⟨7,3,5,1⟩),
(7,2,3,⟨0,0,0⟩,⟨7,2,5,2⟩),
(7,2,3,⟨0,0,0⟩,⟨9,1,4,2⟩),
(7,2,3,⟨0,0,0⟩,⟨8,2,4,2⟩)]
theorem covered {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=7)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=3):actualRow K f c∈rows:=by
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=0:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤3:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  have coarse {ls} (tab:Table ls 7 9 11 2 3 0 4 4 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 7 9 11 2 3 0 3 4) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 7 9 11 2 3 3 4) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse T21A911K7P2Q3.checked
  have eq:countTypes K f c=⟨0,0,0⟩:=by
    have tt:=typeTotal K f c;rw [hm] at tt
    generalize countTypes K f c=T at tt ⊢
    rcases T with ⟨l,r,b⟩;simp only [TypeCount.mk.injEq];change l+r+b=0 at tt;omega
  have ty:(countTypes K f c,actual K f c)∈T21A911K7P2Q3.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d)):=by
    rw [eq];exact List.mem_map.mpr ⟨_,base,rfl⟩
  have last:=marker P21Marker9X11K7P2Q3.checked ty
  unfold actualRow;rw [hk,hp,hq]
  exact (by decide +kernel : ∀w∈P21Marker9X11K7P2Q3.rest,(7,2,3,w.1,w.2)∈rows) _ last
end Cached8101.Cross.BlockBudget.Front21.P23SevenCoverage3
#print axioms Cached8101.Cross.BlockBudget.Front21.P23SevenCoverage3.covered
