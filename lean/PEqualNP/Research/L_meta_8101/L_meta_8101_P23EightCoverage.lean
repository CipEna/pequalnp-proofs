import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumnCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X11K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X11K8P2Q3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K8P2Q3
namespace Cached8101.Cross.BlockBudget.Front21.P23EightCoverage
set_option maxRecDepth 65000
set_option maxHeartbeats 400000000
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def rows:List SignedRow:=[(8,2,3,⟨0,0,1⟩,⟨10,1,4,1⟩),
(8,2,3,⟨0,0,1⟩,⟨11,1,3,1⟩),
(8,2,3,⟨0,0,1⟩,⟨9,2,4,1⟩),
(8,2,3,⟨0,0,1⟩,⟨9,2,5,0⟩),
(8,2,3,⟨0,0,1⟩,⟨9,3,4,0⟩),
(8,2,3,⟨0,0,1⟩,⟨10,1,3,2⟩),
(8,2,3,⟨0,0,1⟩,⟨10,1,5,0⟩),
(8,2,3,⟨0,0,1⟩,⟨10,2,3,1⟩),
(8,2,3,⟨0,0,1⟩,⟨10,2,4,0⟩),
(8,2,3,⟨0,0,1⟩,⟨11,1,2,2⟩),
(8,2,3,⟨0,0,1⟩,⟨11,1,4,0⟩),
(8,2,3,⟨0,0,1⟩,⟨11,2,2,1⟩),
(8,2,3,⟨0,0,1⟩,⟨11,2,3,0⟩),
(8,2,3,⟨0,0,1⟩,⟨12,1,2,1⟩),
(8,2,3,⟨0,0,1⟩,⟨12,1,3,0⟩),
(8,2,3,⟨0,0,1⟩,⟨12,2,2,0⟩)]
theorem covered {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=8)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=3):actualRow K f c∈rows:=by
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=1:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤3:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  have coarse {ls} (tab:Table ls 8 9 11 2 3 1 4 4 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 8 9 11 2 3 1 3 4) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 8 9 11 2 3 3 4) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse T21A911K8P2Q3.checked
  have ty:=typed P21Typed9X11K8P2Q3.checked base
  have last:=marker P21Marker9X11K8P2Q3.checked ty
  have pos:=P22EmptyColumnCase.positive ho pref tight hk ha hb e hp hq
  unfold actualRow;rw [hk,hp,hq]
  exact (by decide +kernel : ∀w∈P21Marker9X11K8P2Q3.rest,0<w.2.x → (8,2,3,w.1,w.2)∈rows) _ last pos
end Cached8101.Cross.BlockBudget.Front21.P23EightCoverage
#print axioms Cached8101.Cross.BlockBudget.Front21.P23EightCoverage.covered
