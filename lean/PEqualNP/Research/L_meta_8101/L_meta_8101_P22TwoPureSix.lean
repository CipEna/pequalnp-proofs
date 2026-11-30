import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Metered
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X11K6P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Cut9X11K6P2Q2T000D5X4X3X4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Meter9X11K6P2Q2T000D6X4X3X3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Meter9X11K6P2Q2T000D6X5X4X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Meter9X11K6P2Q2T000D7X3X3X3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Meter9X11K6P2Q2T000D8X3X2X3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Meter9X11K6P2Q2T000D6X3X3X4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Meter9X11K6P2Q2T000D6X5X3X2
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def twoRows : List SignedRow := [(6,2,2,⟨0,0,0⟩,⟨5,4,3,4⟩),(6,2,2,⟨0,0,0⟩,⟨6,4,3,3⟩),(6,2,2,⟨0,0,0⟩,⟨6,5,4,1⟩),(6,2,2,⟨0,0,0⟩,⟨7,3,3,3⟩),(6,2,2,⟨0,0,0⟩,⟨8,3,2,3⟩),(6,2,2,⟨0,0,0⟩,⟨6,3,3,4⟩),(6,2,2,⟨0,0,0⟩,⟨6,5,3,2⟩)]
theorem noTwoRows : ∀w∈twoRows,meteredCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw;simp only [twoRows,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fun _ _ _ _ li ri lr rl _ _=>P22Cut9X11K6P2Q2T000D5X4X3X4.no li ri lr rl
  · exact fun _ _ _ _=>P22Meter9X11K6P2Q2T000D6X4X3X3.no
  · exact fun _ _ _ _=>P22Meter9X11K6P2Q2T000D6X5X4X1.no
  · exact fun _ _ _ _=>P22Meter9X11K6P2Q2T000D7X3X3X3.no
  · exact fun _ _ _ _=>P22Meter9X11K6P2Q2T000D8X3X2X3.no
  · exact fun _ _ _ _=>P22Meter9X11K6P2Q2T000D6X3X3X4.no
  · exact fun _ _ _ _=>P22Meter9X11K6P2Q2T000D6X5X3X2.no
theorem twoPureSixFalse {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=6)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=2):False:=by
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=0:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤3:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  have coarse {ls} (tab:Table ls 6 9 11 2 2 0 4 4 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 6 9 11 2 2 0 3 4) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 6 9 11 2 2 3 4) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse T21A911K6P2Q2.checked
  have tt:=typeTotal K f c;rw [hm] at tt
  have zero:countTypes K f c=⟨0,0,0⟩:=by
    obtain ⟨x,y,z,h⟩:∃x y z,countTypes K f c=⟨x,y,z⟩:=by cases countTypes K f c;exact ⟨_,_,_,rfl⟩
    rw [h] at tt;change x+y+z=0 at tt;rw [h];congr 1 <;> omega
  have ty:(countTypes K f c,actual K f c)∈T21A911K6P2Q2.leftOver.map (fun d=>((⟨0,0,0⟩:TypeCount),d)):=List.mem_map.mpr ⟨_,base,by rw [zero]⟩
  have last:=marker P21Marker9X11K6P2Q2.checked ty
  apply applyMeterRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e twoRows noTwoRows
  unfold actualRow;rw [hk,hp,hq]
  exact (by decide +kernel : ∀w∈P21Marker9X11K6P2Q2.rest,(6,2,2,w.1,w.2)∈twoRows) _ last
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.twoPureSixFalse
