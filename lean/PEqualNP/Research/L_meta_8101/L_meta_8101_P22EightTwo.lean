import PEqualNP.Research.L_meta_8101.L_meta_8101_P22CoupledPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Common9X11K8P2Q2T011D11X2X2X2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Common9X11K8P2Q2T011D12X1X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Common9X11K8P2Q2T011D12X1X3X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Common9X11K8P2Q2T011D12X2X2X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Marker9X11K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Typed9X11K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Table9X11K8P2Q2
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21FamiliesFinalCompanion
namespace Cached8101.Cross.BlockBudget.Front21.P22EightTwo
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def rows:List SignedRow := (P22Common9X11K8P2Q2T011D11X2X2X2.ds.map P22Common9X11K8P2Q2T011D11X2X2X2.shape) ++ (P22Common9X11K8P2Q2T011D12X1X2X1.ds.map P22Common9X11K8P2Q2T011D12X1X2X1.shape) ++ (P22Common9X11K8P2Q2T011D12X1X3X0.ds.map P22Common9X11K8P2Q2T011D12X1X3X0.shape) ++ (P22Common9X11K8P2Q2T011D12X2X2X0.ds.map P22Common9X11K8P2Q2T011D12X2X2X0.shape)
theorem noRows : ∀w∈rows,coupledCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw
  simp only [rows,List.mem_append,or_assoc] at hw
  rcases hw with yes|yes|yes|yes
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22Common9X11K8P2Q2T011D11X2X2X2.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22Common9X11K8P2Q2T011D12X1X2X1.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22Common9X11K8P2Q2T011D12X1X3X0.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22Common9X11K8P2Q2T011D12X2X2X0.sound d mem
theorem excluded {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=8)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16) (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=2):False:=by
  have sum:=partsCount K ho c;rw [hk,hp,hq] at sum
  have hm:(mixed K f c).card=2:=by omega
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤3:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  have coarse {ls} (tab:Table ls 8 9 11 2 2 2 4 4 16):actual K f c∈ls:=
    applyTable K ho pref tight c tab hk ha hb hp hq hm (fun v vm=>(col v vm).trans (by decide)) row e
  have typed {ls base} (tab:TypesTable ls base 8 9 11 2 2 2 3 4) (old:actual K f c∈base):
      (countTypes K f c,actual K f c)∈ls:=typesApply K ho pref tight c tab hk ha hb hp hq hm col row old
  have marker {ls base} (tab:MarkerTable ls base 8 9 11 2 2 3 4) (old:(countTypes K f c,actual K f c)∈base):
      (countTypes K f c,actual K f c)∈ls:=by
    obtain ⟨cs,valid,all⟩:=tab;rcases all _ old with yes|no;exact yes
    obtain ⟨C,cm,bad⟩:=List.any_eq_true.mp no
    have excl:=markerSound K ho pref tight c C col row (by simpa only [hk,ha,hb,hp,hq] using valid C cm);rw [hk,ha,hb,hp,hq] at excl
    exact (excl (of_decide_eq_true bad)).elim
  have base:=coarse T21A911K8P2Q2.checked
  have ty:=typed P21Typed9X11K8P2Q2.checked base
  have last:=marker P21Marker9X11K8P2Q2.checked ty
  apply applyCoupledRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e rows noRows
  unfold actualRow;rw [hk,hp,hq]
  exact (by decide +kernel : ∀w∈P21Marker9X11K8P2Q2.rest,(8,2,2,w.1,w.2)∈rows) _ last
end Cached8101.Cross.BlockBudget.Front21.P22EightTwo
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EightTwo.excluded
