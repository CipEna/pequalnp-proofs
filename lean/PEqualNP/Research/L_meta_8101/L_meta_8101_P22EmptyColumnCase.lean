import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T100D16X0X9X4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T010D16X0X9X4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T001D16X0X9X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T001D15X0X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T001D12X0X3X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T001D12X0X8X4
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22EmptyColumn9X11K8P2Q3T001D14X0X2X3
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
namespace Cached8101.Cross.BlockBudget.Front21.P22EmptyColumnCase
open SixCore (core coreMem)
attribute [local irreducible] core paired actual pureSigns mixed countTypes
def rows:List SignedRow:=(P22EmptyColumn9X11K8P2Q3T100D16X0X9X4.ds.map P22EmptyColumn9X11K8P2Q3T100D16X0X9X4.shape) ++ (P22EmptyColumn9X11K8P2Q3T010D16X0X9X4.ds.map P22EmptyColumn9X11K8P2Q3T010D16X0X9X4.shape) ++ (P22EmptyColumn9X11K8P2Q3T001D16X0X9X0.ds.map P22EmptyColumn9X11K8P2Q3T001D16X0X9X0.shape) ++ (P22EmptyColumn9X11K8P2Q3T001D15X0X2X1.ds.map P22EmptyColumn9X11K8P2Q3T001D15X0X2X1.shape) ++ (P22EmptyColumn9X11K8P2Q3T001D12X0X3X1.ds.map P22EmptyColumn9X11K8P2Q3T001D12X0X3X1.shape) ++ (P22EmptyColumn9X11K8P2Q3T001D12X0X8X4.ds.map P22EmptyColumn9X11K8P2Q3T001D12X0X8X4.shape) ++ (P22EmptyColumn9X11K8P2Q3T001D14X0X2X3.ds.map P22EmptyColumn9X11K8P2Q3T001D14X0X2X3.shape)
theorem noRows:∀w∈rows,coupledCase (leftModel 9 11 3 4 1 w) (rightModel 9 11 3 4 2 w):=by
  intro w hw;simp only [rows,List.mem_append,or_assoc] at hw
  rcases hw with yes|yes|yes|yes|yes|yes|yes
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T100D16X0X9X4.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T010D16X0X9X4.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T001D16X0X9X0.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T001D15X0X2X1.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T001D12X0X3X1.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T001D12X0X8X4.sound d mem
  · obtain ⟨d,mem,rfl⟩:=List.mem_map.mp yes;exact P22EmptyColumn9X11K8P2Q3T001D14X0X2X3.sound d mem

def types:List TypeCount:=[⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]
theorem positive {K f S c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (hk:(paired f).card=8)
    (ha:(core K.A K.B c).card=9) (hb:(core K.A K.B (!c)).card=11)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (hp:(pureSigns K f c).card=2) (hq:(pureSigns K f (!c)).card=3):
    0<(actual K f c).x:=by
  by_contra zero
  let D:=actual K f c;let T:=countTypes K f c
  have hx:D.x=0:=(show ∀n:Nat,¬0<n → n=0 from by intro n h;omega) D.x zero
  have parts:=partsCount K ho c;rw [hk,hp,hq] at parts
  have total:T.l+T.r+T.b=1:=(typeTotal K f c).trans (by omega)
  have opts:∀u:TypeCount,u.l+u.r+u.b=1 → u∈types:=by
    rintro ⟨l,r,b⟩ h
    change l+r+b=1 at h
    simp only [types,List.mem_cons,List.not_mem_nil,or_false,TypeCount.mk.injEq]
    omega
  have tm:=opts T total
  have geo:=caps (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) (fun _ hm=>mem_sameColor.mpr (coreMem.mp hm).1) ha hb e (by decide)
  have col (v) (vm:v∈core K.A K.B (!c)):degree (core K.A K.B c) v≤3:=geo.1 v vm
  have row (v) (vm:v∈core K.A K.B c):degree (core K.A K.B (!c)) v≤4:=geo.2 v vm
  obtain ⟨sz,lu,lv⟩:=Cached8101.Cross.BlockBudget.shape K ho pref c col row
  rw [e] at sz;rw [hb,hk] at lu;rw [ha,hk] at lv
  change D.z+D.x+D.y+D.w=16 at sz
  change D.y+D.w≤9 at lu;change D.x+D.w≤4 at lv
  have legal:∀t∈types,∀w:Fin 5,∀y:Fin (10-w.val),
      (8,2,3,t,⟨16-y.val-w.val,0,y.val,w.val⟩)∈rows:=by decide +kernel
  have use:=legal T tm ⟨D.w,by omega⟩ ⟨D.y,by change D.y<10-D.w;omega⟩
  have fix:(⟨16-D.y-D.w,0,D.y,D.w⟩:Caps)=D:=by
    have hz:16-D.y-D.w=D.z:=by omega
    rw [hz,←hx]
  apply applyCoupledRow ho pref tight ha hb (Or.inr (Or.inl ⟨rfl,rfl⟩)) e rows noRows
  unfold actualRow;rw [hk,hp,hq]
  change (8,2,3,T,D)∈rows
  change (8,2,3,T,⟨16-D.y-D.w,0,D.y,D.w⟩)∈rows at use
  rwa [fix] at use
end Cached8101.Cross.BlockBudget.Front21.P22EmptyColumnCase
#print axioms Cached8101.Cross.BlockBudget.Front21.P22EmptyColumnCase.positive
