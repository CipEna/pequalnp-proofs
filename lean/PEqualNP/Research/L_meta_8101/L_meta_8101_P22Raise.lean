import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Scan
namespace Cached8101.Cross.BlockBudget.Front21
def Raised (d c:Caps):Prop:=d.z≤c.z ∧ d.x≤c.x ∧ d.y≤c.y ∧ d.w≤c.w
instance (d c):Decidable (Raised d c):=by unfold Raised;infer_instance

theorem relaxLocal {m:Params} {c a} (grow:Raised m.D c) (old:Local m a):Local {m with D:=c} a:=by
  obtain ⟨zz,xx,yy,ww⟩:=grow
  obtain ⟨hk,vk,n3,nh,pr,th,gh,bv,back,pu,gr,gb,mt,mf,om⟩:=old
  refine ⟨hk,vk,n3,nh,⟨pr.1,pr.2.1.trans zz,pr.2.2.trans xx⟩,th,gh,bv,?_,pu,gr,gb,mt,mf,?_⟩
  · by_cases ex:a.extra=true
    · simpa only [ex,ite_true] using back
    · simp only [ex,ite_false] at back ⊢
      obtain ⟨h,v,e,f,rest⟩:=back
      exact ⟨h.trans (Nat.add_le_add_left yy _),v.trans (Nat.add_le_add_left ww _),e.trans zz,f.trans xx,rest⟩
  · cases pu0:a.pure <;> cases ex:a.extra <;> simp [pu0,ex,Params.u] at om ⊢
    all_goals first | exact om | exact ⟨om.1,om.2.1.trans yy,om.2.2.trans ww⟩

theorem lowerVisible {W:Weigh} {m:Params} {c:Caps} (grow:Raised m.D c)
    (pass:VisibleCheck W 0 {m with D:=c}):VisibleCheck W 0 m:=by
  intro a loc pos
  simpa only [Weigh.visibleBill,Nat.cast_zero,zero_mul,sub_zero] using pass a (relaxLocal grow loc) pos

def freeWeight:Weigh:=⟨fun _=>0,fun _=>0,0⟩
theorem zeroWeight (m:Params):VisibleCheck freeWeight 0 m:=by
  intro a _ _;simp [Weigh.visibleBill,freeWeight]
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.lowerVisible
