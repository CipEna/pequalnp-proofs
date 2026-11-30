import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SeparatedProfile
namespace Cached8101.Cross.BlockBudget.Projected
theorem actualProjection {bank a k j mode D r s l} (rr:Valid k (a-k) D r) (ss:Valid k (a-k) D s)
    (ll:Valid k 0 D l) (fit:Fits bank a k j mode D r s l):
    primaryOK bank a k j mode D r.h r.v s.h s.v l.h ∧ backOK k (a-k) D r.h r.v s.h s.v l.h=true:=by
  obtain ⟨tot,n,hs,vs,gs,bs,enb,nv,ces,tb,dem⟩:=fit
  have vb:l.v=0:=by have :=ll.2.1;omega
  have bb:l.b=0:=by have :=ll.2.2.2.2.2.1;omega
  have pr:primaryOK bank a k j mode D r.h r.v s.h s.v l.h:=
    ⟨⟨_,Nat.lt_succ_of_le rr.2.2.1⟩,⟨_,Nat.lt_succ_of_le ss.2.2.1⟩,⟨_,Nat.lt_succ_of_le ll.2.2.1⟩,
      rr.2.2.2.2.2.2.1,ss.2.2.2.2.2.2.1,(by simpa only [vb] using ll.2.2.2.2.2.2.1),n,enb,nv,dem⟩
  have back:backOK k (a-k) D r.h r.v s.h s.v l.h=true:=by
    refine List.any_eq_true.mpr ⟨_,backMem rr,List.any_eq_true.mpr ⟨_,backMem ss,?_⟩⟩
    dsimp only
    rw [ite_eq_left (show r.t+s.t≤k ∧ _ ∧ _ ∧ _ from ⟨by omega,gs,bs,tb⟩)]
    have eq:k-r.t-s.t=l.t:=by omega
    rw [eq,Bool.and_eq_true];refine ⟨decide_eq_true ll.2.2.2.1,List.any_eq_true.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le ll.2.2.2.2.1),
      decide_eq_true ⟨?_,ces⟩⟩⟩
    simpa only [vb,bb] using ll.2.2.2.2.2.2.2
  exact ⟨pr,back⟩
end Cached8101.Cross.BlockBudget.Projected
#print axioms Cached8101.Cross.BlockBudget.Projected.actualProjection
