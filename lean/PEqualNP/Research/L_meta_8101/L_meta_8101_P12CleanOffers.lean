import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Offers
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 2000000
def ClearOK (G:Grid) (a k mode y:Nat):Prop:=
  ∀n:Fin 4,∀h:Fin (k+1),∀t:Fin (h.val+1),∀g:Fin (h.val+1),Slim y n h t g → t.val≤g.val →
    Has (G n t) ⟨en n h,ce t g,gain mode a h⟩
instance (G a k mode y):Decidable (ClearOK G a k mode y):=by unfold ClearOK;infer_instance
def Joined (G L H:Grid) (k:Nat):Prop:=
  ∀n:Fin 4,∀m:Fin 4,∀t:Fin (k+1),∀u:Fin (k-t.val+1),
    ((G n t).all fun v=>(L m u).all fun w=>decide (Has (H (n.val+m.val) (t.val+u.val)) (plus v w)))=true
instance (G L H k):Decidable (Joined G L H k):=by unfold Joined;infer_instance
def CleanGrid (G:Grid) (a k mode count:Nat) (D:Caps):Prop:=
  ∀r s,V3 k 0 D r → V3 k 0 D s → (count≤1 → s=zero) → (count=0 → r=zero) → r.t+s.t≤k →
    (r.t-r.g)+(s.t-s.g)≤D.y → ∃v∈G (r.n+s.n) (r.t+s.t),Dominates v (plus (bid a mode r) (bid a mode s))
theorem broadGrid {G a k mode count D} (h:GridSound G a k mode count D):CleanGrid G a k mode count D:=
  fun r s v w p q z _=>h r s v w p q z
theorem oneDirty {G L H a k mode D count} (zero:ClearOK G a k mode D.y) (one:SingleOK L a k mode D.y)
    (glue:Joined G L H k) (small:D.y≤1):CleanGrid H a k mode count D:=by
  have combine {r s} (rv:V3 k 0 D r) (sv:V3 k 0 D s) (z:r.t≤r.g) (ts:r.t+s.t≤k):
      ∃v∈H (r.n+s.n) (r.t+s.t),Dominates v (plus (bid a mode r) (bid a mode s)):=by
    have good:=rv.1
    obtain ⟨v,vm,vz,vc,vv⟩:=getOffer (zero ⟨r.n,Nat.lt_succ_of_le good.2.2.1⟩ ⟨r.h,Nat.lt_succ_of_le good.1⟩
      ⟨r.t,Nat.lt_succ_of_le good.2.2.2.1⟩ ⟨r.g,Nat.lt_succ_of_le good.2.2.2.2.1⟩ (slimOf rv) z)
    obtain ⟨w,wm,wz,wc,wv⟩:=singleActual one sv
    have j:=glue ⟨r.n,Nat.lt_succ_of_le rv.1.2.2.1⟩ ⟨s.n,Nat.lt_succ_of_le sv.1.2.2.1⟩ ⟨r.t,by omega⟩ ⟨s.t,by change s.t<k-r.t+1;omega⟩
    obtain ⟨x,xm,xz,xc,xv⟩:=getOffer (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp j v vm) w wm))
    exact ⟨x,xm,xz.trans (Nat.add_le_add vz wz),xc.trans (Nat.add_le_add vc wc),(Nat.add_le_add vv wv).trans xv⟩
  intro r s rv sv _ _ total dirt
  by_cases l:r.t≤r.g
  · exact combine rv sv l total
  have h:=combine sv rv (by omega) (by omega)
  simpa only [Nat.add_comm s.n r.n,Nat.add_comm s.t r.t,plus,bid,Nat.add_comm (en s.n s.h) (en r.n r.h),
    Nat.add_comm (ce s.t s.g) (ce r.t r.g),Nat.add_comm (gain mode a s.h) (gain mode a r.h)] using h
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.oneDirty
