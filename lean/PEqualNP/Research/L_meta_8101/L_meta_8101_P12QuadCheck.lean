import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Offers
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Partners
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 1500000
def BankMon (bank : Bank) (j k z o : Nat) : Prop :=
  ∀n:Fin (k+1),∀e:Fin (z+1),∀l:Fin (z-e.val+1),bank j n e o≤bank j n (e.val+l.val) o
instance (bank j k z o):Decidable (BankMon bank j k z o):=by unfold BankMon; infer_instance
theorem bankUp {bank j k z o n e l} (ok:BankMon bank j k z o) (nk:n≤k) (el:e≤l) (lz:l≤z) :
    bank j n e o≤bank j n l o:=by
  have h:=ok ⟨n,Nat.lt_succ_of_le nk⟩ ⟨e,by omega⟩ ⟨l-e,by change l-e<z-e+1; omega⟩
  simpa only [show e+(l-e)=l by omega] using h
def stop (bank:Bank) (G:Grid) (a k j:Nat) (D:Caps) (r s:Item) : Bool:=
  let n:=k-(r.n+s.n); let t:=k-(r.t+s.t)
  let E:=D.z-(en r.n r.h+en s.n s.h); let C:=D.z-(ce r.t r.g+ce s.t s.g)
  let pre:=D.z+D.x+r.h*(a-r.h-r.v)+s.h*(a-s.h-s.v)
  (List.range (n+1)).all fun i=>(G i t).all fun v=>
    decide (v.z≤E ∧ v.c≤C → pre+v.v+bank j (n-i) (E-v.z) (D.y+D.w)<k*(a-1)+1 ∨
      bank j (n-i) (E-v.z) (D.y+D.w)=0)
-- The stored bank uses 0 for an impossible ownership count, and 1 plus
-- the maximal omission contribution for a feasible one. Keep positivity
-- in the mathematical interface, even when demand alone would suffice.
def BankLive (bank:Bank) (j k : Nat) (D:Caps) (r s l b:Item) : Prop :=
  0<bank j (k-(r.n+s.n+l.n+b.n)) (D.z-(en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h)) (D.y+D.w)

theorem noStop {bank G a k j mode D r s l b}
    (fit:Fits4 bank a k j mode D r s l b) (live:BankLive bank j k D r s l b)
    (mono:BankMon bank j k D.z (D.y+D.w))
    (offer:∃v∈G (l.n+b.n) (l.t+b.t),Dominates v (plus (bid a mode l) (bid a mode b))) :
    stop bank G a k j D r s=false:=by
  obtain ⟨tt,nn,_,_,_,_,enl,_,cel,_,dm⟩:=fit
  obtain ⟨v,vg,vz,vc,vv⟩:=offer
  change v.z≤en l.n l.h+en b.n b.h at vz
  change v.c≤ce l.t l.g+ce b.t b.g at vc
  change gain mode a l.h+gain mode a b.h≤v.v at vv
  have tg:k-(r.t+s.t)=l.t+b.t:=by omega
  have ng:k-(r.n+s.n)-(l.n+b.n)=k-(r.n+s.n+l.n+b.n):=by omega
  have up:=bankUp mono (show k-(r.n+s.n+l.n+b.n)≤k from Nat.sub_le ..)
    (show D.z-(en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h)≤D.z-(en r.n r.h+en s.n s.h)-v.z by omega)
    (show D.z-(en r.n r.h+en s.n s.h)-v.z≤D.z by omega)
  apply Bool.eq_false_iff.mpr; intro test
  unfold stop at test; simp only [tg] at test
  have bnd:=List.all_eq_true.mp test (l.n+b.n) (List.mem_range.mpr (by omega))
  have fail:=of_decide_eq_true (List.all_eq_true.mp bnd v vg)
  rw [ng] at fail
  unfold BankLive at live; unfold gain at vv
  rcases fail ⟨by omega,by omega⟩ with no|no <;> omega

theorem partner4 {bank a k j mode D r s l b} (good:Valid k (a-k) D s) (fit:Fits4 bank a k j mode D r s l b) :
    s∈partners a k D r s.t:=by
  obtain ⟨_,nn,hh,vv,gg,bb,ee,ff,cc,xx,_⟩:=fit
  obtain ⟨hk,vu,n3,th,gh,bv,pr,cl⟩:=good
  unfold partners; apply List.mem_flatMap.mpr
  refine ⟨s.h,inBetween (max_le th (by omega)) hk,List.mem_flatMap.mpr
    ⟨s.v,inBetween (by omega) vu,List.mem_flatMap.mpr
      ⟨s.n,List.mem_range.mpr (Nat.lt_succ_of_le (le_min n3 pr.1.1)),?_⟩⟩⟩
  rw [ite_eq_left (show primary D 4 s.n s.h s.v ∧ r.n+s.n≤k ∧ en r.n r.h+en s.n s.h≤D.z ∧ r.n*r.v+s.n*s.v≤D.x from ⟨pr,by omega,by omega,ff⟩)]
  refine List.mem_flatMap.mpr ⟨s.g,inBetween (by omega) gh,List.mem_map.mpr ⟨s.b,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  exact ⟨inBetween (by omega) bv,decide_eq_true ⟨cl,by omega,xx⟩⟩

def pureTest (bank:Bank) (G:Grid) (a k j p maxMix:Nat) (D:Caps) (tr ts:Nat) : Bool :=
  if maxMix<k-(tr+ts) ∨ p≤1 ∧ 0<ts then true else
  (pool k (a-k) D tr).all fun r=>
    if primary D 3 r.n r.h r.v ∧ clear D 3 3 r.h r.v r.t r.g r.b then
      (partners a k D r ts).all fun s=>
        if (1<p ∨ s=zero) ∧ primary D 3 s.n s.h s.v ∧ clear D 3 3 s.h s.v s.t s.g s.b then
          stop bank G a k j D r s else true
    else true
def PureTested (bank:Bank) (G:Grid) (a k j p maxMix:Nat) (D:Caps) : Prop :=
  ∀tr:Fin (k+1),∀ts:Fin (k-tr.val+1),pureTest bank G a k j p maxMix D tr ts=true
instance (bank G a k j p m D):Decidable (PureTested bank G a k j p m D):=by unfold PureTested; infer_instance

theorem noFour {bank G a k j mode p count D maxMix}
    (v:FourProfile bank a k j mode p count D)
    (sound:GridSound G a k mode count D) (mono:BankMon bank j k D.z (D.y+D.w))
    (bound:∀r s,V3 k 0 D r → V3 k 0 D s → (count≤1 → s=zero) → (count=0 → r=zero) → r.t+s.t≤maxMix)
    (test:PureTested bank G a k j p maxMix D) : False:=by
  obtain ⟨r,s,l,b,rv,sv,pad,lv,bv,pb,pl,fit,live⟩:=v
  have sum:=fit.1
  have lim:=bound l b lv bv pb pl
  have g:=sound l b lv bv pb pl (by omega)
  have fail:=noStop fit live mono g
  have xs:=test ⟨r.t,by omega⟩ ⟨s.t,by change s.t<k-r.t+1; omega⟩
  have pw : p≤1 → s.t=0:=fun h=>congrArg Item.t (pad h)
  have z : ¬(maxMix<k-(r.t+s.t) ∨ p≤1 ∧ 0<s.t):=by omega
  simp only [pureTest,ite_eq_right z,List.all_eq_true] at xs
  have first:=xs r (inPool rv.1)
  rw [ite_eq_left rv.2] at first
  have sec:=List.all_eq_true.mp first s (partner4 sv.1 fit)
  rw [ite_eq_left (show (1<p ∨ s=zero) ∧ _ from ⟨by by_cases h:1<p; exact Or.inl h; exact Or.inr (pad (by omega)),sv.2⟩),fail] at sec
  contradiction
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noFour
