import PEqualNP.Research.L_meta_8101.L_meta_8101_P21Ledger
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
set_option maxHeartbeats 1800000
def roleGate (j:Fin 5) (m:Params) (h v:Nat):Prop:=
  (j=0 → m.p=1 → h=m.k ∧ v=m.u) ∧ (j=3 → h=0) ∧ (j=4 → 0<h)
instance (j m h v):Decidable (roleGate j m h v):=by unfold roleGate;infer_instance
def backGate (j:Fin 5) (m:Params) (h v n t g b:Nat):Prop:=
  (if j=1 then t=0 ∧ g=0 ∧ b=0 else clear m.D m.d m.r h v t g b) ∧ (j=0 → n≤t)
instance (j m h v n t g b):Decidable (backGate j m h v n t g b):=by unfold backGate;infer_instance
def omitGate (j:Fin 5) (m:Params) (u w:Nat):Prop:=
  if j=1 then u+w≤m.d ∧ u≤m.D.y ∧ w≤m.D.w else u+w≤(if j=4 then 1 else 5)
instance (j m u w):Decidable (omitGate j m u w):=by unfold omitGate;infer_instance
def Scan (m:Params) (pay:Atom→Bool):Prop:=
  ∀j:Fin 5,0<m.num j → ∀h:Fin (m.k+1),∀v:Fin (m.u+1),roleGate j m h v →
  ∀n:Fin (min 3 h.val+1),primary m.D m.d n h v →
  ∀t:Fin ((if j=1 then 0 else h.val)+1),∀g:Fin ((if j=1 then 0 else h.val)+1),∀b:Fin ((if j=1 then 0 else v.val)+1),
  backGate j m h v n t g b →
  (if j=0 then pay ⟨j,n,h,v,t,g,b,m.k-h,m.u-v⟩=true else
  ∀mt:Fin (m.k-h.val+1),∀mf:Fin (m.u-v.val+1),omitGate j m mt mf → pay ⟨j,n,h,v,t,g,b,mt,mf⟩=true)
instance (m pay):Decidable (Scan m pay):=by unfold Scan;infer_instance
theorem scanAll {m pay} (ok:Scan m pay):∀s,Local m s → 0<m.num s.role → pay s=true:=by
  rintro ⟨j,n,h,v,t,g,b,mt,mf⟩ loc pos
  obtain ⟨ub,vb,n3,nh,pr,th,gh,bv,clr,pure,idle,paired,lt,lf,om⟩:=loc
  change h≤m.k at ub;change v≤m.u at vb;change n≤3 at n3;change n≤h at nh
  change primary m.D m.d n h v at pr;change t≤h at th;change g≤h at gh;change b≤v at bv
  simp only [Atom.extra,beq_iff_eq] at clr
  change (if j=1 then t=0 ∧ g=0 ∧ b=0 else clear m.D m.d m.r h v t g b) at clr
  change ((j==0)=true → n≤t ∧ _) at pure
  have pu:j=0 → n≤t ∧ (m.p=1 → h=m.k ∧ v=m.u):=fun eq=>pure (beq_iff_eq.mpr eq)
  have s:=ok j pos ⟨_,Nat.lt_succ_of_le ub⟩ ⟨_,Nat.lt_succ_of_le vb⟩ ⟨fun e=>(pu e).2,idle,paired⟩
    ⟨_,Nat.lt_succ_of_le (le_min n3 nh)⟩ pr
  have t0:j=1 → t=0 ∧ g=0 ∧ b=0:=fun eq=>by simpa only [eq,ite_true] using clr
  have lim (x y:Nat) (le:x≤y) (zero:j=1 → x=0):x<(if j=1 then 0 else y)+1:=by
    by_cases eq:j=1
    · simp [eq,zero eq]
    · simp [eq];omega
  specialize s ⟨t,lim _ _ th (fun e=>(t0 e).1)⟩
    ⟨g,lim _ _ gh (fun e=>(t0 e).2.1)⟩
    ⟨b,lim _ _ bv (fun e=>(t0 e).2.2)⟩ ⟨clr,fun e=>(pu e).1⟩
  by_cases z:j=0
  · simp only [z,ite_true,Fin.val_mk] at s
    change (if ((j==0)=true) then mt=m.k-h ∧ mf=m.u-v else _) at om
    have both:mt=m.k-h ∧ mf=m.u-v:=by simpa only [z,beq_self_eq_true,ite_true] using om
    simpa only [z,both.1,both.2] using s
  · simp only [z,ite_false,Fin.val_mk] at s
    exact s ⟨_,Nat.lt_succ_of_le lt⟩ ⟨_,Nat.lt_succ_of_le lf⟩ (by simpa [Atom.pure,Atom.extra,z,omitGate] using om)
theorem scanSound {m pay W a} (cost:∀s,pay s=true → 0≤W.bill a m s) (ok:Scan m pay):Check W a m:=
  fun s h p=>cost s (scanAll ok s h p)
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.scanSound
