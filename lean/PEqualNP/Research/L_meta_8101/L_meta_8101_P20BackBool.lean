import PEqualNP.Research.L_meta_8101.L_meta_8101_P20FastBool
namespace Cached8101.Cross.BlockBudget.Owners20.Seven
open SqCert17 (Ba)
set_option maxHeartbeats 1000000
def canPair (D:Caps) (a b:Ba):Prop:=a.t+b.t≤7 ∧ 7≤a.g+b.g+D.y ∧ 2≤a.b+b.b+D.w ∧
  a.t*a.b+b.t*b.b≤D.x ∧ ce a.t a.g+ce b.t b.g≤D.z
instance (D a b):Decidable (canPair D a b):=by unfold canPair;infer_instance
def backupsOK (D:Caps) (B:Nat→Nat→List Ba) (ks:List Key) (out:List State):Bool:=
 ks.all fun q=>(B q.a q.v).all fun a=>(B q.b q.w).all fun b=>
   if canPair D a b then (B q.m 0).all fun m=>if a.t+b.t+m.t=7 then
    [true,false].all fun yes=>if backFit D q a b m yes then
      decide ((⟨decide (q.mv=0),yes,q.floor,upper q a b m yes⟩:State)∈out)
     else true
    else true
   else true
theorem backupsSound {D B ks out} (pass:backupsOK D B ks out=true):backTest D B ks out:=by
  intro q qm a am b bm m mm yes good
  have ⟨sum,gg,bb,ec,ex⟩:=good.1
  have prior:canPair D a b:=⟨by omega,gg,bb,ex,by omega⟩
  have eq:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pass _ qm) _ am) _ bm
  rw [if_pos prior] at eq
  have tail:=List.all_eq_true.mp eq _ mm;rw [if_pos sum] at tail
  have fin:=List.all_eq_true.mp tail yes (by cases yes <;> decide)
  rw [if_pos good] at fin;exact of_decide_eq_true fin
end Cached8101.Cross.BlockBudget.Owners20.Seven
#print axioms Cached8101.Cross.BlockBudget.Owners20.Seven.backupsSound
