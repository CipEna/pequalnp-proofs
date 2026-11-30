import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TriplePrimary
namespace Cached8101.Cross.BlockBudget.Triple16
set_option maxHeartbeats 1000000
theorem impossible (r s l:Item) (live:feasible r s l):False:=by
  obtain ⟨vr,vs,vl,n,e,x,h,v,dem,t,g,b,cz,cx⟩:=live
  let N':=total N r s l;let E':=total E r s l
  have bank:=bbEq ⟨7-N',Nat.lt_succ_of_le (Nat.sub_le ..)⟩ ⟨6-E',Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  have good:enough (pr r) (pr s) (pr l):=by
    refine ⟨n,e,x,h,v,?_⟩
    change 43≤6+total M r s l+bb (7-N') (6-E')
    rw [bank];exact dem
  have all:=allLanes ⟨r.h,Nat.lt_succ_of_le vr.1⟩
  have groups:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ (memOpts vr)) _ (inAll vs)) _ (inAll vl)) good
  have core (a:Item) (valid:Three.Valid 7 4 D a): a.t≤a.h ∧ (2≤a.v → a.t≤3):=by
    obtain ⟨_,_,_,th,_,_,_,_,vb,_,_,_,_,_,_,_,fr⟩:=valid
    change a.v≤a.b+1 at vb
    exact ⟨th,fun two=>fr (by omega)⟩
  obtain ⟨rt,rv⟩:=core r vr;obtain ⟨st,sv⟩:=core s vs;obtain ⟨lt,lv⟩:=core l vl
  change r.t+s.t+l.t=7 at t
  change 3≤r.b+s.b+l.b at b
  change r.t*r.b+s.t*s.b+l.t*l.b≤5 at cx
  change (r.h≤2 ∧ s.h≤2 ∧ 2≤l.v) ∨ (r.h≤2 ∧ l.h≤2 ∧ 2≤s.v) ∨ (s.h≤2 ∧ l.h≤2 ∧ 2≤r.v) at groups
  have low:2≤r.t ∧ 2≤s.t ∧ 2≤l.t:=by
    rcases groups with ⟨hr,hs,hv⟩|⟨hr,hl,hv⟩|⟨hs,hl,hv⟩
    · have :=lv hv;omega
    · have :=sv hv;omega
    · have :=rv hv;omega
  have x1:=Nat.mul_le_mul_right r.b low.1
  have x2:=Nat.mul_le_mul_right s.b low.2.1
  have x3:=Nat.mul_le_mul_right l.b low.2.2
  omega
end Cached8101.Cross.BlockBudget.Triple16
#print axioms Cached8101.Cross.BlockBudget.Triple16.impossible
