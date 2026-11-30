import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Partners
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 800000
/-- A projection retaining the holders outside the opposite fringe pencils. -/
def pieces (k u : Nat) (D : Caps) (t : Nat) : List (Nat×Nat) :=
  (List.range (k+1)).flatMap fun g => ((List.range (u+1)).filter fun b =>
    decide (t≤g+D.y ∧ clear D 4 4 g b t g b)).map fun b => (g,b)
theorem inPieces {k u D r} (ok : Valid k u D r) : (r.g,r.b)∈pieces k u D r.t:=by
  obtain ⟨hk,vu,_,th,gh,bv,_,cl⟩:=ok
  unfold pieces; apply List.mem_flatMap.mpr
  refine ⟨r.g,List.mem_range.mpr (Nat.lt_succ_of_le (gh.trans hk)),List.mem_map.mpr ⟨r.b,?_,rfl⟩⟩
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (bv.trans vu)),decide_eq_true ⟨th.trans cl.1,?_⟩⟩
  exact ⟨Nat.le_add_right _ _,Nat.le_add_right _ _,cl.2.2⟩
def projection (a k : Nat) (D : Caps) (tr ts : Nat) :=
  let tl:=k-tr-ts
  (pieces k (a-k) D tr).all fun (g,b) =>
    (pieces k (a-k) D ts).all fun (h,v) =>
      if k≤g+h+D.y ∧ a-k≤b+v+D.w ∧ tr*b+ts*v≤D.x then
        (pieces k 0 D tl).all fun (q,_) => decide (D.z<ce tr g+ce ts h+ce tl q)
      else true
def Projected (a k : Nat) (D : Caps) : Prop :=
  ∀tr : Fin (k+1),∀ts : Fin (k-tr.val+1),projection a k D tr ts=true
instance (a k D) : Decidable (Projected a k D):=by unfold Projected; infer_instance
theorem noProjection {bank a k j p mode D} (checked : Projected a k D) : ¬SmallProfile bank a k j p mode D:=by
  rintro ⟨r,s,l,rg,sg,_,lg,_,fit⟩
  obtain ⟨tot,_,_,_,gg,bb,_,_,cc,xx,_⟩:=fit
  have eq : k-r.t-s.t=l.t:=by omega
  have z:=checked ⟨r.t,by omega⟩ ⟨s.t,by change s.t<k-r.t+1; omega⟩
  change projection a k D r.t s.t=true at z
  simp only [projection,eq,List.all_eq_true] at z
  have t:=z (r.g,r.b) (inPieces rg) (s.g,s.b) (inPieces sg)
  change (if k≤r.g+s.g+D.y ∧ a-k≤r.b+s.b+D.w ∧ r.t*r.b+s.t*s.b≤D.x then _ else true)=true at t
  rw [ite_eq_left (show k≤r.g+s.g+D.y ∧ a-k≤r.b+s.b+D.w ∧ r.t*r.b+s.t*s.b≤D.x from ⟨gg,bb,xx⟩)] at t
  have denied:=of_decide_eq_true ((List.all_eq_true.mp t) (l.g,l.b) (inPieces lg))
  exact (Nat.not_lt_of_ge cc) denied
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noProjection
