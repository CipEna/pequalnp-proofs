import PEqualNP.Research.L_meta_8101.L_meta_8101_P11SmallRows
namespace Cached8101.Cross.BlockBudget.Projected
def primaryOK (bank:Bank) (a k j mode:Nat) (D:Caps) (h v i w l:Nat):Prop:=
  ∃x y z:Fin 4,
   primary D 4 x h v ∧ primary D 4 y i w ∧ primary D 4 z l 0 ∧
   (let n:=x.val+y.val+z.val;let e:=en x h+en y i+en z l
    n≤k ∧ e≤D.z ∧ x.val*v+y.val*w≤D.x ∧
    k*(a-1)+1≤D.z+D.x+h*(a-h-v)+i*(a-i-w)+l*min mode (a-l)+bank j (k-n) (D.z-e) (D.y+D.w))
instance (bank a k j mode D h v i w l):Decidable (primaryOK bank a k j mode D h v i w l):=by
  unfold primaryOK;infer_instance
def backups (D:Caps) (h v:Nat):List (Nat×Nat×Nat):=
  (List.range (h+1)).flatMap fun t => (List.range (h+1)).flatMap fun g =>
    ((List.range (v+1)).filter fun b=>decide (clear D 4 4 h v t g b)).map fun b=>(t,g,b)
theorem backMem {k u D r} (good:Valid k u D r):(r.t,r.g,r.b)∈backups D r.h r.v:=by
  obtain ⟨_,_,_,th,gh,bv,_,ok⟩:=good
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ok⟩,rfl⟩⟩⟩
def backOK (k u:Nat) (D:Caps) (h v i w l:Nat):Bool:=
  (backups D h v).any fun (t,g,b)=>
    (backups D i w).any fun (t',g',b')=>
      if t+t'≤k ∧ k≤g+g'+D.y ∧ u≤b+b'+D.w ∧ t*b+t'*b'≤D.x then
        let tl:=k-t-t'
        decide (tl≤l) && (List.range (l+1)).any (fun gl=>
          decide (clear D 4 4 l 0 tl gl 0 ∧ ce t g+ce t' g'+ce tl gl≤D.z))
      else false
def clearAt (bank:Bank) (a k j mode:Nat) (D:Caps) (h:Nat):Prop:=
  ∀i:Fin (k+1),∀v w:Fin (a-k+1),∀l:Fin (k+1),
  k≤h+i.val → a-k≤v.val+w.val → (mode=0 → l.val=0) →
    primaryOK bank a k j mode D h v i w l → backOK k (a-k) D h v i w l=false
instance (bank a k j mode D h):Decidable (clearAt bank a k j mode D h):=by unfold clearAt;infer_instance
theorem exclude {bank a k j p mode D} (ok:∀h:Fin (k+1),clearAt bank a k j mode D h):
    ¬SmallProfile bank a k j p mode D:=by
  rintro ⟨r,s,l,rr,ss,_,ll,pad,fit⟩
  obtain ⟨tot,n,hs,vs,gs,bs,enb,nv,ces,tb,dem⟩:=fit
  have vb:l.v=0:=by have :=ll.2.1;omega
  have bb:l.b=0:=by have :=ll.2.2.2.2.2.1;omega
  have m:mode=0 → l.h=0:=fun eq=>congrArg Item.h (pad eq)
  have pr:primaryOK bank a k j mode D r.h r.v s.h s.v l.h:=
    ⟨⟨_,Nat.lt_succ_of_le rr.2.2.1⟩,⟨_,Nat.lt_succ_of_le ss.2.2.1⟩,⟨_,Nat.lt_succ_of_le ll.2.2.1⟩,
      rr.2.2.2.2.2.2.1,ss.2.2.2.2.2.2.1,(by simpa only [vb] using ll.2.2.2.2.2.2.1),n,enb,nv,dem⟩
  have nl:=ok ⟨_,Nat.lt_succ_of_le rr.1⟩ ⟨_,Nat.lt_succ_of_le ss.1⟩
    ⟨_,Nat.lt_succ_of_le rr.2.1⟩ ⟨_,Nat.lt_succ_of_le ss.2.1⟩ ⟨_,Nat.lt_succ_of_le ll.1⟩ hs vs m pr
  have back:backOK k (a-k) D r.h r.v s.h s.v l.h=true:=by
    refine List.any_eq_true.mpr ⟨_,backMem rr,List.any_eq_true.mpr ⟨_,backMem ss,?_⟩⟩
    dsimp only
    rw [ite_eq_left (show r.t+s.t≤k ∧ _ ∧ _ ∧ _ from ⟨by omega,gs,bs,tb⟩)]
    have eq:k-r.t-s.t=l.t:=by omega
    rw [eq,Bool.and_eq_true];refine ⟨decide_eq_true ll.2.2.2.1,List.any_eq_true.mpr ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le ll.2.2.2.2.1),
      decide_eq_true ⟨?_,ces⟩⟩⟩
    simpa only [vb,bb] using ll.2.2.2.2.2.2.2
  change backOK k (a-k) D r.h r.v s.h s.v l.h=false at nl
  rw [nl] at back;contradiction
end Cached8101.Cross.BlockBudget.Projected
#print axioms Cached8101.Cross.BlockBudget.Projected.exclude
