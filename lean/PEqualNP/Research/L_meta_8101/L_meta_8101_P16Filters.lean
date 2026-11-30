import PEqualNP.Research.L_meta_8101.L_meta_8101_P16TagPair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15PhysicalProjections
namespace Cached8101.Cross.BlockBudget.Filter16
def primaryPair (bank tb:Bank) (extra:Bool) (a k j:Nat) (D:Caps) (h v i w:Nat):Prop:=
  ∃x y:Fin 4,primary D 4 x h v ∧ primary D 4 y i w ∧
    (let n:=x.val+y.val;let e:=en x h+en y i
     n≤k ∧ e≤D.z ∧ x.val*v+y.val*w≤D.x ∧
     k*(a-1)+1≤D.z+D.x+h*(a-h-v)+i*(a-i-w)+bank j (k-n) (D.z-e) (D.y+D.w) ∧
     (extra=true → tagFits tb k j D x h y i))
instance (bank tb extra a k j D h v i w):Decidable (primaryPair bank tb extra a k j D h v i w):=by unfold primaryPair;infer_instance
abbrev Back:=Nat×Nat×Nat
def wanted (kind:Nat) (r s:Back):Prop:=match kind with
  | 0=>False
  | 1=>(r.1=2 ∧ 2≤r.2.1 ∧ s.1=4 ∧ 1≤s.2.1) ∨ (s.1=2 ∧ 2≤s.2.1 ∧ r.1=4 ∧ 1≤r.2.1)
  | 2=>(4≤r.1 ∧ 1≤r.2.1) ∨ (3≤r.1 ∧ 2≤r.2.1) ∨ (4≤s.1 ∧ 1≤s.2.1) ∨ (3≤s.1 ∧ 2≤s.2.1)
  | 3=>(5≤r.1 ∧ 1≤r.2.1) ∨ (5≤s.1 ∧ 1≤s.2.1)
  | 4=>(1≤r.1 ∧ 4≤r.2.2) ∨ (1≤s.1 ∧ 4≤s.2.2)
  | _=>(4≤r.1 ∧ 1≤r.2.1) ∨ (4≤s.1 ∧ 1≤s.2.1)
instance (kind r s):Decidable (wanted kind r s):=by unfold wanted;split <;> infer_instance
def allowed (k u:Nat) (D:Caps) (r s:Back):Prop:=
  r.1+s.1=k ∧ k≤r.2.1+s.2.1+D.y ∧ u≤r.2.2+s.2.2+D.w ∧ ce r.1 r.2.1+ce s.1 s.2.1≤D.z ∧ r.1*r.2.2+s.1*s.2.2≤D.x
instance (k u D r s):Decidable (allowed k u D r s):=by unfold allowed;infer_instance
def goodBack (kind k u:Nat) (D:Caps) (h v i w:Nat):Bool:=
  (Projected.backups D h v).all fun r=>(Projected.backups D i w).all fun s=>decide (allowed k u D r s → wanted kind r s)
def row (kind:Nat) (bank tb:Bank) (extra:Bool) (a k j:Nat) (D:Caps) (h:Nat):Prop:=
  ∀i:Fin (k+1),∀v w:Fin (a-k+1),k≤h+i.val → a-k≤v.val+w.val →
  primaryPair bank tb extra a k j D h v i w → goodBack kind k (a-k) D h v i w=true
instance (kind bank tb extra a k j D h):Decidable (row kind bank tb extra a k j D h):=by unfold row;infer_instance
abbrev back (r:Item):Back:=(r.t,r.g,r.b)
theorem applyFilter {kind bank tb extra a k j D r s} (rows:∀h:Fin (k+1),row kind bank tb extra a k j D h)
    (rr:Valid k (a-k) D r) (ss:Valid k (a-k) D s) (fit:Fits bank a k j 0 D r s zero)
    (tag:extra=true → tagFits tb k j D r.n r.h s.n s.h):wanted kind (back r) (back s):=by
  obtain ⟨tot,n,hs,vs,gs,bs,enb,nv,ces,tb',dem⟩:=fit
  simp only [zero,en,Nat.zero_mul,Nat.add_zero] at tot n enb ces dem
  have pr:primaryPair bank tb extra a k j D r.h r.v s.h s.v:=
    ⟨⟨_,Nat.lt_succ_of_le rr.2.2.1⟩,⟨_,Nat.lt_succ_of_le ss.2.2.1⟩,rr.2.2.2.2.2.2.1,ss.2.2.2.2.2.2.1,n,enb,nv,dem,tag⟩
  have v:=rows ⟨_,Nat.lt_succ_of_le rr.1⟩ ⟨_,Nat.lt_succ_of_le ss.1⟩ ⟨_,Nat.lt_succ_of_le rr.2.1⟩ ⟨_,Nat.lt_succ_of_le ss.2.1⟩ hs vs pr
  have t:=List.all_eq_true.mp (List.all_eq_true.mp v _ (Projected.backMem rr)) _ (Projected.backMem ss)
  exact (of_decide_eq_true t) ⟨tot,gs,bs,ces,tb'⟩
end Cached8101.Cross.BlockBudget.Filter16
#print axioms Cached8101.Cross.BlockBudget.Filter16.applyFilter
