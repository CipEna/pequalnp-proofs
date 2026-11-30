import PEqualNP.Research.L_meta_8101.L_meta_8101_P17PrimaryData
namespace Cached8101.Cross.BlockBudget.Cert17
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
def backPool:Prim→List Item
| ⟨0,5,1⟩=>[⟨0,5,1,0,2,0⟩,⟨0,5,1,0,2,1⟩,⟨0,5,1,0,3,0⟩,⟨0,5,1,0,3,1⟩,⟨0,5,1,0,4,0⟩,⟨0,5,1,0,4,1⟩,⟨0,5,1,0,5,0⟩,⟨0,5,1,0,5,1⟩,⟨0,5,1,1,2,0⟩,⟨0,5,1,1,2,1⟩,⟨0,5,1,1,3,0⟩,⟨0,5,1,1,3,1⟩,⟨0,5,1,1,4,0⟩,⟨0,5,1,2,2,0⟩,⟨0,5,1,2,3,0⟩,⟨0,5,1,3,2,0⟩,⟨0,5,1,3,3,0⟩]
| ⟨1,1,0⟩=>[⟨1,1,0,0,0,0⟩,⟨1,1,0,0,1,0⟩,⟨1,1,0,1,0,0⟩,⟨1,1,0,1,1,0⟩]
| ⟨2,2,0⟩=>[⟨2,2,0,0,0,0⟩,⟨2,2,0,0,1,0⟩,⟨2,2,0,0,2,0⟩,⟨2,2,0,1,0,0⟩,⟨2,2,0,1,1,0⟩,⟨2,2,0,1,2,0⟩,⟨2,2,0,2,0,0⟩,⟨2,2,0,2,1,0⟩,⟨2,2,0,2,2,0⟩]
| ⟨2,3,0⟩=>[⟨2,3,0,0,0,0⟩,⟨2,3,0,0,1,0⟩,⟨2,3,0,0,2,0⟩,⟨2,3,0,0,3,0⟩,⟨2,3,0,1,0,0⟩,⟨2,3,0,1,1,0⟩,⟨2,3,0,1,2,0⟩,⟨2,3,0,1,3,0⟩,⟨2,3,0,2,0,0⟩,⟨2,3,0,2,1,0⟩,⟨2,3,0,2,2,0⟩,⟨2,3,0,2,3,0⟩,⟨2,3,0,3,0,0⟩,⟨2,3,0,3,1,0⟩,⟨2,3,0,3,2,0⟩,⟨2,3,0,3,3,0⟩]
| ⟨3,3,0⟩=>[⟨3,3,0,0,0,0⟩,⟨3,3,0,0,1,0⟩,⟨3,3,0,0,2,0⟩,⟨3,3,0,0,3,0⟩,⟨3,3,0,1,0,0⟩,⟨3,3,0,1,1,0⟩,⟨3,3,0,1,2,0⟩,⟨3,3,0,1,3,0⟩,⟨3,3,0,2,0,0⟩,⟨3,3,0,2,1,0⟩,⟨3,3,0,2,2,0⟩,⟨3,3,0,2,3,0⟩,⟨3,3,0,3,0,0⟩,⟨3,3,0,3,1,0⟩,⟨3,3,0,3,2,0⟩,⟨3,3,0,3,3,0⟩]
| _=>[]
def balanced (r s l:Item):Prop:=
  r.t+s.t+l.t=8 ∧ 8≤r.g+s.g+3 ∧ ce r.t r.g+ce s.t s.g+ce l.t l.g≤10 ∧ r.t*r.b+s.t*s.b≤1
instance (r s l):Decidable (balanced r s l):=by unfold balanced;infer_instance
def lane (x:Prim×Prim×Prim):Bool:=(backPool x.1).all fun r=>(backPool x.2.1).all fun s=>(backPool x.2.2).all fun l=>
  decide (balanced r s l → (r,s,l)∈profiles)
def supported:List Prim:=[⟨0,5,1⟩,⟨1,1,0⟩,⟨2,2,0⟩,⟨2,3,0⟩,⟨3,3,0⟩]
theorem covered:shapes.all (fun x=>decide (x.1∈supported ∧ x.2.1∈supported ∧ x.2.2∈supported))=true:=by decide +kernel
theorem backData:∀p∈supported,∀t:Fin (p.h+1),∀g:Fin (p.h+1),∀b:Fin (p.v+1),
  clear D 3 3 p.h p.v t g b → (⟨p.n,p.h,p.v,t,g,b⟩:Item)∈backPool p:=by
  intro p hp
  simp only [supported,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
theorem backMem {r:Item} {u} (rr:Three.Valid 8 u D r) (h:project r∈supported):r∈backPool (project r):=by
  obtain ⟨_,_,_,th,gh,bv,_,c⟩:=rr
  exact backData (project r) h ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ c
end Cached8101.Cross.BlockBudget.Cert17
