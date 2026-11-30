import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SmallCert
namespace Cached8101.Cross.BlockBudget.Scheme18
open SqCert17 (Pr Ba pr ba balanced primaryFit)
abbrev T := Pr × Pr × Pr
def weakPay (t g v:Nat):Nat:=if 2≤t ∧ 3≤g then 0 else v
def side (r s:Item):Prop:=2≤r.g ∧ s.v=0
instance (r s):Decidable (side r s):=by unfold side;infer_instance
def bills (r s l:Item):Nat:=r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+l.h
def small (D:Caps) (r s l:Item) (vm:Nat):Prop:=D.z≠11 ∧ (side r s ∨ side s r) ∧
  (D.z=10 → vm≤1 ∧ r.n+s.n+l.n=5 ∧ en r.n r.h+en s.n s.h+en l.n l.h=8 ∧
     D.z+D.x+bills r s l+3*(D.y+D.w)<56) ∧
  (D.z=12 → vm=0 ∧ D.z+D.x+bills r s l+1*(D.y+D.w)<56)
instance (D r s l vm):Decidable (small D r s l vm):=by unfold small;infer_instance
def primTest (D:Caps) (P M:List Pr) (ks:List T):Bool:=
  P.all fun r=>P.all fun s=>M.all fun l=>decide (primaryFit 7 1 D r s l → (r,s,l)∈ks)
abbrev makeItem (r:Pr) (b:Ba):Item:=⟨r.n,r.h,r.v,b.t,b.g,b.b⟩
def bt (D:Caps) (B:Nat→Nat→List Ba) (q:T):Bool:=
  let (r,s,l):=q
  (B r.h r.v).all fun a=>(B s.h s.v).all fun b=>(B l.h l.v).all fun c=>
    decide (balanced 7 D a b c → ∀v:Fin 3,
      2≤weakPay a.t a.g r.v+weakPay b.t b.g s.v+v.val →
      r.n*r.v+s.n*s.v+l.n*v.val≤D.x → small D (makeItem r a) (makeItem s b) (makeItem l c) v.val)
theorem classify {D P M ks B}
    (pureOK:∀r:Item,Five17.Valid 7 2 D r → pr r∈P)
    (mixOK:∀r:Item,Five17.Valid 7 0 D r → pr r∈M)
    (backOK:∀h:Fin 8,∀v:Fin 3,∀t g:Fin (h.val+1),∀b:Fin (v.val+1),
      clear D 5 5 h v t g b → (⟨t,g,b⟩:Ba)∈B h v)
    (pc:primTest D P M ks=true) (bc:ks.all (bt D B)=true)
    {r s l:Item} (rr:Five17.Valid 7 2 D r) (ss:Five17.Valid 7 2 D s) (ll:Five17.Valid 7 0 D l)
    (fit:Fits SquareBank17.bound 9 7 2 1 D r s l) (tag:Five17.TagFit SquareBank17.bound 7 2 1 D r s l)
    {v:Nat} (v2:v≤2) (cover:2≤weakPay r.t r.g r.v+weakPay s.t s.g s.v+v)
    (charge:r.n*r.v+s.n*s.v+l.n*v≤D.x):small D r s l v:=by
  obtain ⟨tot,n,h,vv,g,b,e,x,z,w,dem⟩:=fit
  have good:primaryFit 7 1 D (pr r) (pr s) (pr l):=⟨n,h,vv,e,x,dem,tag⟩
  have p:=(List.all_eq_true.mp pc) _ (pureOK r rr)
  have q:=(List.all_eq_true.mp p) _ (pureOK s ss)
  have key' := of_decide_eq_true ((List.all_eq_true.mp q) _ (mixOK l ll)) good
  have step:=(List.all_eq_true.mp bc) _ key'
  have hold {i:Item} {u} (live:Five17.Valid 7 u D i) (lim:u≤2):ba i∈B i.h i.v:=by
    obtain ⟨hk,vu,_,th,gh,bv,_,cl⟩:=live
    exact backOK ⟨i.h,Nat.lt_succ_of_le hk⟩ ⟨i.v,Nat.lt_succ_of_le (vu.trans lim)⟩ ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ cl
  have hr:=(List.all_eq_true.mp step) _ (hold rr le_rfl)
  have hs:=(List.all_eq_true.mp hr) _ (hold ss le_rfl)
  exact of_decide_eq_true ((List.all_eq_true.mp hs) _ (hold ll (by decide))) ⟨tot,g,b,z,w⟩ ⟨v,by omega⟩ cover charge
end Cached8101.Cross.BlockBudget.Scheme18
