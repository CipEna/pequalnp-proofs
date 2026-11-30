import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Quad
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 1000000
structure Offer where
  z : Nat
  c : Nat
  v : Nat
deriving DecidableEq, Repr
abbrev Grid := Nat→Nat→List Offer
def gain (mode a h : Nat):=h*min mode (a-h)
def bid (a mode : Nat) (r : Item) : Offer:=⟨en r.n r.h,ce r.t r.g,gain mode a r.h⟩
def plus (v w : Offer) : Offer:=⟨v.z+w.z,v.c+w.c,v.v+w.v⟩
def Dominates (s v : Offer) : Prop:=s.z≤v.z ∧ s.c≤v.c ∧ v.v≤s.v
instance (s v) : Decidable (Dominates s v):=by unfold Dominates; infer_instance
def Has (ls:List Offer) (v : Offer) := (ls.any fun s=>decide (Dominates s v))=true
instance (ls v) : Decidable (Has ls v):=by unfold Has; infer_instance
theorem getOffer {ls v} (h:Has ls v):∃s∈ls,Dominates s v:=by
  obtain ⟨s,sm,hh⟩:=List.any_eq_true.mp h; exact ⟨s,sm,of_decide_eq_true hh⟩

def Slim (y n h t g : Nat) : Prop := n≤h ∧ (0<n → h≤4) ∧ (2≤n → h≤3) ∧
  t≤h ∧ g≤h ∧ h≤g+y ∧ (2≤t → g≤1+(2-(t-g))) ∧ (2≤g → t≤3) ∧
  (0<t → g≤4) ∧ (g<t → g≤3) ∧ (0<g → t≤4)
instance (y n h t g) : Decidable (Slim y n h t g):=by unfold Slim; infer_instance
theorem slimOf {k D r} (v:V3 k 0 D r) : Slim D.y r.n r.h r.t r.g:=by
  obtain ⟨⟨hk,vz,n3,th,gh,bv,_⟩,⟨⟨nh,lim,small⟩,_⟩,cl⟩:=v
  obtain ⟨hy,_,_,_,two,more,pos,uncl,gr,_⟩:=cl
  have eq:r.v=0:=by omega
  have be:r.b=0:=by omega
  simp only [eq,be,Nat.add_zero,Nat.sub_zero] at *
  exact ⟨nh,lim,small,th,gh,hy,two,more,pos,uncl,gr⟩

def SingleOK (G : Grid) (a k mode y : Nat) : Prop :=
  ∀n:Fin 4,∀h:Fin (k+1),∀t:Fin (h.val+1),∀g:Fin (h.val+1),Slim y n h t g →
    Has (G n t) ⟨en n h,ce t g,gain mode a h⟩
instance (G a k mode y) : Decidable (SingleOK G a k mode y):=by unfold SingleOK; infer_instance
def DoubleOK (G H : Grid) (k : Nat) : Prop :=
  ∀n:Fin 4,∀m:Fin 4,∀t:Fin (k+1),∀u:Fin (k-t.val+1),
    ((G n t).all fun v=>(G m u).all fun w=>decide (Has (H (n.val+m.val) (t.val+u.val)) (plus v w)))=true
instance (G H k):Decidable (DoubleOK G H k):=by unfold DoubleOK; infer_instance

theorem singleActual {G a k mode D r} (ok:SingleOK G a k mode D.y) (v:V3 k 0 D r) :
    ∃s∈G r.n r.t,Dominates s (bid a mode r):=by
  have good:=v.1
  exact getOffer (ok ⟨_,Nat.lt_succ_of_le good.2.2.1⟩ ⟨_,Nat.lt_succ_of_le good.1⟩
    ⟨_,Nat.lt_succ_of_le good.2.2.2.1⟩ ⟨_,Nat.lt_succ_of_le good.2.2.2.2.1⟩ (slimOf v))

def GridSound (G : Grid) (a k mode count : Nat) (D : Caps) : Prop :=
  ∀r s,V3 k 0 D r → V3 k 0 D s → (count≤1 → s=zero) → (count=0 → r=zero) → r.t+s.t≤k →
    ∃v∈G (r.n+s.n) (r.t+s.t),Dominates v (plus (bid a mode r) (bid a mode s))
theorem oneSound {G a k mode D} (ok:SingleOK G a k mode D.y) {count} (le:count≤1) :
    GridSound G a k mode count D:=by
  intro r s rv _ pad _ _; subst_vars
  rw [pad le]; simpa [zero,plus,bid,en,ce,gain] using singleActual ok rv
theorem twoSound {G H a k mode D} (ok:SingleOK G a k mode D.y) (join:DoubleOK G H k) {count} :
    GridSound H a k mode count D:=by
  intro r s rv sv _ _ ts
  obtain ⟨v,vm,vz,vc,vv⟩:=singleActual ok rv
  obtain ⟨w,wm,wz,wc,wv⟩:=singleActual ok sv
  have j:=join ⟨r.n,Nat.lt_succ_of_le rv.1.2.2.1⟩ ⟨s.n,Nat.lt_succ_of_le sv.1.2.2.1⟩
    ⟨r.t,by omega⟩ ⟨s.t,by change s.t<k-r.t+1; omega⟩
  obtain ⟨x,xm,xz,xc,xv⟩:=getOffer (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp j v vm) w wm))
  exact ⟨x,xm,xz.trans (Nat.add_le_add vz wz),xc.trans (Nat.add_le_add vc wc),(Nat.add_le_add vv wv).trans xv⟩
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.twoSound
