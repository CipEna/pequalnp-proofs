import PEqualNP.Research.L_meta_8101.L_meta_8101_P12OwnerCap
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] core near vertices pureSigns omissions
set_option maxHeartbeats 800000
def V3 (k u : Nat) (D : Caps) (r : Item) := Valid k u D r ∧ primary D 3 r.n r.h r.v ∧ clear D 3 3 r.h r.v r.t r.g r.b
instance (k u D r) : Decidable (V3 k u D r):=by unfold V3; infer_instance
theorem empty3 (k u D) : V3 k u D zero:=by
  refine ⟨zeroValid ..,?_,?_⟩ <;> simp [zero,primary,LinearBudget.fits,clear,en,ce]
noncomputable def activeMix (K : Candidate) (f : V→OperandId 20) (c) :=
  (mixed K f c).filter fun i=>0<h K f c i
theorem sumActive {K f c} {R : ProfileRoute K f c} (F : FreeRoute K f c R)
    (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    (fn : Item→Nat) (fz : fn zero=0) :
    (∑i∈mixed K f c,fn (mixItem R F i))=∑i∈activeMix K f c,fn (mixItem R F i):=by
  classical
  apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro s sm no
  have hh : h K f c s=0:=by by_contra! pos; exact no (Finset.mem_filter.mpr ⟨sm,Nat.pos_of_ne_zero pos⟩)
  have hn:=R.holdBounds ho pref (d:=5) (fun q _ => maxDegree _ q) s
  have ht:=Finset.card_le_card (F.inHeld s)
  change F.t s≤h K f c s at ht
  have cg:=(FreeRoute.clearBounds K f c s).1
  have nn:R.n s=0:=by omega
  have tt:F.t s=0:=by omega
  have gg:FreeRoute.g K f c s=0:=by omega
  simpa [mixItem,zero,nn,tt,gg,hh] using fz

def Fits4 (bank : Bank) (a k j mode : Nat) (D : Caps) (r s l b : Item) : Prop :=
  let n:=r.n+s.n+l.n+b.n
  let e:=en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h
  r.t+s.t+l.t+b.t=k ∧ n≤k ∧ k≤r.h+s.h ∧ a-k≤r.v+s.v ∧
  k≤r.g+s.g+D.y ∧ a-k≤r.b+s.b+D.w ∧ e≤D.z ∧ r.n*r.v+s.n*s.v≤D.x ∧
  ce r.t r.g+ce s.t s.g+ce l.t l.g+ce b.t b.g≤D.z ∧ r.t*r.b+s.t*s.b≤D.x ∧
  k*(a-1)+1≤D.z+D.x+r.h*(a-r.h-r.v)+s.h*(a-s.h-s.v)+l.h*min mode (a-l.h)+b.h*min mode (a-b.h)+
    bank j (k-n) (D.z-e) (D.y+D.w)
def FourProfile (bank : Bank) (a k j mode p count : Nat) (D : Caps) : Prop :=
  ∃r s l b : Item,V3 k (a-k) D r ∧ V3 k (a-k) D s ∧ (p≤1 → s=zero) ∧
    V3 k 0 D l ∧ V3 k 0 D b ∧ (count≤1 → b=zero) ∧ (count=0 → l=zero) ∧ Fits4 bank a k j mode D r s l b ∧
    0<bank j (k-(r.n+s.n+l.n+b.n)) (D.z-(en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h)) (D.y+D.w)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.sumActive
