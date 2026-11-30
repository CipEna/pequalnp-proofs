import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ExtraBudget
namespace Cached8101.Cross.BlockBudget
structure Item where
  n : Nat
  h : Nat
  v : Nat
  t : Nat
  g : Nat
  b : Nat
deriving Repr, DecidableEq
def zero : Item := ⟨0,0,0,0,0,0⟩
def Valid (k u : Nat) (D : Caps) (s : Item) : Prop :=
  s.h≤k ∧ s.v≤u ∧ s.n≤3 ∧ s.t≤s.h ∧ s.g≤s.h ∧ s.b≤s.v ∧
    primary D 4 s.n s.h s.v ∧ clear D 4 4 s.h s.v s.t s.g s.b
instance (k u D s) : Decidable (Valid k u D s):=by unfold Valid; infer_instance
def mixLimit (mode h o : Nat) : Prop := (mode=0 → h=0) ∧ (0<h → o≤mode)
theorem zeroValid (k u D) : Valid k u D zero:=by
  simp [Valid,zero,primary,LinearBudget.fits,clear,en,ce]
def Fits (bank : Bank) (a k j mode : Nat) (D : Caps) (r s l : Item) : Prop :=
  let n:=r.n+s.n+l.n
  let e:=en r.n r.h+en s.n s.h+en l.n l.h
  r.t+s.t+l.t=k ∧ n≤k ∧ k≤r.h+s.h ∧ a-k≤r.v+s.v ∧
  k≤r.g+s.g+D.y ∧ a-k≤r.b+s.b+D.w ∧ e≤D.z ∧ r.n*r.v+s.n*s.v≤D.x ∧
  ce r.t r.g+ce s.t s.g+ce l.t l.g≤D.z ∧ r.t*r.b+s.t*s.b≤D.x ∧
  k*(a-1)+1≤D.z+D.x+r.h*(a-r.h-r.v)+s.h*(a-s.h-s.v)+l.h*min mode (a-l.h)+
    bank j (k-n) (D.z-e) (D.y+D.w)
instance (bank a k j mode D r s l) : Decidable (Fits bank a k j mode D r s l):=by unfold Fits; infer_instance
def SmallProfile (bank : Bank) (a k j p mode : Nat) (D : Caps) : Prop :=
  ∃r s l : Item,Valid k (a-k) D r ∧ Valid k (a-k) D s ∧ (p≤1 → s=zero) ∧
    Valid k 0 D l ∧ (mode=0 → l=zero) ∧ Fits bank a k j mode D r s l

theorem twoItems {ι : Type} [DecidableEq ι] (I : Finset ι) (f : ι→Item) (P : Item→Prop)
    (emptyOK : P zero) (good : ∀i∈I,P (f i)) (small : I.card≤2) :
    ∃r s,P r ∧ P s ∧ (I.card≤1 → s=zero) ∧
      ∀g : Item→Nat,g zero=0 → (∑i∈I,g (f i))=g r+g s := by
  classical
  by_cases two : I.card=2
  · obtain ⟨i,j,ne,eq⟩:=Finset.card_eq_two.mp two
    refine ⟨f i,f j,good i (eq ▸ Finset.mem_insert_self _ _),good j (by simp [eq]),by omega,?_⟩
    intro g _; simp [eq,ne]
  by_cases one : I.card=1
  · obtain ⟨i,eq⟩:=Finset.card_eq_one.mp one
    exact ⟨f i,zero,good i (by simp [eq]),emptyOK,fun _ => rfl,fun g h => by simp [eq,h]⟩
  have empty : I=∅:=Finset.card_eq_zero.mp (by omega)
  exact ⟨zero,zero,emptyOK,emptyOK,fun _ => rfl,fun g h => by simp [empty,h]⟩

theorem oneItem {ι : Type} [DecidableEq ι] (I : Finset ι) (f : ι→Item) (P : Item→Prop)
    (emptyOK : P zero) (good : ∀i∈I,P (f i)) (small : I.card≤1) :
    ∃r,P r ∧ ∀g : Item→Nat,g zero=0 → (∑i∈I,g (f i))=g r:=by
  obtain ⟨r,s,rr,_,ss,sum⟩:=twoItems I f P emptyOK good (by omega)
  exact ⟨r,rr,fun g g0 => by simpa only [ss small,g0,Nat.add_zero] using sum g g0⟩
end Cached8101.Cross.BlockBudget
