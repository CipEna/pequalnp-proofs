import PEqualNP.Defs
namespace Cached8101.ScoreTable
@[ext] structure S where
  t : Nat
  a : Nat
  b : Nat
  z : Nat
  y : Nat
deriving DecidableEq, Repr
def box (t a b : Nat) : S:=⟨t,a,b,a*(t-1),b*t⟩
def plus (v w : S) : S:=⟨v.t+w.t,v.a+w.a,v.b+w.b,v.z+w.z,v.y+w.y⟩
def dom (v w : S) : Prop:= v.t=w.t ∧ w.a≤v.a ∧ w.b≤v.b ∧ v.z≤w.z ∧ v.y≤w.y
instance (v w : S) : Decidable (dom v w):=by unfold dom; infer_instance
theorem refl (v : S) : dom v v:=⟨rfl,le_refl _,le_refl _,le_refl _,le_refl _⟩
theorem trans {u v w} (h : dom u v) (g : dom v w) : dom u w:=
  ⟨h.1.trans g.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,h.2.2.2.1.trans g.2.2.2.1,h.2.2.2.2.trans g.2.2.2.2⟩
theorem adds {u v w s} (h : dom u w) (g : dom v s) : dom (plus u v) (plus w s):=
  ⟨congrArg₂ Nat.add h.1 g.1,Nat.add_le_add h.2.1 g.2.1,Nat.add_le_add h.2.2.1 g.2.2.1,
   Nat.add_le_add h.2.2.2.1 g.2.2.2.1,Nat.add_le_add h.2.2.2.2 g.2.2.2.2⟩
def allowed (k r d u : Nat) (s : S) := s.t≤k ∧ s.a≤s.t ∧ s.b≤u ∧ (0<s.a → s.t≤r+1) ∧
  (0<s.b → s.t≤r) ∧ (s.a<s.t → s.a+s.b≤d) ∧ (0<s.t → s.a+s.b≤d+1) ∧ s.z=s.a*(s.t-1) ∧ s.y=s.b*s.t
def okay (k : Nat) (full : Bool) (s : S) := s.t≤k ∧ (full=true → s.t=k) ∧ s.z+s.y≤13
instance (k full s) : Decidable (okay k full s):=by unfold okay; infer_instance
def check (k : Nat) (full : Bool) (L R O : List S) := L.all fun v => R.all fun w =>
  !decide (okay k full (plus v w)) || O.any (fun a => decide (dom a (plus v w)))
theorem extract {k full L R O} (ok : check k full L R O=true) {a b v w}
    (av : a∈L) (bw : b∈R) (h : dom a v) (g : dom b w) (fit : okay k full (plus v w)) :
    ∃s∈O,dom s (plus v w) := by
  have d:=adds h g
  have less : okay k full (plus a b):=⟨d.1 ▸ fit.1,fun hf => d.1.trans (fit.2.1 hf),
    (Nat.add_le_add d.2.2.2.1 d.2.2.2.2).trans fit.2.2⟩
  have m:=List.all_eq_true.mp (List.all_eq_true.mp ok a av) b bw
  simp only [less,decide_true,Bool.not_true,Bool.false_or,List.any_eq_true,decide_eq_true_eq] at m
  obtain ⟨s,sm,sd⟩:=m
  exact ⟨s,sm,trans sd d⟩
structure Table (k r d u : Nat) where
  one : List S
  two : List S
  three : List S
  four : List S
  first : ∀s,allowed k r d u s → s∈one
  pairs : check k false one one two=true
  triples : check k true two one three=true
  quads : check k true two two four=true
def Table.get {k r d u} (D : Table k r d u) (n : Nat) := if n=2 then D.two else if n=3 then D.three else D.four
def total {n} (v : Fin n→S) : S:=⟨∑j,(v j).t,∑j,(v j).a,∑j,(v j).b,∑j,(v j).z,∑j,(v j).y⟩

theorem reduce {k r d u n} (D : Table k r d u) (v : Fin n→S) (allowed' : ∀i,allowed k r d u (v i))
    (range : n=2 ∨ n=3 ∨ n=4) (whole : okay k true (total v)) :
    ∃s∈D.get n,dom s (total v) := by
  have one (i) := D.first _ (allowed' i)
  rcases range with rfl|rfl|rfl
  · have eq : total v=plus (v 0) (v 1):=by ext <;> simp [total,plus,Fin.sum_univ_succ]
    rw [eq] at whole ⊢
    exact extract D.pairs (one 0) (one 1) (refl _) (refl _) ⟨whole.1,by simp,whole.2.2⟩
  · let X:=plus (v 0) (v 1)
    have eq : total v=plus X (v 2):=by ext <;> simp [total,plus,X,Fin.sum_univ_succ,Nat.add_assoc]
    rw [eq] at whole ⊢
    obtain ⟨s,sm,sd⟩:=extract D.pairs (one 0) (one 1) (refl _) (refl _) (show okay k false X by
      obtain ⟨l,_,h⟩:=whole; unfold okay; change X.t+(v 2).t≤k at l; change X.z+_+(X.y+_)≤13 at h; exact ⟨by omega,by simp,by omega⟩)
    exact extract D.triples sm (one 2) sd (refl _) whole
  · let X:=plus (v 0) (v 1)
    let Y:=plus (v 2) (v 3)
    have eq : total v=plus X Y:=by ext <;> simp [total,plus,X,Y,Fin.sum_univ_succ,Nat.add_assoc]
    rw [eq] at whole ⊢
    have l:=whole.1; have h:=whole.2.2
    change X.t+Y.t≤k at l; change X.z+Y.z+(X.y+Y.y)≤13 at h
    obtain ⟨s,sm,sd⟩:=extract D.pairs (one 0) (one 1) (refl _) (refl _) (show okay k false X from ⟨by omega,by simp,by omega⟩)
    obtain ⟨t,tm,td⟩:=extract D.pairs (one 2) (one 3) (refl _) (refl _) (show okay k false Y from ⟨by omega,by simp,by omega⟩)
    exact extract D.quads sm tm sd td whole
end Cached8101.ScoreTable
#print axioms Cached8101.ScoreTable.reduce
