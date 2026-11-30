import PEqualNP.Defs
namespace Cached8101.CutEight
abbrev N := Fin 9
abbrev Arc := N×N
abbrev G := Finset Arc
def raw (L R : List N) : List G :=
  (L.flatMap fun i => R.map fun j => {(i,j)}) ++
  ([L,R].flatMap fun T => T.flatMap fun i => (T.filter (fun j => i<j)).map fun j => {(i,j),(j,i)})
def guards (L R : List N) (pl pr : Bool) : List G :=
  (if pl then [] else L.map fun i => {(i,8)}) ++ (if pr then [] else R.map fun j => {(8,j)})
def terms (L R : List N) (pl pr : Bool) := raw L R ++ guards L R pl pr
def trigger (L R : List N) (pl pr : Bool) : Prop :=
  8∉L ∧ 8∉R ∧ (6+pl.toNat+pr.toNat<L.toFinset.card+R.toFinset.card ∨
    4+pl.toNat<L.toFinset.card ∨ 4+pr.toNat<R.toFinset.card)
instance (L R : List N) (pl pr : Bool) : Decidable (trigger L R pl pr) := by unfold trigger; infer_instance
def liftPair (u : N→N) (e : Arc) : Arc := (u e.1,u e.2)
structure Theory (P : G→Prop) : Prop where
  width : ∀g,P g → g.card≤11
  row : ∀g,P g → ∀i, (g.filter (fun e => e.1=i)).card≤2
  col : ∀g,P g → ∀j, (g.filter (fun e => e.2=j)).card≤2
  square : ∀g,P g → ∀i k j l : N, i≠k → j≠l →
    (i,j)∈g → (i,l)∈g → (k,j)∈g → (k,l)∈g → False
  cut : ∀g L R pl pr,trigger L R pl pr → P g → ∃d∈terms L R pl pr,P (g∪d)
  rename : ∀g h (u : N→N), Function.Injective u → u 8=8 → g.image (liftPair u)⊆h → P h → P g

inductive Reason where
  | size
  | row (i : N)
  | col (j : N)
  | square (i k j l : N)
  | child (u : List N) (g : G)
deriving Inhabited

def perm (u : List N) (i : N) : N := u[i.val]?.getD 0

def valid (h : G) : Reason→Bool
  | .size => decide (11<h.card)
  | .row i => decide (2<(h.filter (fun e => e.1=i)).card)
  | .col j => decide (2<(h.filter (fun e => e.2=j)).card)
  | .square i k j l => decide (i≠k ∧ j≠l ∧ (i,j)∈h ∧ (i,l)∈h ∧ (k,j)∈h ∧ (k,l)∈h)
  | .child u g => decide (u.Nodup ∧ u.length=9 ∧ perm u 8=8 ∧ g.image (liftPair (perm u))⊆h)

def closed (P : G→Prop) : Reason→Prop
  | .child _ g => ¬P g
  | _ => True

theorem permInj (u : List N) (nodup : u.Nodup) (len : u.length=9) : Function.Injective (perm u) := by
  intro i j eq
  have hi : i.val<u.length := by rw [len]; exact i.isLt
  have hj : j.val<u.length := by rw [len]; exact j.isLt
  change u[i.val]?.getD 0=u[j.val]?.getD 0 at eq
  simp only [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] at eq
  exact Fin.ext (nodup.getElem_inj.mp eq)

theorem invalid {P : G→Prop} (D : Theory P) (h : G) (r : Reason)
    (ok : valid h r=true) (z : closed P r) : ¬P h := by
  intro p
  cases r with
  | size => exact (Nat.not_lt_of_ge (D.width h p)) (of_decide_eq_true ok)
  | row i => exact (Nat.not_lt_of_ge (D.row h p i)) (of_decide_eq_true ok)
  | col j => exact (Nat.not_lt_of_ge (D.col h p j)) (of_decide_eq_true ok)
  | square i k j l =>
    obtain ⟨a,b,c,d,e,f⟩:=of_decide_eq_true ok
    exact D.square h p i k j l a b c d e f
  | child u g =>
    obtain ⟨a,b,fix,c⟩:=of_decide_eq_true ok
    exact z (D.rename g h (perm u) (permInj u a b) fix c p)

def checked (g : G) : List G→List Reason→Bool
  | [],[] => true
  | d::ds,r::rs => valid (g∪d) r && checked g ds rs
  | _,_ => false

theorem checkedSound {P : G→Prop} (D : Theory P) (g : G) (ds : List G) (rs : List Reason)
    (ok : checked g ds rs=true) (closedList : ∀r∈rs,closed P r) : ∀d∈ds,¬P (g∪d) := by
  induction ds generalizing rs with
  | nil => simp
  | cons d ds ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨head,tail⟩:=Bool.and_eq_true_iff.mp ok
      intro e em
      rcases List.mem_cons.mp em with rfl|later
      · exact invalid D _ _ head (closedList r (List.mem_cons_self ..))
      · exact ih rs tail (fun s sm => closedList s (List.mem_cons_of_mem _ sm)) e later

theorem step {P : G→Prop} (D : Theory P) (g : G) (L R : List N) (pl pr : Bool) (rs : List Reason)
    (tr : trigger L R pl pr) (check : checked g (terms L R pl pr) rs=true) (done : ∀r∈rs,closed P r) : ¬P g := by
  intro p
  obtain ⟨d,dm,pd⟩:=D.cut g L R pl pr tr p
  exact checkedSound D g _ rs check done d dm pd

def resolved (P : G→Prop) : List Reason→Prop
  | [] => True
  | r::rs => closed P r ∧ resolved P rs

theorem node {P : G→Prop} (D : Theory P) (g : G) (L R : List N) (pl pr : Bool) (rs : List Reason)
    (tr : trigger L R pl pr) (check : checked g (terms L R pl pr) rs=true) (done : resolved P rs) : ¬P g := by
  apply step D g L R pl pr rs tr check
  clear check
  intro r rm
  induction rs with
  | nil => contradiction
  | cons t ts ih =>
    rcases List.mem_cons.mp rm with rfl|later
    · exact done.1
    · exact ih (by simpa only [resolved] using done.2) later

theorem lastNode {P : G→Prop} (D : Theory P) (g : G) (L R : List N) (pl pr : Bool)
    (tr : trigger L R pl pr) (full : g.card=11) (unmet : (terms L R pl pr).all (fun d => decide (¬d⊆g))=true) : ¬P g := by
  intro p
  obtain ⟨d,dm,pd⟩:=D.cut g L R pl pr tr p
  have lim:=D.width _ pd
  have eq : g=g∪d := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have ne : ¬d⊆g:=of_decide_eq_true (List.all_eq_true.mp unmet d dm)
  exact ne (eq ▸ Finset.subset_union_right)

end Cached8101.CutEight
#print axioms Cached8101.CutEight.step
#print axioms Cached8101.CutEight.lastNode
