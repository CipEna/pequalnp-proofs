import PEqualNP.Research.L_meta_8101.L_meta_8101_P9ScoreTable
namespace Cached8101.ScoreTable
set_option maxHeartbeats 1000000
def room (k p : Nat) := min (k-2-p) (if p=1 then k-5 else k-4)
def colors (k p : Nat) := max 2 (room k p)
def shape (k p q z : Nat) : Prop := p=2 ∧
  (k=7 → q=2 ∧ 5≤z ∧ z≤10 ∧ z≠9) ∧
  (k=8 → q≤3 ∧ 6≤z ∧ z≤12 ∧ (q=1 → 7≤z ∧ z≤10) ∧ (q=3 → z≤10))
def band (k p q l h : Nat) : Bool := decide (p=2 ∧
  (k=7 → q=2 ∧ 5≤l ∧ h≤10 ∧ (h<9 ∨ 9<l)) ∧
  (k=8 → q≤3 ∧ 6≤l ∧ h≤12 ∧ (q=1 → 7≤l ∧ h≤10) ∧ (q=3 → h≤10)))
def limit (k p n u : Nat) := min (k-p) (2*k+2-2*(n+u))
def pairTest (k p q : Nat) (v w : S) :=
  let x:=max (k-v.a) w.y; let y:=max (k-w.a) v.y; let u:=max (9-k-v.b) (10-k-w.b)
  let l:=max (max v.z w.z) (max (limit k p (room k q) (10-k)) (limit k q (room k p) (9-k)))
  decide (v.t≠k ∨ w.t≠k ∨ 13<l+x+y+u ∨ 2*(10-k)<x+u ∨ 3*(9-k)<y+u) || band k p q l (13-(x+y+u))
def joint (k p q : Nat) (L R : List S) := L.all fun v => R.all fun w => pairTest k p q v w
theorem boundLimit {k p n u z} (h : k≤z+p ∨ 2*k+2≤z+2*(n+u)) : limit k p n u≤z := by
  rcases h with h|h
  · exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans (by omega)
theorem sound {k p q z x y u : Nat} {L R : List S} {v w : S} (ok : joint k p q L R=true)
    (vm : v∈L) (wm : w∈R) (vt : v.t=k) (wt : w.t=k)
    (va : k≤v.a+x) (wa : k≤w.a+y) (vb : 9-k≤v.b+u) (wb : 10-k≤w.b+u)
    (vz : v.z≤z) (wz : w.z≤z) (vy : v.y≤y) (wy : w.y≤x)
    (budget : z+x+y+u≤13) (capx : x+u≤2*(10-k)) (capy : y+u≤3*(9-k))
    (ol : k≤z+p ∨ 2*k+2≤z+2*(room k q+(10-k))) (orr : k≤z+q ∨ 2*k+2≤z+2*(room k p+(9-k))) :
    shape k p q z := by
  let X:=max (k-v.a) w.y; let Y:=max (k-w.a) v.y; let U:=max (9-k-v.b) (10-k-w.b)
  let low:=max (max v.z w.z) (max (limit k p (room k q) (10-k)) (limit k q (room k p) (9-k)))
  have xx : X≤x:=max_le (by omega) wy
  have yy : Y≤y:=max_le (by omega) vy
  have uu : U≤u:=max_le (by omega) (by omega)
  have lo : low≤z:=max_le (max_le vz wz) (max_le (boundLimit ol) (boundLimit orr))
  have test:=List.all_eq_true.mp (List.all_eq_true.mp ok v vm) w wm
  change decide (v.t≠k ∨ w.t≠k ∨ 13<low+X+Y+U ∨ 2*(10-k)<X+U ∨ 3*(9-k)<Y+U) || band k p q low (13-(X+Y+U))=true at test
  have clear : ¬(v.t≠k ∨ w.t≠k ∨ 13<low+X+Y+U ∨ 2*(10-k)<X+U ∨ 3*(9-k)<Y+U):=by omega
  simp only [decide_eq_false clear,Bool.false_or,band,decide_eq_true_eq] at test
  unfold shape; obtain ⟨t,s,r⟩:=test
  exact ⟨t,fun h => by have f:=s h; omega,fun h => by have f:=r h; omega⟩
end Cached8101.ScoreTable
#print axioms Cached8101.ScoreTable.sound
