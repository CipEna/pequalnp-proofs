import PEqualNP.Defs
namespace Cached8101.ProfileSeven
structure Box where
  t : Nat
  a : Nat
  b : Nat
deriving DecidableEq, Repr
structure Score where
  z : Nat
  d : Nat
  x : Nat
  y : Nat
  w : Nat
deriving DecidableEq, Repr
def Box.z (u : Box) := u.a*(u.t-1)
def Box.d (u : Box) := if u.b=0 then 0 else u.z
def Box.y (u : Box) := u.b*u.t
def combine (u v s : Box) : Score := ⟨u.z+v.z+s.z,u.d+v.d+s.d,7-(u.a+v.a+s.a),u.y+v.y+s.y,2-(u.b+v.b+s.b)⟩
def boxes : List Box := [⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,0,2⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨2,0,0⟩,⟨2,0,1⟩,⟨2,0,2⟩,⟨2,1,0⟩,⟨2,1,1⟩,⟨2,2,0⟩,⟨2,2,1⟩,⟨3,0,0⟩,⟨3,1,0⟩,⟨3,2,0⟩,⟨3,3,0⟩,⟨4,0,0⟩,⟨5,0,0⟩,⟨6,0,0⟩,⟨7,0,0⟩]
def scores : List Score := [⟨2,0,4,2,0⟩,⟨2,2,4,3,0⟩,⟨3,3,4,4,0⟩,⟨4,0,4,2,0⟩,⟨4,2,3,2,1⟩,⟨4,4,3,4,0⟩,⟨5,1,3,2,1⟩,⟨5,2,3,2,1⟩,⟨6,0,2,0,2⟩,⟨6,0,3,1,1⟩,⟨6,0,3,2,0⟩,⟨6,0,4,0,0⟩,⟨6,2,2,2,1⟩,⟨7,0,2,0,2⟩,⟨8,0,1,0,2⟩]
def allowed (u : Box) := u.t≤7 ∧ u.a≤u.t ∧ u.b≤2 ∧ (0<u.a → u.t≤3) ∧ (0<u.b → u.t≤2) ∧ (u.a<u.t → u.a+u.b≤2) ∧ (0<u.t → u.a+u.b≤3)
theorem boxMem (u : Box) (h : allowed u) : u∈boxes := by
  obtain ⟨t,a,b⟩:=u
  change t≤7 ∧ a≤t ∧ b≤2 ∧ (0<a → t≤3) ∧ (0<b → t≤2) ∧ (a<t → a+b≤2) ∧ (0<t → a+b≤3) at h
  obtain ⟨ht,ha,hb,h1,h2,h3,h4⟩:=h
  have k : a≤7:=by omega
  interval_cases t <;> interval_cases a <;> interval_cases b <;> first | decide | omega
def pass (u v s : Box) : Bool := let r:=combine u v s
  decide (u.t+v.t+s.t≠7 ∨ 2<u.b+v.b+s.b ∨ 11<r.z+r.x+r.y+r.w ∨ 4<r.x+r.w ∨ 4<r.y+r.w ∨ r∈scores)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem covered : boxes.all (fun u => boxes.all (fun v => boxes.all (pass u v)))=true := by decide
theorem scoreMem {u v s : Box} (h : allowed u) (j : allowed v) (k : allowed s)
    (t : u.t+v.t+s.t=7) (b : u.b+v.b+s.b≤2) (r : Score) (e : r=combine u v s)
    (small : r.z+r.x+r.y+r.w≤11) (xu : r.x+r.w≤4) (yu : r.y+r.w≤4) : r∈scores := by
  subst r
  have g:=List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp covered u (boxMem u h)) v (boxMem v j)) s (boxMem s k)
  simpa [pass,t,not_lt_of_ge b,not_lt_of_ge small,not_lt_of_ge xu,not_lt_of_ge yu] using g
def conflict (p q : Score) : Bool :=
  let z:=max 4 (max (p.z+q.d) (q.z+p.d))
  let x:=max p.x q.y; let y:=max p.y q.x; let w:=max p.w q.w
  decide (11<z+x+y+w ∨ 4<x+w ∨ 4<y+w)
theorem incompatible : scores.all (fun p => scores.all (conflict p))=true := by decide
theorem impossible {p q : Score} (pm : p∈scores) (qm : q∈scores) {z x y w : Nat}
    (a : 4≤z) (b : p.z+q.d≤z) (c : q.z+p.d≤z) (d : p.x≤x) (e : q.y≤x) (f : p.y≤y) (g : q.x≤y)
    (h : p.w≤w) (i : q.w≤w) (j : z+x+y+w≤11) (k : x+w≤4) (l : y+w≤4) : False := by
  have bad:=List.all_eq_true.mp (List.all_eq_true.mp incompatible p pm) q qm
  have zop : max 4 (max (p.z+q.d) (q.z+p.d))≤z:=max_le a (max_le b c)
  have xop:=max_le d e; have yop:=max_le f g; have wop:=max_le h i
  unfold conflict at bad; simp only [decide_eq_true_eq] at bad; omega
end Cached8101.ProfileSeven
#print axioms Cached8101.ProfileSeven.impossible
