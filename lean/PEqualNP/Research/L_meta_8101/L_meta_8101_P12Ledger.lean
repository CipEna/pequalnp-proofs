import PEqualNP.Research.L_meta_8101.L_meta_8101_P12DegreeScores
namespace Cached8101.Cross.Assigned
set_option maxHeartbeats 850000
structure Ledger where
  e : Nat
  r : Nat
  c : Nat
deriving DecidableEq, Repr
def add (l v : Ledger) : Ledger:=⟨l.e+v.e,l.r+v.r,l.c+v.c⟩
def entry (h n a : Nat) : Ledger:=⟨mass n a,rowScore h n a,colScore h n a⟩
def ledger {α : Type} (h : Nat) (I : Finset α) (n a : α→Nat) : Ledger:=
  ⟨∑s∈I,mass (n s) (a s),∑s∈I,rowScore h (n s) (a s),∑s∈I,colScore h (n s) (a s)⟩
/-- Exact assignment count, and an upper bound on assignees outside the clear set. -/
def rows (h : Nat) : Nat→Nat→Nat→List Ledger
  | 0,k,_ => if k=0 then [⟨0,0,0⟩] else []
  | j+1,k,d =>
    (List.range (k+1)).flatMap fun n =>
      (List.range (min n d+1)).flatMap fun b =>
        (rows h j (k-n) (d-b)).map fun v=>add (entry h n (n-b)) v

theorem ledgerIn {α : Type} [DecidableEq α] (h : Nat) (I : Finset α) (n a : α→Nat)
    (ac:∀s∈I,a s≤n s) {d} (dc:(∑s∈I,(n s-a s))≤d) :
    ledger h I n a∈rows h I.card (∑s∈I,n s) d:=by
  induction I using Finset.induction_on generalizing d with
  | empty => simp [rows,ledger]
  | @insert s I out ih =>
    have aa:=ac s (Finset.mem_insert_self ..)
    have rest (i) (im:i∈I):a i≤n i:=ac i (Finset.mem_insert_of_mem im)
    rw [Finset.sum_insert out] at dc
    rw [Finset.card_insert_of_notMem out,Finset.sum_insert out,rows]
    refine List.mem_flatMap.mpr ⟨n s,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
      ⟨n s-a s,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨ledger h I n a,?_,?_⟩⟩⟩
    · rw [Nat.add_sub_cancel_left]; exact ih rest (by omega)
    · simp only [ledger,add,entry,Finset.sum_insert out,show n s-(n s-a s)=a s by omega]

def FitsScore (v : Ledger) (z out incoming : Nat) : Prop :=
  v.e≤z ∧ v.r≤out ∧ out+v.e≤v.r+z ∧ v.c≤ incoming ∧ incoming+v.e≤v.c+z
instance (v z o i) : Decidable (FitsScore v z o i):=by unfold FitsScore; infer_instance
theorem observed {T M J} (D : Assigned T M J) (h d : Nat) (dirty:T.card≤D.C.card+d) :
    ∃v∈rows h J.card T.card d,FitsScore v (edges T M) (high T M h) (high M T h):=by
  classical
  have eq (s) (_:s∈J):D.n s=D.a s+(D.n s-D.a s):=by have le:=D.le s; omega
  have sum:=Finset.sum_congr rfl eq
  rw [Finset.sum_add_distrib,D.counts.1,D.counts.2] at sum
  have inList:=ledgerIn h J D.n D.a (fun s _=>D.le s) (d:=d) (by omega)
  rw [D.counts.1] at inList
  have proof:=D.scores h
  exact ⟨_,inList,proof.2.2.2.2,proof.1,proof.2.1,proof.2.2.1,proof.2.2.2.1⟩
def compatible (z : Nat) (l r : Ledger) : Bool:=
  decide (l.r+r.e≤r.c+z ∧ r.c+l.e≤l.r+z ∧ l.c+r.e≤r.r+z ∧ r.r+l.e≤l.c+z)
def summaries (h j k d z : Nat) := ((rows h j k d).filter (fun l=>decide (l.e≤z))).eraseDups
def Clash (h j i k d b z : Nat) : Prop :=
  ((summaries h j k d z).all fun l=>(summaries h i k b z).all fun r=> !compatible z l r)=true
instance (h j i k d b z : Nat) : Decidable (Clash h j i k d b z):=by unfold Clash; infer_instance
theorem pairedFits {h j i k d b z u v} {l r : Ledger} (lm:l∈rows h j k d) (ls:FitsScore l z u v)
    (rm:r∈rows h i k b) (rs:FitsScore r z v u) : ¬Clash h j i k d b z:=by
  have xl : l∈summaries h j k d z:=List.mem_eraseDups.mpr
    (List.mem_filter.mpr ⟨lm,decide_eq_true ls.1⟩)
  have xr : r∈summaries h i k b z:=List.mem_eraseDups.mpr
    (List.mem_filter.mpr ⟨rm,decide_eq_true rs.1⟩)
  intro bad
  have contra:=List.all_eq_true.mp (List.all_eq_true.mp bad l xl) r xr
  obtain ⟨_,a0,a1,a2,a3⟩:=ls; obtain ⟨_,b0,b1,b2,b3⟩:=rs
  have yes : compatible z l r=true:=decide_eq_true ⟨by omega,by omega,by omega,by omega⟩
  simp [yes] at contra
theorem noClash {T M J L} (D : Assigned T M J) (G : Assigned M T L) (h d b : Nat)
    (eq:T.card=M.card) (dirty:T.card≤D.C.card+d) (back:M.card≤G.C.card+b) :
    ¬Clash h J.card L.card T.card d b (edges T M):=by
  obtain ⟨l,lm,ls⟩:=D.observed h d dirty
  obtain ⟨r,rm,rs⟩:=G.observed h b back
  rw [←eq] at rm; rw [symmetric M T] at rs
  exact pairedFits lm ls rm rs
end Cached8101.Cross.Assigned
#print axioms Cached8101.Cross.Assigned.noClash
