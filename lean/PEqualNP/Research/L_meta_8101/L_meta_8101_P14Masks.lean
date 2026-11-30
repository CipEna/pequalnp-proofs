import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Hall
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14Adj
namespace Cached8101.Cross.Hall
set_option maxHeartbeats 1200000
def mask (n:Nat):Finset I:=Finset.univ.filter fun i=>n.testBit i.val
theorem maskAnd (a b:Nat):mask (a&&&b)=mask a∩mask b:=by ext i;simp [mask,Nat.testBit_and]
theorem maskInj {a b:Nat} (ha:a<1024) (hb:b<1024) (eq:mask a=mask b):a=b:=by
  apply Nat.eq_of_testBit_eq;intro j
  by_cases h:j<10
  · have m:(⟨j,h⟩:I)∈mask a ↔ (⟨j,h⟩:I)∈mask b:=by rw [eq]
    simp only [mask,Finset.mem_filter,Finset.mem_univ,true_and] at m
    exact Bool.eq_iff_iff.mpr m
  · have lo:(2:Nat)^10≤2^j:=Nat.pow_le_pow_right (by decide) (by omega)
    exact (Nat.testBit_lt_two_pow (ha.trans_le lo)).trans (Nat.testBit_lt_two_pow (hb.trans_le lo)).symm
def oriented (k:Fin 9) (d:Bool):Rel:=if d then fun a b=>Plane21.squareAdj k b a else Plane21.squareAdj k

structure Entry where
  y:I
  w:Nat
  u:Nat
deriving Repr, DecidableEq
def allows (rows:List Entry) (u:Nat) (j:I):Bool:=rows.any fun r=>r.y==j && (u&&&r.w)==r.u
def touches (rows:List Entry) (u:Nat):Bool:=rows.any fun r=>(u&&&r.w)==r.u
theorem touches_of_allows {rows u j} (h:allows rows u j=true):touches rows u=true:=by
  obtain ⟨r,rm,match'⟩:=List.any_eq_true.mp h
  exact List.any_eq_true.mpr ⟨r,rm,(Bool.and_eq_true_iff.mp match').2⟩
def Guard (E:Rel) (Y:Finset I) (rows:List Entry):Prop:=
  ∀y∈Finset.univ\Y,let W:=Visible E (insert y Y);
                    W.card≤3 → ∀U0∈W.powerset,Test E W (Finset.univ\Y) (W\U0) 7 →
                      ∃r∈rows,r.y=y ∧ mask r.w=W ∧ mask r.u=U0 ∧ r.u<1024
instance (E Y rows):Decidable (Guard E Y rows):=by unfold Guard;infer_instance

theorem entryOf {E Y rows} (checked:Guard E Y rows) {y u} (ym:y∈Finset.univ\Y) (um:u<1024)
    (small:(Visible E (insert y Y)).card≤3)
    (h:Test E (Visible E (insert y Y)) (Finset.univ\Y) (Visible E (insert y Y)\mask u) 7):
    allows rows u y=true:=by
  let W:=Visible E (insert y Y);
  have eq:W\(W∩mask u)=W\mask u:=by ext z;simp
  obtain ⟨r,rm,ry,rw',ru,ub⟩:=checked y ym small (W∩mask u) (Finset.mem_powerset.mpr Finset.inter_subset_left) (eq ▸ h)
  have enc:mask (u&&&r.w)=mask r.u:=by rw [maskAnd,rw',ru,Finset.inter_comm]
  have same:=maskInj ((Nat.and_le_left (n:=u) (m:=r.w)).trans_lt um) ub enc
  exact List.any_eq_true.mpr ⟨r,rm,by simp [ry,same]⟩
end Cached8101.Cross.Hall
#print axioms Cached8101.Cross.Hall.entryOf
