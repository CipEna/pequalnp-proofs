import PEqualNP.Research.L_meta_8101.L_meta_8101_P11Cover
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 650000
abbrev Bank := Nat→Nat→Nat→Nat→Nat
def Deposit (a k d n h o : Nat) : Prop :=
  n≤3 ∧ n≤h ∧ h≤k ∧ (0<n → h≤d+1) ∧ (2≤n → h≤3) ∧ h+o≤a ∧ o≤d
instance (a k d n h o) : Decidable (Deposit a k d n h o):=by unfold Deposit; infer_instance
def BankOK (bank : Bank) (a k d jmax zmax omax : Nat) : Prop :=
  (∀j : Fin (jmax+1),∀e : Fin (zmax+1),∀o : Fin (omax+1),1≤bank j 0 e o) ∧
  (∀h : Fin (k+1),∀n : Fin (min 3 h.val+1),∀o : Fin (min d (a-h.val)+1),
    Deposit a k d n h o → en n h≤zmax → o.val≤omax → ∀j : Fin jmax,∀v : Fin (k-n.val+1),∀e : Fin (zmax-en n h+1),∀b : Fin (omax-o.val+1),
      0<bank j v e b → bank j v e b+h.val*o.val≤bank (j.val+1) (v.val+n.val) (e.val+en n h) (b.val+o.val))
instance (bank a k d j z o) : Decidable (BankOK bank a k d j z o):=by unfold BankOK; infer_instance

theorem bankSound {ι : Type} [DecidableEq ι] (I : Finset ι) (N H O : ι→Nat)
    {bank : Bank} {a k d jmax zmax omax : Nat} (ok : BankOK bank a k d jmax zmax omax)
    (rows : ∀i∈I,Deposit a k d (N i) (H i) (O i)) {j e b : Nat}
    (js : I.card≤j) (jlim : j≤jmax) (ns : (∑i∈I,N i)≤k)
    (es : (∑i∈I,en (N i) (H i))≤e) (elim : e≤zmax) (os : (∑i∈I,O i)≤b) (olim : b≤omax) :
    (∑i∈I,H i*O i)+1≤bank j (∑i∈I,N i) e b := by
  classical
  induction I using Finset.induction_on generalizing j e b with
  | empty =>
    simp only [Finset.sum_empty,Nat.zero_add]
    exact ok.1 ⟨j,Nat.lt_succ_of_le jlim⟩ ⟨e,Nat.lt_succ_of_le elim⟩ ⟨b,Nat.lt_succ_of_le olim⟩
  | @insert s R no ih =>
    have con:=rows s (Finset.mem_insert_self _ _)
    obtain ⟨n3,nh,hk,_,_,ha,od⟩:=(show Deposit a k d (N s) (H s) (O s) from con)
    let n:=N s; let h:=H s; let o:=O s
    let rest:=∑i∈R,N i; let q:=en n h
    simp only [Finset.card_insert_of_notMem no,Finset.sum_insert no] at js ns es os ⊢
    have nlim : n≤min 3 h:=le_min n3 nh
    have ol : o≤min d (a-h):=le_min od (by dsimp [o,h]; omega)
    have nsum : n+rest≤k:=ns
    have enlim : q+(∑i∈R,en (N i) (H i))≤e:=es
    have ons : o+(∑i∈R,O i)≤b:=os
    have prev:=ih (fun i im => rows i (Finset.mem_insert_of_mem im)) (j:=j-1) (e:=e-q) (b:=b-o)
      (by omega) (by omega) (show rest≤k by omega) (by omega) (by omega) (by omega) (by omega)
    change (∑i∈R,H i*O i)+1≤bank (j-1) rest (e-q) (b-o) at prev
    have add:=ok.2 ⟨h,Nat.lt_succ_of_le hk⟩ ⟨n,Nat.lt_succ_of_le nlim⟩ ⟨o,Nat.lt_succ_of_le ol⟩ con (show q≤zmax by omega) (show o≤omax by omega)
      ⟨j-1,by omega⟩ ⟨rest,by change rest<k-n+1; omega⟩ ⟨e-q,by change e-q<zmax-q+1; omega⟩
      ⟨b-o,by change b-o<omax-o+1; omega⟩ (show 0<bank (j-1) rest (e-q) (b-o) by omega)
    change bank (j-1) rest (e-q) (b-o)+h*o≤bank ((j-1)+1) (rest+n) ((e-q)+q) ((b-o)+o) at add
    rw [show j-1+1=j by omega,show e-q+q=e by omega,show b-o+o=b by omega,Nat.add_comm rest n] at add
    change h*o+(∑i∈R,H i*O i)+1≤bank j (n+rest) e b
    omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.bankSound
