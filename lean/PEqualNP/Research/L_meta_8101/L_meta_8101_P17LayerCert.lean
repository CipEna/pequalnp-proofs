import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBare
namespace Cached8101.Cross.BlockBudget.SqBare17
open Bare16 (BRow metric)
set_option maxHeartbeats 12000000
set_option maxRecDepth 60000
def pool8:List BRow:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,0,2⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,2,2⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨1,3,2⟩,⟨1,4,0⟩,⟨1,4,1⟩,⟨1,4,2⟩,⟨1,5,0⟩,⟨1,5,1⟩,⟨1,6,0⟩,⟨2,0,0⟩,⟨2,0,1⟩,⟨2,1,0⟩,⟨2,1,1⟩,⟨2,2,0⟩,⟨2,2,1⟩,⟨2,3,0⟩,⟨3,1,0⟩,⟨3,2,0⟩,⟨3,3,0⟩]
theorem mem8 {r:BRow} (ok:localOK ⟨8,2,2,3⟩ r):r∈pool8:=by
  obtain ⟨th,gh,bv,c⟩:=ok
  exact (by decide +kernel : ∀t g:Fin 7,∀b:Fin 4,clear ⟨8,2,2,3⟩ 5 5 (max t.val g.val) b t g b → (⟨t,g,b⟩:BRow)∈pool8)
    ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ c
theorem layered8:layered ⟨8,2,2,3⟩ 5:=by
  intro r s rr ss pair
  have chk:pool8.all (fun a=>pool8.all fun b=>decide (pairOK ⟨8,2,2,3⟩ a b → 3≤a.t ∧ 3≤b.t ∧ 5≤metric 4 a+metric 4 b))=true:=by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp chk) r (mem8 rr))) s (mem8 ss)) pair
def pool10:List BRow:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨1,4,0⟩,⟨1,4,1⟩,⟨1,5,0⟩,⟨1,5,1⟩,⟨1,6,0⟩,⟨2,1,0⟩,⟨2,2,0⟩,⟨2,3,0⟩,⟨3,2,0⟩,⟨3,3,0⟩]
theorem mem10 {r:BRow} (ok:localOK ⟨10,1,1,3⟩ r):r∈pool10:=by
  obtain ⟨th,gh,bv,c⟩:=ok
  exact (by decide +kernel : ∀t g:Fin 7,∀b:Fin 4,clear ⟨10,1,1,3⟩ 5 5 (max t.val g.val) b t g b → (⟨t,g,b⟩:BRow)∈pool10)
    ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ c
theorem layered10:layered ⟨10,1,1,3⟩ 6:=by
  intro r s rr ss pair
  have chk:pool10.all (fun a=>pool10.all fun b=>decide (pairOK ⟨10,1,1,3⟩ a b → 3≤a.t ∧ 3≤b.t ∧ 6≤metric 4 a+metric 4 b))=true:=by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp chk) r (mem10 rr))) s (mem10 ss)) pair
def pool7:List BRow:=[⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,2⟩,⟨0,0,3⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,0⟩,⟨0,2,1⟩,⟨0,2,2⟩,⟨0,2,3⟩,⟨0,3,0⟩,⟨0,3,1⟩,⟨0,3,2⟩,⟨0,3,3⟩,⟨0,4,0⟩,⟨0,4,1⟩,⟨0,4,2⟩,⟨0,4,3⟩,⟨0,5,0⟩,⟨0,5,1⟩,⟨0,5,2⟩,⟨0,5,3⟩,⟨0,6,0⟩,⟨0,6,1⟩,⟨0,6,2⟩,⟨0,6,3⟩,⟨1,0,0⟩,⟨1,0,1⟩,⟨1,0,2⟩,⟨1,0,3⟩,⟨1,1,0⟩,⟨1,1,1⟩,⟨1,1,2⟩,⟨1,1,3⟩,⟨1,2,0⟩,⟨1,2,1⟩,⟨1,2,2⟩,⟨1,2,3⟩,⟨1,3,0⟩,⟨1,3,1⟩,⟨1,3,2⟩,⟨1,3,3⟩,⟨1,4,0⟩,⟨1,4,1⟩,⟨1,4,2⟩,⟨1,5,0⟩,⟨1,5,1⟩,⟨1,6,0⟩,⟨2,0,0⟩,⟨2,0,1⟩,⟨2,1,0⟩,⟨2,1,1⟩,⟨2,2,0⟩,⟨2,2,1⟩,⟨2,3,0⟩,⟨3,0,0⟩,⟨3,0,1⟩,⟨3,1,0⟩,⟨3,2,0⟩,⟨3,3,0⟩,⟨4,0,0⟩,⟨4,0,1⟩,⟨4,1,0⟩,⟨5,1,0⟩]
theorem mem7 {r:BRow} (ok:localOK ⟨7,4,4,0⟩ r):r∈pool7:=by
  obtain ⟨th,gh,bv,c⟩:=ok
  exact (by decide +kernel : ∀t g:Fin 7,∀b:Fin 4,clear ⟨7,4,4,0⟩ 5 5 (max t.val g.val) b t g b → (⟨t,g,b⟩:BRow)∈pool7)
    ⟨_,Nat.lt_succ_of_le th⟩ ⟨_,Nat.lt_succ_of_le gh⟩ ⟨_,Nat.lt_succ_of_le bv⟩ c
def pointed (r s:BRow):Prop:=r.t=1 ∧ 1≤r.g ∧ r.g≤3 ∧ r.b=3 ∧ s.t=5 ∧ s.g=1 ∧ s.b=0
instance (r s):Decidable (pointed r s):=by unfold pointed;infer_instance
theorem isolatedPattern {r s} (rr:localOK ⟨7,4,4,0⟩ r) (ss:localOK ⟨7,4,4,0⟩ s) (pair:pairOK ⟨7,4,4,0⟩ r s):pointed r s ∨ pointed s r:=by
  have chk:pool7.all (fun a=>pool7.all fun b=>decide (pairOK ⟨7,4,4,0⟩ a b → pointed a b ∨ pointed b a))=true:=by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp ((List.all_eq_true.mp chk) r (mem7 rr))) s (mem7 ss)) pair
end Cached8101.Cross.BlockBudget.SqBare17
