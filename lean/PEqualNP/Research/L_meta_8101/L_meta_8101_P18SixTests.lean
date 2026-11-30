import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Z6
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Z7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P16BareLayers
namespace Cached8101.Cross.BlockBudget.Six18
abbrev six:Caps:=Z6.D
abbrev seven:Caps:=Z7.D
def supp (o:Item):Nat:=Bare16.metric 4 ⟨o.t,o.g,o.b⟩
def inc (d:Nat) (o:Item):Nat:=if d<o.t then o.g else 0
def inTwo (D:Caps) (r s:Item):Nat:=max (max (inc 2 r) (inc 2 s)) (if 3≤r.t ∧ 3≤s.t then 6-D.y else 0)
def inThree (r s:Item):Nat:=max (inc 3 r) (inc 3 s)
def pay2 (H a O:Nat):Nat:=O+(H-1)*min O (min (a-H) 5)
def mark (d:Nat) (r:Item):Nat:=if d<r.h then r.n else 0
def peak (r:Item):Nat:=if 2<r.g then r.t else 0
def thinTrial (D:Caps) (r s:Item) (n h:Nat):Prop:=
  2+r.n+s.n+n=6 ∧ n≤h ∧ (2≤n → h≤3) ∧
  en r.n r.h+en s.n s.h+en n h≤D.z ∧ supp r+supp s≤4 ∧
  48≤D.z+D.x+r.h*(9-r.h-r.v)+s.h*(9-s.h-s.v)+pay2 h 9 (D.y+D.w) ∧
  30≤D.z+r.h*(6-r.h)+s.h*(6-s.h)+pay2 h 6 D.y ∧
  mark 1 r+mark 1 s+(if 1<h then n else 0)+max (peak r) (peak s)+mark 3 r+mark 3 s+(if 3<h then n else 0)≤D.z
instance (D r s n h):Decidable (thinTrial D r s n h):=by unfold thinTrial;infer_instance
def trialOK (D:Caps) (r s:Item):Prop:=2≤r.h ∧ 2≤s.h ∧ ∀n:Fin 4,∀h:Fin 7,¬thinTrial D r s n h
instance (D r s):Decidable (trialOK D r s):=by unfold trialOK;infer_instance
def guardPattern (r s:Item):Prop:=r.g=1 ∧ s.b≥1 ∧ 5≤ce r.t r.g+ce s.t s.g
instance (r s):Decidable (guardPattern r s):=by unfold guardPattern;infer_instance
def resultRow (D:Caps) (r s:Item):Prop:=trialOK D r s ∧
  (5+inTwo D r s+inThree r s≤D.z → D.z=7 ∧ (guardPattern r s ∨ guardPattern s r))
instance (D r s):Decidable (resultRow D r s):=by unfold resultRow;infer_instance
set_option maxHeartbeats 5000000
theorem allSix:∀p∈Z6.T,resultRow six p.1 p.2:=by decide +kernel
theorem allSeven:∀p∈Z7.T,resultRow seven p.1 p.2:=by decide +kernel
end Cached8101.Cross.BlockBudget.Six18
