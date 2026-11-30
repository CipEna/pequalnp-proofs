import PEqualNP.Research.L_meta_8101.L_meta_8101_P11FringeContact
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10Rules
namespace Cached8101.Cross.BlockBudget
structure Caps where
  z : Nat
  x : Nat
  y : Nat
  w : Nat
deriving Repr, DecidableEq
def Caps.flip (C : Caps) : Caps := ⟨C.z,C.y,C.x,C.w⟩
structure Weights extends LinearBudget.Weights where
  free : Nat
  clearTag : Nat
  clearFr : Nat
  clearEn : Nat
  clearOut : Nat
deriving Repr, DecidableEq
abbrev bonus (W : Weights) := LinearBudget.bonus W.toWeights
def en (n h : Nat) := n*(h-1)
def ce (t g : Nat) := t*g-min t g
def primary (C : Caps) (d n h v : Nat) : Prop :=
  LinearBudget.fits n h v d ∧ en n h≤C.z ∧ n*v≤C.x
instance (C d n h v) : Decidable (primary C d n h v):=by unfold primary; infer_instance
def clear (C : Caps) (d r h v t g b : Nat) : Prop :=
  h≤g+C.y ∧ v≤b+C.w ∧ ce t g≤C.z ∧ t*b≤C.x ∧
  (2≤t → g+b≤1+(2-(t-g))) ∧ (2≤g+b → t≤1+(2-b)) ∧
  (0<t → g+b≤d+1) ∧ (g<t → g+b≤d) ∧ (0<g → t≤r+1) ∧ (0<b → t≤r)
instance (C d r h v t g b) : Decidable (clear C d r h v t g b):=by unfold clear; infer_instance
def common (W : Weights) (n t h o : Nat) := W.assign*n+W.free*t+W.demand*(h*o)
def cost (W : Weights) (n h t g : Nat) := W.energy*en n h+W.clearEn*ce t g
def pureRow (W : Weights) (a n h v t g b : Nat) : Prop :=
  common W n t h (a-h-v)+W.pure*h+W.fringe*v+W.clearTag*g+W.clearFr*b≤
    cost W n h t g+W.outer*(n*v)+W.clearOut*(t*b)+W.pureCap
def extraRow (W : Weights) (n h o : Nat) : Prop :=
  W.assign*n+W.demand*(h*o)≤W.energy*en n h+W.omitted*o+W.extraCap
def mixRow (W : Weights) (a n h t g : Nat) : Prop :=
  common W n t h (min 5 (a-h))≤cost W n h t g+W.solo ∧
  common W n t h (min 1 (a-h))≤cost W n h t g+W.both
instance (W a n h v t g b) : Decidable (pureRow W a n h v t g b):=by unfold pureRow; infer_instance
instance (W n h o) : Decidable (extraRow W n h o):=by unfold extraRow; infer_instance
instance (W a n h t g) : Decidable (mixRow W a n h t g):=by unfold mixRow; infer_instance

def Rules (W : Weights) (k a d r : Nat) (C : Caps) : Prop :=
  (∀h : Fin (k+1),∀n : Fin (min 3 h.val+1),∀v : Fin (a-k+1),primary C d n h v →
    ∀t g : Fin (h.val+1),∀b : Fin (v.val+1),clear C d r h v t g b → pureRow W a n h v t g b) ∧
  (∀h : Fin (k+1),∀n : Fin (min 3 h.val+1),primary C d n h 0 →
    ∀o : Fin (min d (a-h.val)+1),extraRow W n h o) ∧
  (∀h : Fin (k+1),0<h.val → ∀n : Fin (min 3 h.val+1),primary C d n h 0 →
    ∀t g : Fin (h.val+1),clear C d r h 0 t g 0 → mixRow W a n h t g)
instance (W k a d r C) : Decidable (Rules W k a d r C):=by unfold Rules; infer_instance
end Cached8101.Cross.BlockBudget
