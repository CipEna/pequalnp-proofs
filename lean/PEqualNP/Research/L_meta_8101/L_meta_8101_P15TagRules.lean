import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TaggedCuts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11ValidRows
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open FreeRoute (g b)
open Restricted (omissions)
attribute [local irreducible] near core vertices pureSigns omissions
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1200
def TPure (W:Weights) (k n h v t g b:Nat):Prop:=
  common W n t h (k-h)+W.pure*h+W.fringe*v+W.clearTag*g+W.clearFr*b≤
    cost W n h t g+W.outer*(n*v)+W.clearOut*(t*b)+W.pureCap
instance (W k n h v t g b):Decidable (TPure W k n h v t g b):=by unfold TPure;infer_instance
def TagRules (W:Weights) (k a p d r:Nat) (C:Caps):Prop:=
  (∀h:Fin (k+1),∀n:Fin (min 3 h.val+1),∀v:Fin (a-k+1),primary C d n h v →
    (p=1 → h.val=k ∧ v.val=a-k) →
    ∀t g:Fin (h.val+1),∀b:Fin (v.val+1),clear C d r h v t g b → TPure W k n h v t g b) ∧
  (∀h:Fin (k+1),∀n:Fin (min 3 h.val+1),primary C d n h 0 →
    ∀o:Fin ((min (min d (k-h.val)) C.y)+1),extraRow W n h o) ∧
  (∀h:Fin (k+1),0<h.val → ∀n:Fin (min 3 h.val+1),primary C d n h 0 →
    ∀t g:Fin (h.val+1),clear C d r h 0 t g 0 → mixRow W k n h t g)
instance (W k a p d r C):Decidable (TagRules W k a p d r C):=by unfold TagRules;infer_instance

theorem onlyHolders (K:Candidate) {f c s} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (sp:s∈pureSigns K f c) (one:(pureSigns K f c).card=1):
    h K f c s=(paired f).card ∧ v K f c s=(core K.A K.B c).card-(paired f).card:=by
  obtain ⟨j,eq⟩:=Finset.card_eq_one.mp one;obtain rfl:=Finset.mem_singleton.mp (eq ▸ sp)
  obtain ⟨th,uh⟩:=pureNeeds K ho pref c;rw [eq,Finset.sum_singleton] at th uh
  have lim:h K f c s≤(tagged f c).card:=Finset.card_le_card Finset.inter_subset_left
  have lim':v K f c s≤(fringe K f c).card:=Finset.card_le_card Finset.inter_subset_left
  rw [taggedCount ho] at th lim
  have fr:(fringe K f c).card=(core K.A K.B c).card-(paired f).card:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho]
  exact ⟨Nat.le_antisymm lim th,(Nat.le_antisymm lim' uh).trans fr⟩
end Cached8101.Cross.BlockBudget
