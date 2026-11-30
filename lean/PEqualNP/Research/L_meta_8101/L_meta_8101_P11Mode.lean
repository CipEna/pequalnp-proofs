import PEqualNP.Research.L_meta_8101.L_meta_8101_P11FiniteShore
namespace Cached8101.Cross.BlockBudget
open ProfileRoute (h)
open Restricted (omissions)
attribute [local irreducible] near vertices pureSigns omissions
set_option maxHeartbeats 650000
def Allowed (K : Candidate) (f : V→OperandId 20) (c : Bool) (mode : Nat) : Prop :=
  ∀s∈mixed K f c,mixLimit mode (h K f c s) (omissions K c s).card
theorem emptyMode (K : Candidate) {f : V→OperandId 20} {c} (m : (mixed K f c).card=0) : Allowed K f c 0:=by
  intro s sm; rw [Finset.card_eq_zero.mp m] at sm; exact False.elim (Finset.notMem_empty _ sm)
theorem oneModes (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c) (one : (mixed K f c).card=1) :
    (Allowed K f c 5 ∧ Allowed K f (!c) 0) ∨ (Allowed K f c 0 ∧ Allowed K f (!c) 5) ∨
    (Allowed K f c 1 ∧ Allowed K f (!c) 1) := by
  obtain ⟨s,ss⟩:=Finset.card_eq_one.mp one
  have tt : mixed K f (!c)={s}:= (mixed_swap K f c).trans ss
  have five (d) : Allowed K f d 5:=by
    intro i mix; exact ⟨by omega,fun _ => mixedFive K mix⟩
  have empty (d) (eq : mixed K f d={s}) (nil : h K f d s=0) : Allowed K f d 0:=by
    intro i im; obtain rfl:=Finset.mem_singleton.mp (eq ▸ im)
    exact ⟨fun _ => nil,by omega⟩
  by_cases nil : h K f (!c) s=0
  · exact Or.inl ⟨five c,empty (!c) tt nil⟩
  by_cases nil' : h K f c s=0
  · exact Or.inr (Or.inl ⟨empty c ss nil',five (!c)⟩)
  have both (d) (eq : mixed K f d={s}) (op : 0<h K f (!d) s) : Allowed K f d 1:=by
    intro i im; have is:=Finset.mem_singleton.mp (eq ▸ im); subst i
    exact ⟨by omega,fun _ => mixedOtherCap K ho pref tight im op⟩
  exact Or.inr (Or.inr ⟨both c ss (Nat.pos_of_ne_zero nil),both (!c) tt (by simpa only [Bool.not_not] using Nat.pos_of_ne_zero nil')⟩)
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.oneModes
