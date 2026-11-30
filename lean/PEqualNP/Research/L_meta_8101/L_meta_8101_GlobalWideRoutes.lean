import PEqualNP.Research.L_meta_8101.L_meta_8101_JointExteriorBudget
import PEqualNP.Research.L_meta_8101.L_meta_8101_SixWidePurity
namespace Cached8101.Restricted
open SixCore (core coreMem)
attribute [local irreducible] core vertices near

theorem narrowSole (K : Candidate) {f : V → OperandId 20}
    (ho : ∀ v, Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {c s p} (lane : s ∈ Split.lanes K f c p) (unique : (Split.lanes K f c p).card ≤ 1)
    (wide : 2 ≤ (sector K (!c) (f p)).card) : (sector K c s).card ≤ 2 := by
  classical
  have cli := (Split.memLanes.mp lane).2
  have pd := (Finset.mem_filter.mp cli).1
  obtain ⟨y,yh,z,zh,yz⟩ := Finset.one_lt_card.mp wide
  have sub (w) (wh : w ∈ sector K (!c) (f p)) : (sector K c s).erase p ⊆ near w := by
    obtain ⟨h,cl⟩ := Finset.mem_inter.mp wh
    have wc := mem_sameColor.mp cl
    obtain ⟨i,dst,ps,localize⟩ := localizedOwnerDestination K ho pref (p := p) (y := w) (coreMem.mp pd).1 wc h
    have mem : p ∈ Split.clients K f c i := Finset.mem_filter.mpr ⟨pd,ps,w,wc,h,localize⟩
    have eq := Finset.card_le_one.mp unique i (Split.memLanes.mpr ⟨dst,mem⟩) s lane
    exact eq ▸ localize
  have inBoth : (sector K c s).erase p ⊆ near y ∩ near z := fun w wh =>
    Finset.mem_inter.mpr ⟨sub y yh wh,sub z zh wh⟩
  have limit := (Finset.card_le_card inBoth).trans (commonSmall y z yz)
  have er := Finset.card_erase_add_one (show p ∈ sector K c s from (Finset.mem_filter.mp cli).2.1)
  omega

theorem oneDefect {α : Type} [DecidableEq α] (R : Finset α) (n : α → Nat) (b : Nat)
    (cap : ∀ s ∈ R, n s ≤ b) {s} (sr : s ∈ R) :
    (∑ s ∈ R, n s) ≤ (R.card-1)*b + n s := individualFloor cap le_rfl sr

theorem twoDefects {α : Type} [DecidableEq α] (R : Finset α) (n : α → Nat) (b : Nat)
    (cap : ∀ s ∈ R, n s ≤ b) {s t} (sr : s ∈ R) (tr : t ∈ R) (ts : t ≠ s) :
    (∑ s ∈ R, n s) ≤ (R.card-2)*b + n s + n t := by
  have e := Finset.sum_erase_add R n sr
  have rest := oneDefect (R.erase s) n b (fun x xh => cap x (Finset.mem_erase.mp xh).2) (Finset.mem_erase.mpr ⟨ts,tr⟩)
  have sz := Finset.card_erase_add_one sr
  rw [show (R.erase s).card-1 = R.card-2 by omega] at rest
  omega

theorem extraLaneCharge {α : Type} [DecidableEq α] (D H : Finset α) (n : α → Nat)
    (sub : H ⊆ D) (pos : ∀ p ∈ D, 1 ≤ n p) (twice : ∀ p ∈ H, 2 ≤ n p) :
    D.card + H.card ≤ ∑ p ∈ D, n p := by
  have l := Finset.sum_le_sum (s := D \ H) (f := fun _ => 1) (g := n) (fun p h => pos p (Finset.mem_sdiff.mp h).1)
  have r := Finset.sum_le_sum (s := H) (f := fun _ => 2) (g := n) twice
  have split := Finset.sum_sdiff sub (f := n)
  have sz := Finset.card_sdiff_add_card_eq_card sub
  simp only [Finset.sum_const,smul_eq_mul,Nat.mul_one] at l r
  omega
end Cached8101.Restricted
#print axioms Cached8101.Restricted.narrowSole

