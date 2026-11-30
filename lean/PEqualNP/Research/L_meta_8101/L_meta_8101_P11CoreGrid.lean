import PEqualNP.Research.L_meta_8101.L_meta_8101_P11PlaneGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11FrontierFloors
namespace Cached8101.Cross.Density
open SixCore (core coreMem)
attribute [local irreducible] near vertices core pureSigns
set_option maxHeartbeats 600000
def operandFloor (a b : Nat) := if a=9 ∧ b=9 then 14 else if (a=9 ∧ b=10) ∨ (a=10 ∧ b=9) then 15 else 0
def coreFloor (a b : Nat) := max (atSize a b).floor (operandFloor a b)
theorem global (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v))
    (pref : PrefersSingles K.A K.B f) {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool)
    (aa : 9≤(core K.A K.B c).card) (bb : 9≤(core K.A K.B (!c)).card) :
    let A:=core K.A K.B c; let B:=core K.A K.B (!c)
    coreFloor A.card B.card≤edges A B ∧ 14≤edges A B ∧ (19≤A.card+B.card → 15≤edges A B) := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  change 9≤A.card at aa; change 9≤B.card at bb
  have geo:=lower ap bp aa bb
  have ops : operandFloor A.card B.card≤edges A B:=by
    unfold operandFloor
    split
    · rename_i h; exact (BlockBudget.frontierFloors K ho pref tight c h.1).1 h.2
    split
    · rename_i h; rcases h with ⟨ac,bc⟩|⟨ac,bc⟩
      · exact (BlockBudget.frontierFloors K ho pref tight c ac).2 bc
      · have x:=(BlockBudget.frontierFloors K ho pref tight (!c) bc).2 (by simpa only [Bool.not_not] using ac)
        simp only [Bool.not_not] at x
        change 15≤edges B A at x
        rw [symmetric B A] at x
        exact x
    · exact Nat.zero_le _
  have full : coreFloor A.card B.card≤edges A B:=max_le geo ops
  have h1:=Finset.card_le_card ap; have h2:=Finset.card_le_card bp
  rw [show (sameColor c).card=21 from (by decide : ∀d,(sameColor d).card=21) c] at h1
  rw [show (sameColor (!c)).card=21 from (by decide : ∀d,(sameColor d).card=21) (!c)] at h2
  have audit : ∀i j : Fin 13,14≤coreFloor (9+i.val) (9+j.val) ∧
      (19≤(9+i.val)+(9+j.val) → 15≤coreFloor (9+i.val) (9+j.val)):=by decide +kernel
  have floor:=audit ⟨A.card-9,by omega⟩ ⟨B.card-9,by omega⟩
  change 14≤coreFloor (9+(A.card-9)) (9+(B.card-9)) ∧ _ at floor
  change (14≤coreFloor (9+(A.card-9)) (9+(B.card-9))) ∧
     (19≤(9+(A.card-9))+(9+(B.card-9)) → 15≤coreFloor (9+(A.card-9)) (9+(B.card-9))) at floor
  rw [show 9+(A.card-9)=A.card by omega,show 9+(B.card-9)=B.card by omega] at floor
  exact ⟨full,floor.1.trans full,fun s => (floor.2 s).trans full⟩
end Cached8101.Cross.Density
#print axioms Cached8101.Cross.Density.global
