import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SquareFloor
import PEqualNP.Research.L_meta_8101.L_meta_8101_ExactP14SquareClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15GlobalSize
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101BothCoresNine
namespace Cached8101.Cross.BlockBudget.P15Front
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns tagged fringe paired countTypes actual mixed edges Density.coreFloor
set_option maxHeartbeats 1100000
/-- A candidate at the global floor has a nine-core; the other shore has at most eleven vertices. -/
theorem globalCrossings (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool):
    let a:=(core K.A K.B c).card;let b:=(core K.A K.B (!c)).card
    let e:=edges (core K.A K.B c) (core K.A K.B (!c))
    15≤e ∧ (e=15 → (a=9 ∧ b≤11) ∨ (b=9 ∧ a≤11)):=by
  dsimp only
  let A:=core K.A K.B c;let B:=core K.A K.B (!c)
  have l:=coreNineFloor K ho pref tight c;have r:=coreNineFloor K ho pref tight (!c)
  have low:=Density.global K ho pref tight c l r
  change 9≤A.card at l;change 9≤B.card at r
  have cap (d): (core K.A K.B d).card≤21:=by
    have sub:core K.A K.B d⊆sameColor d:=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
    exact (Finset.card_le_card sub).trans ((by decide : ∀q,(sameColor q).card≤21) d)
  have ac:A.card≤21:=cap c;have bc:B.card≤21:=cap (!c)
  have first:15≤edges A B:=by
    by_cases s:19≤A.card+B.card
    · exact low.2.2 s
    · exact squareFloor K ho pref tight (c:=c) (by change A.card=9;omega) (by change B.card=9;omega)
  refine ⟨first,?_⟩;intro eq
  apply Density.sizeAtFloor l r ac bc (low.1.trans_eq eq)
  intro ia ib
  have excl:=ExactP14SquareClosed.squareFloor K ho pref tight c ia ib
  rw [eq] at excl;exact (by decide : ¬16≤15) excl
end Cached8101.Cross.BlockBudget.P15Front
#print axioms Cached8101.Cross.BlockBudget.P15Front.globalCrossings
