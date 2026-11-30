import PEqualNP.Research.L_meta_8101.L_meta_8101_P18EqualityWindow
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18FourClosed
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11CoreGrid
import PEqualNP.Research.L_meta_8101.L_meta_8101_Cloud8101BothCoresNine
namespace Cached8101.Cross.BlockBudget.Fringe18
def equalityShapes:List Caps:=[⟨8,3,3,2⟩,⟨7,3,3,3⟩,⟨7,3,4,2⟩,⟨7,4,3,2⟩,
  ⟨6,3,4,3⟩,⟨6,4,3,3⟩,⟨6,3,5,2⟩,⟨6,5,3,2⟩,⟨6,4,4,2⟩]
theorem cutFour {D:Caps} (mem:D∈nextShapes) (diff:D≠Six18.fourContact):D∈equalityShapes:=by
  have table:∀q∈nextShapes,q≠Six18.fourContact → q∈equalityShapes:=by decide +kernel
  exact table D mem diff

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
def sizeShapes:List (Nat×Nat):=[(9,9),(9,10),(10,9),(9,11),(11,9),(10,10)]
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns Density.coreFloor
theorem equalitySizes {K f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool)
    (eq:edges (core K.A K.B c) (core K.A K.B (!c))=16):
    ((core K.A K.B c).card,(core K.A K.B (!c)).card)∈sizeShapes:=by
  let A:=core K.A K.B c;let B:=core K.A K.B (!c)
  have l:9≤A.card:=coreNineFloor K ho pref tight c
  have r:9≤B.card:=coreNineFloor K ho pref tight (!c)
  have cap:Density.coreFloor A.card B.card≤16:=(Density.global K ho pref tight c l r).1.trans_eq eq
  have sizes (d): (core K.A K.B d).card≤21:=by
    have sub:core K.A K.B d⊆sameColor d:=fun _ m=>mem_sameColor.mpr (coreMem.mp m).1
    exact (Finset.card_le_card sub).trans ((by decide : ∀q,(sameColor q).card≤21) d)
  have au:A.card≤21:=sizes c;have bu:B.card≤21:=sizes (!c)
  have grid:∀i j:Fin 13,Density.coreFloor (9+i.val) (9+j.val)≤16 →
       (9+i.val,9+j.val)∈sizeShapes:=by decide +kernel
  have aeq:9+(A.card-9)=A.card:=by omega
  have beq:9+(B.card-9)=B.card:=by omega
  have row:=grid ⟨A.card-9,by omega⟩ ⟨B.card-9,by omega⟩
  change Density.coreFloor (9+(A.card-9)) (9+(B.card-9))≤16 →
    (9+(A.card-9),9+(B.card-9))∈sizeShapes at row
  rw [aeq,beq] at row
  exact row cap
end Cached8101.Cross.BlockBudget.Fringe18
