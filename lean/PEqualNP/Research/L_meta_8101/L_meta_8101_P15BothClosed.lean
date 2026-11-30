import PEqualNP.Research.L_meta_8101.L_meta_8101_P15IsolatedFringe
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SpareOwners
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1200000
theorem bothClosed (K:Candidate) {f c b} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (ac:(core K.A K.B c).card=9) (bc:(core K.A K.B (!c)).card=b) (sz:b=9 ∨ b=10):
    b+7≤edges (core K.A K.B c) (core K.A K.B (!c)):=by
  obtain ⟨lower,survive⟩:=narrowWindow K ho pref c k p q ac bc sz
  by_contra! small
  have D:=actual K f c
  have keep:=survive (by omega)
  have size (d):(fringe K f d).card=(core K.A K.B d).card-8:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref d),taggedCount ho,k]
  have one:(fringe K f c).card=1:=by rw [size,ac]
  have opp:(fringe K f (!c)).card=b-8:=by rw [size,bc]
  have nz:(fringe K f (!c)).Nonempty:=Finset.card_pos.mp (by omega)
  have iso:=isolatedFringe K ho pref k p q one nz
  rcases sz with rfl|rfl
  · simp only [extreme,ite_true,List.mem_singleton] at keep
    apply iso <;> rw [keep]
  · change actual K f c∈[⟨12,1,2,1⟩,⟨14,0,0,2⟩] at keep
    rcases List.mem_cons.mp keep with spare|last
    · have mix:(mixed K f (!c)).card=0:=by rw [mixed_swap];have eq:=partsCount K ho c;omega
      apply spareOwners K (c:=!c) ho pref k q mix (by simpa only [Bool.not_not] using one) (by omega)
      all_goals rw [actualFlip,spare];decide
    · have eq:=List.mem_singleton.mp last
      apply iso <;> rw [eq]
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.bothClosed
