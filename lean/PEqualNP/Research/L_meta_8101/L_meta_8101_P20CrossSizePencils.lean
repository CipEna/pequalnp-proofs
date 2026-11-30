import PEqualNP.Research.L_meta_8101.L_meta_8101_P20PencilCap
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20MixedDemand
namespace Cached8101.Cross.BlockBudget.Owners20
open SixCore (core)
open ProfileRoute (h v)
open Restricted (omissions)
attribute [local irreducible] vertices near pureSigns core
set_option maxHeartbeats 900000
noncomputable def oppositeCap {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R):Nat:=
  min (paired f).card (∑s∈freeFor K f c,pencilSlots (paired f).card (F.t s) (FreeRoute.g K f c s)
    (v K f c s) (v K f (!c) s))
theorem jointOwnerCeiling {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f) {s}
    (mem:s∈unpairedCoreSigns K f (!c)):h K f (!c) s≤oppositeCap F:=by
  obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp mem
  change q∈fringe K f (!(!c)) at qm;rw [Bool.not_not] at qm
  exact le_min ((Finset.card_le_card Finset.inter_subset_left).trans_eq (taggedCount ho (!c))) (pencilCount F ho pref qm)

/-- Opposite-shore backup eligibility simultaneously limits all three omission
budgets. Neither core size nor the number of shared signs is fixed. -/
theorem coupledDemand {K f c i j m} (R:ProfileRoute K f c) {B:ProfileRoute K f (!c)} (F:FreeRoute K f (!c) B)
    (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (mix:mixed K f c={m}) (thin:(omissions K c m).card≤1):
    let k:=(paired f).card;let a:=(core K.A K.B c).card;let u:=(fringe K f c).card
    let H:=h K f c;let Vv:=v K f c;let D:=actual K f c;let rate:=oppositeCap F
    k*(a-1)≤D.z+D.x+H i*(a-H i-Vv i)+H j*(a-H j-Vv j)+H m*min 1 (a-H m-Vv m)+rate*(D.y+D.w) ∧
    k*(k-1)≤D.z+H i*(k-H i)+H j*(k-H j)+H m*min 1 (k-H m)+rate*D.y ∧
    k*u≤D.x+H i*(u-Vv i)+H j*(u-Vv j)+H m*min 1 (u-Vv m)+rate*D.w:=by
  apply mixedDemand R ho pref ij pair mix thin
  intro s sm
  simpa only [Bool.not_not] using jointOwnerCeiling F ho pref (s:=s) (by simpa only [Bool.not_not] using sm)
end Cached8101.Cross.BlockBudget.Owners20
#print axioms Cached8101.Cross.BlockBudget.Owners20.coupledDemand
