import PEqualNP.Research.L_meta_8101.L_meta_8101_P20SingleActual
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
import PEqualNP.Research.L_meta_8101.L_meta_8101_P13FringeCounts
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z12X1X2X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z12X2X1X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z12X2X2X0
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z13X1X1X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z14X0X1X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z14X1X0X1
import PEqualNP.Research.L_meta_8101.L_meta_8101_P20Scan8Z15X0X0X1

namespace Cached8101.Cross.BlockBudget.Owners20.Single
open SixCore (core)
attribute [local irreducible] vertices near pureSigns core paired
set_option maxHeartbeats 1600000
set_option maxRecDepth 50000
def small:List Caps:=[⟨12,1,2,1⟩,⟨12,2,1,1⟩,⟨12,2,2,0⟩,⟨13,1,1,1⟩,⟨14,0,1,1⟩,⟨14,1,0,1⟩,⟨15,0,0,1⟩]
theorem eightTriple {K f c} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=8) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=3) (p':(pureSigns K f (!c)).card=3)
    (sh:(actual K f c).w>1 ∨ actual K f c∈small):False:=by
  classical
  obtain ⟨q,qu⟩:=Finset.card_eq_one.mp (show (fringe K f c).card=1 by rw [Fringe18.fringeCount ho pref,a,k])
  obtain ⟨r,ru⟩:=Finset.card_eq_one.mp (show (fringe K f (!c)).card=1 by rw [Fringe18.fringeCount ho pref,b,k])
  rcases sh with huge|ds
  · have z:=edgeProduct (fringe K f c) (fringe K f (!c))
    change (actual K f c).w≤_ at z;rw [qu,ru,Finset.card_singleton,Finset.card_singleton] at z;omega
  have count:=partsCount K ho c
  have empty:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  obtain ⟨R⟩:=getProfile K ho pref c
  obtain ⟨B⟩:=getProfile K ho pref (!c)
  let L:=signature K f c r
  let M:=signature K f (!c) q
  have left:produced (actual K f c) L:=actualProfile R ho pref k p empty qu ru
  have right:produced (actual K f c).flip M:=by
    rw [←actualFlip];exact actualProfile B ho pref k p' ((mixed_swap K f c).trans empty) ru (by simpa only [Bool.not_not] using qu)
  have good:compatible 8 (actual K f c) L M:=(k ▸ compatibility R ho pref qu ru empty)
  have good':compatible 8 (actual K f c).flip M L:=by
    rw [←actualFlip,←k]
    simpa only [Bool.not_not] using compatibility B ho pref ru (q:=r) (r:=q)
      (by simpa only [Bool.not_not] using qu) ((mixed_swap K f c).trans empty)
  simp only [small,List.mem_cons,List.not_mem_nil,or_false] at ds
  rcases ds with d|d|d|d|d|d|d
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z12X1X2X1.out,∀r∈P20Scan8Z12X2X1X1.out,compatible 8 P20Scan8Z12X1X2X1.D l r → compatible 8 P20Scan8Z12X2X1X1.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z12X1X2X1.complete left) _ (projected P20Scan8Z12X2X1X1.complete right) good good'
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z12X2X1X1.out,∀r∈P20Scan8Z12X1X2X1.out,compatible 8 P20Scan8Z12X2X1X1.D l r → compatible 8 P20Scan8Z12X1X2X1.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z12X2X1X1.complete left) _ (projected P20Scan8Z12X1X2X1.complete right) good good'
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z12X2X2X0.out,∀r∈P20Scan8Z12X2X2X0.out,compatible 8 P20Scan8Z12X2X2X0.D l r → compatible 8 P20Scan8Z12X2X2X0.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z12X2X2X0.complete left) _ (projected P20Scan8Z12X2X2X0.complete right) good good'
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z13X1X1X1.out,∀r∈P20Scan8Z13X1X1X1.out,compatible 8 P20Scan8Z13X1X1X1.D l r → compatible 8 P20Scan8Z13X1X1X1.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z13X1X1X1.complete left) _ (projected P20Scan8Z13X1X1X1.complete right) good good'
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z14X0X1X1.out,∀r∈P20Scan8Z14X1X0X1.out,compatible 8 P20Scan8Z14X0X1X1.D l r → compatible 8 P20Scan8Z14X1X0X1.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z14X0X1X1.complete left) _ (projected P20Scan8Z14X1X0X1.complete right) good good'
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z14X1X0X1.out,∀r∈P20Scan8Z14X0X1X1.out,compatible 8 P20Scan8Z14X1X0X1.D l r → compatible 8 P20Scan8Z14X0X1X1.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z14X1X0X1.complete left) _ (projected P20Scan8Z14X0X1X1.complete right) good good'
  · rw [d] at left right good good'
    have excl:∀l∈P20Scan8Z15X0X0X1.out,∀r∈P20Scan8Z15X0X0X1.out,compatible 8 P20Scan8Z15X0X0X1.D l r → compatible 8 P20Scan8Z15X0X0X1.D r l → False:=by decide +kernel
    exact excl _ (projected P20Scan8Z15X0X0X1.complete left) _ (projected P20Scan8Z15X0X0X1.complete right) good good'
end Cached8101.Cross.BlockBudget.Owners20.Single
#print axioms Cached8101.Cross.BlockBudget.Owners20.Single.eightTriple
