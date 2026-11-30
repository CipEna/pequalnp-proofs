import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Coupled
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Raise
namespace Cached8101.Cross.BlockBudget.Front21
def mixPrice (α β:Nat) (a:Atom):Int:=(α:Int)*a.mixedUse+(β:Int)*a.mixedFringe
theorem sumMixPrice (L:Ledger) (α β:Nat):L.total (mixPrice α β)=
    (α:Int)*L.total (fun a=>(a.mixedUse:Int))+(β:Int)*L.total (fun a=>(a.mixedFringe:Int)):=by
  simp only [Ledger.total,mixPrice,Finset.sum_add_distrib,Finset.mul_sum,mul_add]
  ring
def Charged (m:Params) (W:Weigh) (other α β:Nat):Prop:=
  ∀a,Local m a → 0<m.num a.role → 0≤W.visibleBill other m a+1*mixPrice α β a
theorem lowerCharged {m d W other α β} (up:Raised m.D d) (ok:Charged {m with D:=d} W other α β):Charged m W other α β:=by
  intro a loc pos
  exact ok a (relaxLocal up loc) pos
theorem coupledPrices {m n L R} (l:Input m L) (r:Input n R) (W Z:Weigh) (α β:Nat)
    (lr:L.total (fun a=>(a.owners:Int))≤R.total (fun a=>(a.visibleRoom n:Int)))
    (rl:R.total (fun a=>(a.owners:Int))≤L.total (fun a=>(a.visibleRoom m:Int)))
    (x:L.total (fun a=>(a.mixedUse:Int))+R.total (fun a=>(a.mixedFringe:Int))≤m.mixedSigns)
    (y:R.total (fun a=>(a.mixedUse:Int))+L.total (fun a=>(a.mixedFringe:Int))≤m.mixedSigns)
    (le:Charged m W Z.cross α β) (re:Charged n Z W.cross β α)
    (bad:W.limit m+Z.limit n+((α:Int)+(β:Int))*m.mixedSigns<0):False:=by
  have h:=visibleCombined l r W Z lr rl le re
  rw [sumMixPrice,sumMixPrice] at h
  have lx:=mul_le_mul_of_nonneg_left x (Int.natCast_nonneg α)
  have ly:=mul_le_mul_of_nonneg_left y (Int.natCast_nonneg β)
  rw [mul_add] at lx ly
  rw [add_mul] at bad
  omega
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.coupledPrices
