import PEqualNP.Research.L_meta_8101.L_meta_8101_P14HolderProfile
import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SpecialSquare
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1400000
def tinyGrid:Grid:=fun n t=>if n≤1 ∧ t≤1 then [⟨0,0,1⟩] else []
theorem tinyOffer {D l} (v:V3 7 0 D l) (cap:l.h≤1):
    ∃u∈tinyGrid l.n l.t,Dominates u (bid 10 1 l):=by
  have good:=slimOf v
  obtain ⟨nh,_,_,th,_⟩:=good
  refine ⟨⟨0,0,1⟩,by simp [tinyGrid,show l.n≤1 by omega,show l.t≤1 by omega],Nat.zero_le _,Nat.zero_le _,?_⟩
  change l.h*min 1 (10-l.h)≤1
  exact (Nat.mul_le_mul cap (min_le_left _ _)).trans (by decide)
theorem smallHolderMarket {K f S c p q m D} (C:State K f S c 7 10 10 p q m D)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) {bank aCap H Cata count}
    (ok:BankOK bank aCap 7 3 (10-7) 15 (3*(10-7)))
    (mono:BankMon bank (10-7) 7 D.z (D.y+D.w))
    (price:D.z≤15 ∧ D.y+D.w≤3*(10-7) ∧ min 10 (7+D.w)≤aCap ∧ p≤2)
    (lim:Allowed K f c 1) (cnt:(activeMix K f c).card≤count) (one:count≤1)
    (mass:(∑i∈mixed K f c,ProfileRoute.h K f c i)≤1) (cat:CatalogOK Cata 10 7 D)
    (merged:Merged bank tinyGrid H 7 (10-7) D) (checks:CheckedPairs Cata H 10 7 D) : False:=by
  obtain ⟨col,row⟩:=square15Degrees K c C.leftSize C.rightSize cost
  have profile:=holderShore K C.owns C.prefers c ok col row lim C.shared.le
    (by rw [C.rightSize,C.shared]) (by rw [C.allocation]; exact price.1)
    (by rw [C.allocation]; exact price.2.1) (by rw [C.leftSize,C.shared,C.allocation]; exact price.2.2.1)
    (by rw [C.pure]; exact price.2.2.2) rfl (cnt.trans (one.trans (by decide))) mass
  rw [C.leftSize,C.shared,C.rightSize,C.pure,C.allocation] at profile
  obtain ⟨r,s,l,b,rv,sv,ps,lv,bv,pb,pl,cap,fit,live,debt⟩:=profile
  have bz:=pb (cnt.trans one)
  have offer:=tinyOffer lv (show l.h≤1 by omega)
  have tail:∃v∈tinyGrid (l.n+b.n) (l.t+b.t),Dominates v (plus (bid 10 1 l) (bid 10 1 b)):=by
    rw [bz];simpa [zero,plus,bid,en,ce,gain] using offer
  exact noMarket fit live rv sv cat mono merged checks tail
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.smallHolderMarket
