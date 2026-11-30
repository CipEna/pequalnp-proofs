import PEqualNP.Research.L_meta_8101.L_meta_8101_P13Envelope
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000
theorem byTightEnvelope {K f S c D U k p q m} (C:State K f S c k 10 10 p q m D) (hu:Below D U)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) {bank aCap G H Cata mode count Zmax Omax}
    (ok:BankOK bank aCap k 3 (10-k) Zmax Omax) (outer:BankOutside bank (10-k) k Zmax Omax)
    (mono:BankMon bank (10-k) k U.z (U.y+U.w))
    (price:U.z≤Zmax ∧ U.y+U.w≤Omax ∧ min 10 (k+U.w)≤aCap ∧ p≤2)
    (lim:Allowed K f c mode) (cnt:(activeMix K f c).card≤count) (two:count≤2)
    (grid:CleanGrid G 10 k mode count U) (cat:CatalogOK Cata 10 k U)
    (merged:Merged bank G H k (10-k) U) (checks:CheckedPairs Cata H 10 k U) : False:=by
  obtain ⟨col,row⟩:=square15Degrees K c C.leftSize C.rightSize cost
  have ⟨dz,_,dy,dw⟩:=hu
  have profile:=cleanShore K C.owns C.prefers c ok col row lim C.shared.le
    (by rw [C.rightSize,C.shared]) (by rw [C.allocation];exact dz.trans price.1)
    (by rw [C.allocation];have h:=price.2.1;omega)
    (by rw [C.leftSize,C.shared,C.allocation];have h:=price.2.2.1;omega)
    (by rw [C.pure];exact price.2.2.2) rfl (cnt.trans two)
  rw [C.leftSize,C.shared,C.rightSize,C.pure,C.allocation] at profile
  obtain ⟨r,s,l,b,rv,sv,_,lv,bv,pb,pl,fit,live,debt⟩:=profile
  obtain ⟨newfit,newlive⟩:=enlargeFits hu mono outer price.1 price.2.1 fit live
  have offer:=grid l b (enlargeRow hu lv) (enlargeRow hu bv) (fun h=>pb (cnt.trans h)) (fun h=>pl (by omega)) (by have h:=fit.1;omega) (debt.trans dy)
  exact noMarket newfit newlive (enlargeRow hu rv) (enlargeRow hu sv) cat mono merged checks offer

end Cached8101.Cross.BlockBudget
