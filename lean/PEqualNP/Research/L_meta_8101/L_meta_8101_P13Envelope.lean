import PEqualNP.Research.L_meta_8101.L_meta_8101_P12SpecialSquare
namespace Cached8101.Cross.BlockBudget
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1600000

def Below (D U:Caps):Prop:=D.z≤U.z ∧ D.x≤U.x ∧ D.y≤U.y ∧ D.w≤U.w
instance (D U):Decidable (Below D U):=by unfold Below; infer_instance

theorem enlargeRow {D U k u i} (hu:Below D U) (row:V3 k u D i): V3 k u U i:=by
  obtain ⟨z,x,y,w⟩:=hu
  have p {d}:primary D d i.n i.h i.v → primary U d i.n i.h i.v:=fun ⟨h,e,v⟩=>⟨h,e.trans z,v.trans x⟩
  have c {d r}:clear D d r i.h i.v i.t i.g i.b → clear U d r i.h i.v i.t i.g i.b:=by
    rintro ⟨hg,vb,ce,fr,rest⟩
    exact ⟨by omega,by omega,ce.trans z,fr.trans x,rest⟩
  obtain ⟨⟨h,v,n,t,g,b,pr,cl⟩,pr3,cl3⟩:=row
  exact ⟨⟨h,v,n,t,g,b,p pr,c cl⟩,p pr3,c cl3⟩

def BankOutside (bank:Bank) (j k z o:Nat):Prop:=
  ∀n:Fin (k+1),∀e:Fin (z+1),∀b:Fin (o+1),∀d:Fin (o-b.val+1),
    bank j n e b≤bank j n e (b.val+d.val)
instance (bank j k z o):Decidable (BankOutside bank j k z o):=by unfold BankOutside; infer_instance
theorem bankOutside {bank j k z o n e b c} (h:BankOutside bank j k z o) (nk:n≤k) (ez:e≤z) (bc:b≤c) (co:c≤o):
    bank j n e b≤bank j n e c:=by
  have g:=h ⟨n,by omega⟩ ⟨e,by omega⟩ ⟨b,by omega⟩ ⟨c-b,by change c-b<o-b+1;omega⟩
  simpa only [show b+(c-b)=c by omega] using g

theorem enlargeFits {bank a k j mode D U r s l b z0 out} (hu:Below D U)
    (mono:BankMon bank j k U.z (U.y+U.w)) (outer:BankOutside bank j k z0 out)
    (zu:U.z≤z0) (ou:U.y+U.w≤out)
    (fit:Fits4 bank a k j mode D r s l b) (live:BankLive bank j k D r s l b):
    Fits4 bank a k j mode U r s l b ∧ BankLive bank j k U r s l b:=by
  obtain ⟨hz,hx,hy,hw⟩:=hu
  let e:=en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h
  let n:=k-(r.n+s.n+l.n+b.n)
  have lift:=bankOutside (n:=n) (e:=D.z-e) (b:=D.y+D.w) (c:=U.y+U.w) outer (Nat.sub_le ..) (by omega) (by omega) ou
  have rise:=bankUp (n:=n) (e:=D.z-e) (l:=U.z-e) mono (Nat.sub_le ..) (by omega) (Nat.sub_le ..)
  have cap:=lift.trans rise
  change 0<bank j n (D.z-e) (D.y+D.w) at live
  refine ⟨?_,lt_of_lt_of_le live cap⟩
  obtain ⟨sum,count,tag,fr,clean,clear,pr,px,back,bx,pay⟩:=fit
  refine ⟨sum,count,tag,fr,by omega,by omega,pr.trans hz,px.trans hx,back.trans hz,bx.trans hx,?_⟩
  change _≤_+bank j n (U.z-e) (U.y+U.w)
  change _≤_+bank j n (D.z-e) (D.y+D.w) at pay
  omega

theorem byEnvelope {K f S c D U k p q m} (C:State K f S c k 10 10 p q m D) (hu:Below D U)
    (cost:edges (core K.A K.B c) (core K.A K.B (!c))=15) {bank aCap G H Cata mode count}
    (ok:BankOK bank aCap k 3 (10-k) 15 (3*(10-k))) (outer:BankOutside bank (10-k) k 15 (3*(10-k)))
    (mono:BankMon bank (10-k) k U.z (U.y+U.w))
    (price:U.z≤15 ∧ U.y+U.w≤3*(10-k) ∧ min 10 (k+U.w)≤aCap ∧ p≤2)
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
#print axioms Cached8101.Cross.BlockBudget.byEnvelope

