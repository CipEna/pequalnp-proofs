import PEqualNP.Research.L_meta_8101.L_meta_8101_P12QuadCheck
namespace Cached8101.Cross.BlockBudget
set_option maxHeartbeats 2500000
def profit (a:Nat) (r:Item):=r.h*(a-r.h-r.v)
abbrev Catalog:=Nat→Nat→List Item
def Better (a:Nat) (u r:Item):Prop:=u.n=r.n ∧ u.t=r.t ∧ r.h≤u.h ∧ r.v≤u.v ∧ r.g≤u.g ∧ r.b≤u.b ∧
  en u.n u.h≤en r.n r.h ∧ u.n*u.v≤r.n*r.v ∧ ce u.t u.g≤ce r.t r.g ∧ u.t*u.b≤r.t*r.b ∧ profit a r≤profit a u
instance (a u r):Decidable (Better a u r):=by unfold Better; infer_instance
def CatalogOK (C:Catalog) (a k:Nat) (D:Caps):Prop:=
  ∀t:Fin (k+1),(pool k (a-k) D t).all (fun r=>if primary D 3 r.n r.h r.v ∧ clear D 3 3 r.h r.v r.t r.g r.b then
    (C r.n r.t).any fun u=>decide (Better a u r) else true)=true
instance (C a k D):Decidable (CatalogOK C a k D):=by unfold CatalogOK;infer_instance
def Merged (bank:Bank) (G H:Grid) (k j:Nat) (D:Caps):Prop:=
  ∀n:Fin (k+1),∀m:Fin (k-n.val+1),∀t:Fin (k+1),∀v∈G m t,∀e:Fin (D.z-v.z+1),
    v.z≤D.z → 0<bank j n e (D.y+D.w) → Has (H (n.val+m.val) t) ⟨e.val+v.z,v.c,v.v+bank j n e (D.y+D.w)⟩
instance (b G H k j D):Decidable (Merged b G H k j D):=by unfold Merged;infer_instance
def shop (k:Nat) (C:Catalog):=(List.range 4).flatMap fun n=>(List.range (k+1)).flatMap fun t=>C n t
def passesPair (H:Grid) (a k:Nat) (D:Caps) (r s:Item) : Bool:=
  if k≤r.h+s.h ∧ a-k≤r.v+s.v ∧ k≤r.g+s.g+D.y ∧ a-k≤r.b+s.b+D.w ∧ r.n*r.v+s.n*s.v≤D.x ∧ r.t*r.b+s.t*s.b≤D.x then
    (H (k-(r.n+s.n)) (k-(r.t+s.t))).all fun v=>decide (en r.n r.h+en s.n s.h+v.z≤D.z ∧ ce r.t r.g+ce s.t s.g+v.c≤D.z →
        D.z+D.x+profit a r+profit a s+v.v<k*(a-1)+1)
  else true
def CheckedPairs (C:Catalog) (H:Grid) (a k:Nat) (D:Caps):Prop:=
  ((shop k C).all fun r=>(shop k C).all fun s=>passesPair H a k D r s)=true
instance (C H a k D):Decidable (CheckedPairs C H a k D):=by unfold CheckedPairs;infer_instance
theorem bought {C a k D} (cat:CatalogOK C a k D) {r} (rv:V3 k (a-k) D r):
    ∃u∈shop k C,Better a u r:=by
  have z:=List.all_eq_true.mp (cat ⟨r.t,by have a:=rv.1.1;have b:=rv.1.2.2.2.1;omega⟩) r (inPool rv.1)
  rw [ite_eq_left rv.2] at z
  obtain ⟨s,sm,sb⟩:=List.any_eq_true.mp z
  exact ⟨s,List.mem_flatMap.mpr ⟨r.n,List.mem_range.mpr (Nat.lt_succ_of_le rv.1.2.2.1),List.mem_flatMap.mpr
    ⟨r.t,List.mem_range.mpr (by have a:=rv.1.1;have b:=rv.1.2.2.2.1;omega),sm⟩⟩,of_decide_eq_true sb⟩
theorem noMarket {bank G H C a k j mode D r s l b}
    (fit:Fits4 bank a k j mode D r s l b) (live:BankLive bank j k D r s l b)
    (rv:V3 k (a-k) D r) (sv:V3 k (a-k) D s) (cat:CatalogOK C a k D)
    (mono:BankMon bank j k D.z (D.y+D.w)) (merged:Merged bank G H k j D) (checked:CheckedPairs C H a k D)
    (offer:∃v∈G (l.n+b.n) (l.t+b.t),Dominates v (plus (bid a mode l) (bid a mode b))) : False:=by
  obtain ⟨tt,nn,hh,vv,gg,bb,ee,ff,cc,xx,dm⟩:=fit
  obtain ⟨v,vm,vz,vc,vv'⟩:=offer
  change v.z≤en l.n l.h+en b.n b.h at vz
  change v.c≤ce l.t l.g+ce b.t b.g at vc
  change l.h*min mode (a-l.h)+b.h*min mode (a-b.h)≤v.v at vv'
  let n:=k-(r.n+s.n+l.n+b.n); let E:=D.z-(en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h)
  change 0<bank j n E (D.y+D.w) at live
  have ne:n+(l.n+b.n)=k-(r.n+s.n):=by dsimp [n];omega
  have es:E+(en r.n r.h+en s.n s.h+en l.n l.h+en b.n b.h)=D.z:=by dsimp [E];omega
  have m:=merged ⟨n,by dsimp [n];omega⟩ ⟨l.n+b.n,by change l.n+b.n<k-n+1;omega⟩ ⟨l.t+b.t,by omega⟩ v vm
    ⟨E,by change E<D.z-v.z+1;omega⟩ (by omega) live
  obtain ⟨u,um,uz,uc,up⟩:=getOffer m
  change u∈H (n+(l.n+b.n)) (l.t+b.t) at um
  change u.z≤E+v.z at uz; change u.c≤v.c at uc; change v.v+bank j n E (D.y+D.w)≤u.v at up
  obtain ⟨x,xm,xn,xt,xh,xv,xg,xb,xe,xf,xc,xx',xp⟩:=bought cat rv
  obtain ⟨y,ym,yn,yt,yh,yv,yg,yb,ye,yf,yc,yx,yp⟩:=bought cat sv
  have checked':=List.all_eq_true.mp (List.all_eq_true.mp checked x xm) y ym
  unfold passesPair at checked'
  rw [ite_eq_left (show k≤x.h+y.h ∧ a-k≤x.v+y.v ∧ k≤x.g+y.g+D.y ∧ a-k≤x.b+y.b+D.w ∧ x.n*x.v+y.n*y.v≤D.x ∧ x.t*x.b+y.t*y.b≤D.x from ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩)] at checked'
  have use:u∈H (k-(x.n+y.n)) (k-(x.t+y.t)):=by rw [xn,yn,xt,yt,←ne,show k-(r.t+s.t)=l.t+b.t by omega];exact um
  have no:=(of_decide_eq_true (List.all_eq_true.mp checked' u use)) ⟨by omega,by omega⟩
  change k*(a-1)+1≤D.z+D.x+profit a r+profit a s+l.h*min mode (a-l.h)+b.h*min mode (a-b.h)+bank j n E (D.y+D.w) at dm
  omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.noMarket
