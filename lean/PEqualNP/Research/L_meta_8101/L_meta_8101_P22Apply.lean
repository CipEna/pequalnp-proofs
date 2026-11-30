import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ApplyPrice
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ActualPair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Prices
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1900000
theorem dropVisible (a r t g b v opp:Nat):
    visibleCap a r t g b v opp≤visibleCap a r t g b v 0:=by
  by_cases pos:0<opp
  · simp [visibleCap,pos]
  · have eq:opp=0:=by omega
    rw [eq]
theorem visibleCross {K f c d r e} (v1 v2:Bool) (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    {S:ProfileRoute K f (!c)} (G:FreeRoute K f (!c) S)
    (cap:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r):
    (deck G v2).total (fun s=>(s.owners:Int))≤(deck F v1).total (fun s=>(s.visibleRoom (paramsOf K f c v1 d r e):Int)):=by
  classical
  rw [castMass,castMass]
  apply Int.ofNat_le.mpr
  have paid:=visibleHolders F ho pref cap
  let A:=core K.A K.B (!c);let U:=fringe K f c;let L:=freeFor K f c
  have upper (s):visibleSlots F r s≤visibleCap A.card r (F.t s) (FreeRoute.g K f c s) (FreeRoute.b K f c s) (v K f c s) 0:=by
    exact dropVisible _ _ _ _ _ _ _
  have more:=Finset.sum_le_sum (s:=L) (fun s _=>Nat.mul_le_mul_left (v K f c s) (upper s))
  have total:=paid.trans more
  simp_rw [←ProfileRoute.wholeHeld ho pref] at total
  rw [freeParts] at total
  simpa [Ledger.mass,deck,Atom.owners,Atom.visibleRoom,Atom.extra,point,paramsOf,A,L] using total

def visibleCase (l r:Params):Prop:=
  ∀L R,Input l L → Input r R → L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r) →
    R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l) → False
theorem visibleSound {K f c S d r ltail rtail} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r)
    (l:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤ltail)
    (rh:excess (core K.A K.B (!c)) (core K.A K.B c) 2≤rtail)
    (no:visibleCase (paramsOf K f c false d r ltail) (paramsOf K f (!c) true r d rtail)):False:=by
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨S⟩:=getProfile K ho pref (!c)
  obtain ⟨F,fa⟩:=Aligned19.chooseAligned ho pref R
  obtain ⟨G,ga⟩:=Aligned19.chooseAligned ho pref S
  apply no (deck F false) (deck G true) (physicalInput false ho pref tight F fa col row l)
    (physicalInput true ho pref tight G ga (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col)
      (by simpa only [Bool.not_not] using rh))
  · cases c <;> exact visibleCross (d:=r) (e:=rtail) true false ho pref G F col
  · exact visibleCross false true ho pref F G row
theorem applyVisibleRow {K f c S a b} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (al:(core K.A K.B c).card=a) (bl:(core K.A K.B (!c)).card=b)
    (sh:(a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)) (edge:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (rows:List SignedRow)
    (no:∀w∈rows,visibleCase (leftModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor a b) w)
      (rightModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor b a) w)):
    actualRow K f c∉rows:=by
  intro yes
  have ap:(core K.A K.B c)⊆sameColor c:=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have bp:(core K.A K.B (!c))⊆sameColor (!c):=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have geo:=caps ap bp al bl edge (by tauto)
  have tail:=sizeTails ap bp al bl edge sh
  apply visibleSound ho pref tight geo.1 geo.2 tail.1 tail.2
  have eq:=no _ yes
  simpa only [paramsOf,actualRow,leftModel,rightModel,Bool.false_eq_true,ite_false,ite_true,Bool.not_not,al,bl,
    actualFlip K f c] using eq
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.applyVisibleRow
