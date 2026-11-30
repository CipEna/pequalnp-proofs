import PEqualNP.Research.L_meta_8101.L_meta_8101_P21ActualBudgets
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1900000
theorem physicalInput {K f c S d r e} (rev:Bool) (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (agree:Aligned19.Agrees R F)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r)
    (geo:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤e):
    Input (paramsOf K f c rev d r e) (deck F rev):=by
  have counts:=actualCounts (d:=d) (r:=r) (e:=e) rev F ho pref
  exact ⟨positiveRows (actualLocal rev ho pref tight F agree col row) counts,counts,actualBudgets rev ho pref F geo⟩

theorem dropOpp (a r t g v opp:Nat):
    holderSlots a r t g v opp≤holderSlots a r t g v 0:=by
  by_cases pos:0<opp
  · simp [holderSlots,pos]
  · have eq:opp=0:=by omega
    rw [eq]
theorem actualCross {K f c d r e} (v1 v2:Bool) (ho:∀u,Owns K.A K.B u (f u))
    (pref:PrefersSingles K.A K.B f) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    {S:ProfileRoute K f (!c)} (G:FreeRoute K f (!c) S)
    (cap:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r):
    (deck G v2).total (fun s=>(s.owners:Int))≤(deck F v1).total (fun s=>(s.room (paramsOf K f c v1 d r e):Int)):=by
  classical
  rw [castMass,castMass]
  apply Int.ofNat_le.mpr
  have paid:=collectiveHolders F ho pref cap
  let A:=core K.A K.B (!c);let U:=fringe K f c;let L:=freeFor K f c
  have upper (s):slots F r s≤holderSlots A.card r (F.t s) (FreeRoute.g K f c s) (v K f c s) 0:=by
    exact dropOpp _ _ _ _ _ _
  have more:=Finset.sum_le_sum (s:=L) (fun s _=>Nat.mul_le_mul_left (v K f c s) (upper s))
  have total:=paid.trans more
  simp_rw [←ProfileRoute.wholeHeld ho pref] at total
  rw [freeParts] at total
  simpa [Ledger.mass,deck,Atom.owners,Atom.room,Atom.extra,point,paramsOf,A,L] using total

def pairCase (l r:Params):Prop:=
  ∀L R,Input l L → Input r R → L.total (fun s=>s.owners)≤R.total (fun s=>s.room r) →
    R.total (fun s=>s.owners)≤L.total (fun s=>s.room l) → False
theorem caseSound {K f c S d r ltail rtail} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r)
    (l:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤ltail)
    (rh:excess (core K.A K.B (!c)) (core K.A K.B c) 2≤rtail)
    (no:pairCase (paramsOf K f c false d r ltail) (paramsOf K f (!c) true r d rtail)):False:=by
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨S⟩:=getProfile K ho pref (!c)
  obtain ⟨F,fa⟩:=Aligned19.chooseAligned ho pref R
  obtain ⟨G,ga⟩:=Aligned19.chooseAligned ho pref S
  apply no (deck F false) (deck G true) (physicalInput false ho pref tight F fa col row l)
    (physicalInput true ho pref tight G ga (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col)
      (by simpa only [Bool.not_not] using rh))
  · cases c <;> exact actualCross (d:=r) (e:=rtail) true false ho pref G F col
  · exact actualCross false true ho pref F G row
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.caseSound
