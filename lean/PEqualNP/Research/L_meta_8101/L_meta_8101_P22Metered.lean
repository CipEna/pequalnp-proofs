import PEqualNP.Research.L_meta_8101.L_meta_8101_P22PhysicalMeters
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22Apply
import PEqualNP.Research.L_meta_8101.L_meta_8101_P22TreePrices
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core vertices pureSigns
set_option maxHeartbeats 2200000
def Atom.dirty (a:Atom):Nat:=if a.extra then 0 else a.h-a.g
def Atom.hot (a:Atom):Nat:=a.g*(a.t-2)
def Atom.fringeFee (a:Atom):Nat:=a.t*(a.b-1)
def Atom.tagFee (a:Atom):Nat:=liveTags a.t a.g
def Below (z:Meter) (a:Atom):Prop:=a.dirty≤z.dirty ∧ a.hot≤z.hot
instance (z a):Decidable (Below z a):=by unfold Below;infer_instance
structure Fits (m:Params) (here there:Meter) (L:Ledger):Prop where
  below : L.All (Below here)
  fringe : L.total (fun a=>(a.fringeFee:Int))+(there.dirty:Int)≤m.D.x
  tag : L.total (fun a=>(a.tagFee:Int))+(there.hot:Int)≤m.D.z

theorem actualFits {K f c d r e} (rev:Bool) {R:ProfileRoute K f c} (F:FreeRoute K f c R)
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f):
    Fits (paramsOf K f c rev d r e) (meter K f c) (meter K f (!c)) (deck F rev):=by
  classical
  have rights (s):=And.intro (actualDirty (K:=K) (f:=f) (c:=c) s) (actualHot F ho pref s)
  have spend:=physicalMeters F ho pref
  rw [freeParts,freeParts] at spend
  constructor
  · constructor
    · intro s _;simpa [Below,deck,point,Atom.dirty,Atom.hot,Atom.extra,show (0:Fin 5)≠1 by decide] using rights s
    constructor
    · intro s _;simp [Below,deck,point,Atom.dirty,Atom.hot,Atom.extra]
    · intro s _;simpa [Below,deck,point,Atom.dirty,Atom.hot,Atom.extra] using rights s
  · rw [castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
    simpa [Ledger.mass,deck,point,Atom.fringeFee,Atom.extra,paramsOf,liveTags] using spend.1
  · rw [castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
    simpa [Ledger.mass,deck,point,Atom.tagFee,Atom.extra,paramsOf,liveTags] using spend.2
def meteredCase (l r:Params):Prop:=
  ∀L R z q,Input l L → Input r R → L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r) →
    R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l) → Fits l z q L → Fits r q z R →False
theorem meteredSound {K f c S d r ltail rtail} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r)
    (l:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤ltail)
    (rh:excess (core K.A K.B (!c)) (core K.A K.B c) 2≤rtail)
    (no:meteredCase (paramsOf K f c false d r ltail) (paramsOf K f (!c) true r d rtail)):False:=by
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨S⟩:=getProfile K ho pref (!c)
  obtain ⟨F,fa⟩:=Aligned19.chooseAligned ho pref R
  obtain ⟨G,ga⟩:=Aligned19.chooseAligned ho pref S
  apply no (deck F false) (deck G true) (meter K f c) (meter K f (!c)) (physicalInput false ho pref tight F fa col row l)
    (physicalInput true ho pref tight G ga (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col)
      (by simpa only [Bool.not_not] using rh))
  · cases c <;> exact visibleCross (d:=r) (e:=rtail) true false ho pref G F col
  · exact visibleCross false true ho pref F G row
  · exact actualFits false F ho pref
  · simpa only [Bool.not_not] using actualFits (d:=r) (r:=d) (e:=rtail) true G ho pref
theorem applyMeterRow {K f c S a b} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (al:(core K.A K.B c).card=a) (bl:(core K.A K.B (!c)).card=b)
    (sh:(a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)) (edge:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (rows:List SignedRow)
    (no:∀w∈rows,meteredCase (leftModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor a b) w)
      (rightModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor b a) w)):
    actualRow K f c∉rows:=by
  intro yes
  have ap:(core K.A K.B c)⊆sameColor c:=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have bp:(core K.A K.B (!c))⊆sameColor (!c):=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have geo:=caps ap bp al bl edge (by tauto)
  have tail:=sizeTails ap bp al bl edge sh
  apply meteredSound ho pref tight geo.1 geo.2 tail.1 tail.2
  have eq:=no _ yes
  simpa only [paramsOf,actualRow,leftModel,rightModel,Bool.false_eq_true,ite_false,ite_true,Bool.not_not,al,bl,
    actualFlip K f c] using eq
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.applyMeterRow
