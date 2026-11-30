import PEqualNP.Research.L_meta_8101.L_meta_8101_P22MeterPrices
import PEqualNP.Research.L_meta_8101.L_meta_8101_P21MixedBudget
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (v)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2200000
def Atom.mixedUse (a:Atom):Nat:=if a.role=0 ∨ a.role=1 then 0 else if 0<a.t then 1 else 0
def Atom.mixedFringe (a:Atom):Nat:=if a.role=0 ∨ a.role=1 then 0 else if 0<a.v then 1 else 0
def Params.mixedSigns (m:Params):Nat:=m.solo+m.idle+m.both
theorem backAvoidsOpp {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) {s} (used:0<F.t s):v K f (!c) s=0:=by
  obtain ⟨p,pm⟩:=Finset.card_pos.mp used
  obtain ⟨pt,eq⟩:=Finset.mem_filter.mp pm
  have avoid:Disjoint (vertices K.A K.B (F.label p)) (fringe K f (!c)):=F.avoids p pt
  rw [eq] at avoid
  exact Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp avoid.symm)
theorem jointUse {K f c} {R:ProfileRoute K f c} (F:FreeRoute K f c R) {S:ProfileRoute K f (!c)} (H:FreeRoute K f (!c) S)
    (v1 v2:Bool):
    (deck F v1).total (fun a=>(a.mixedUse:Int))+(deck H v2).total (fun a=>(a.mixedFringe:Int))≤(mixed K f c).card:=by
  classical
  have localBound (s:OperandId 20):
      (if 0<F.t s then 1 else 0)+(if 0<v K f (!c) s then 1 else 0)≤1:=by
    by_cases h:0<F.t s
    · simp [h,backAvoidsOpp F h]
    · split_ifs <;> omega
  have pay:=Finset.sum_le_sum (s:=mixed K f c) (fun s _=>localBound s)
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Nat.mul_one] at pay
  rw [castMass,castMass,←Nat.cast_add];apply Int.ofNat_le.mpr
  simpa [Ledger.mass,deck,Atom.mixedUse,Atom.mixedFringe,point,mixed_swap K f c] using pay

def coupledCase (l r:Params):Prop:=
  ∀L R u v,Input l L → Input r R → L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r) →
    R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l) → Fits l u v L → Fits r v u R →
    L.total (fun s=>(s.mixedUse:Int))+R.total (fun s=>(s.mixedFringe:Int))≤l.mixedSigns →
    R.total (fun s=>(s.mixedUse:Int))+L.total (fun s=>(s.mixedFringe:Int))≤l.mixedSigns →False
theorem coupledSound {K f c S d r ltail rtail} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r)
    (l:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤ltail)
    (rh:excess (core K.A K.B (!c)) (core K.A K.B c) 2≤rtail)
    (no:coupledCase (paramsOf K f c false d r ltail) (paramsOf K f (!c) true r d rtail)):False:=by
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨S⟩:=getProfile K ho pref (!c)
  obtain ⟨F,fa⟩:=Aligned19.chooseAligned ho pref R
  obtain ⟨G,ga⟩:=Aligned19.chooseAligned ho pref S
  have mc:(paramsOf K f c false d r ltail).mixedSigns=(mixed K f c).card:=by
    simpa [Params.mixedSigns,paramsOf] using typeTotal K f c
  apply no (deck F false) (deck G true) (meter K f c) (meter K f (!c)) (physicalInput false ho pref tight F fa col row l)
    (physicalInput true ho pref tight G ga (by simpa only [Bool.not_not] using row) (by simpa only [Bool.not_not] using col)
      (by simpa only [Bool.not_not] using rh))
  · cases c <;> exact visibleCross (d:=r) (e:=rtail) true false ho pref G F col
  · exact visibleCross false true ho pref F G row
  · exact actualFits false F ho pref
  · simpa only [Bool.not_not] using actualFits (d:=r) (r:=d) (e:=rtail) true G ho pref
  · rw [mc];exact jointUse F G false true
  · rw [mc,←mixed_swap K f c];cases c <;> exact jointUse G F true false
theorem applyCoupledRow {K f c S a b} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (al:(core K.A K.B c).card=a) (bl:(core K.A K.B (!c)).card=b)
    (sh:(a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)) (edge:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (rows:List SignedRow)
    (no:∀w∈rows,coupledCase (leftModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor a b) w)
      (rightModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor b a) w)):
    actualRow K f c∉rows:=by
  intro yes
  have ap:(core K.A K.B c)⊆sameColor c:=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have bp:(core K.A K.B (!c))⊆sameColor (!c):=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have geo:=caps ap bp al bl edge (by tauto)
  have tail:=sizeTails ap bp al bl edge sh
  apply coupledSound ho pref tight geo.1 geo.2 tail.1 tail.2
  have eq:=no _ yes
  simpa only [paramsOf,actualRow,leftModel,rightModel,Bool.false_eq_true,ite_false,ite_true,Bool.not_not,al,bl,
    actualFlip K f c] using eq
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.applyCoupledRow
