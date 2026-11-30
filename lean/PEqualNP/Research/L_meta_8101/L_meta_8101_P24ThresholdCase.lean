import PEqualNP.Research.L_meta_8101.L_meta_8101_P24SpillCase
import PEqualNP.Research.L_meta_8101.L_meta_8101_P24ThresholdLedger
namespace Cached8101.Cross.BlockBudget.Front21
open SixCore (core)
open ProfileRoute (v)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 2200000
def thresholdCase (l r:Params):Prop:=
  ∀L R u v,Input l L → Input r R → L.total (fun s=>s.owners)≤R.total (fun s=>s.visibleRoom r) →
    R.total (fun s=>s.owners)≤L.total (fun s=>s.visibleRoom l) → Fits l u v L → Fits r v u R →
    L.total (fun s=>(s.mixedUse:Int))+R.total (fun s=>(s.mixedFringe:Int))≤l.mixedSigns →
    R.total (fun s=>(s.mixedUse:Int))+L.total (fun s=>(s.mixedFringe:Int))≤l.mixedSigns → PrimaryFits l v L → PrimaryFits r u R → DiscountFits l L R → DiscountFits r R L → SpillFits l L → SpillFits r R → (∀d,0<d → ThresholdFits d l L) → (∀d,0<d → ThresholdFits d r R) → False
theorem thresholdOfSpill {l r} (h:spillCase l r):thresholdCase l r:=by
  intro L R u v li ri lr rl lf rf oc pc lp rp dl dr sl sr _ _
  exact h L R u v li ri lr rl lf rf oc pc lp rp dl dr sl sr
theorem thresholdSound {K f c S d r ltail rtail} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S)
    (col:∀u∈core K.A K.B (!c),degree (core K.A K.B c) u≤d)
    (row:∀u∈core K.A K.B c,degree (core K.A K.B (!c)) u≤r)
    (l:excess (core K.A K.B c) (core K.A K.B (!c)) 2≤ltail)
    (rh:excess (core K.A K.B (!c)) (core K.A K.B c) 2≤rtail)
    (no:thresholdCase (paramsOf K f c false d r ltail) (paramsOf K f (!c) true r d rtail)):False:=by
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
  · exact actualPrimaryFits false F
  · simpa only [Bool.not_not] using actualPrimaryFits (d:=r) (r:=d) (e:=rtail) true G
  · exact actualDiscountFits F G ho pref false true
  · cases c <;> exact actualDiscountFits G F ho pref true false
  · exact actualSpillFits F ho pref false
  · exact actualSpillFits G ho pref true
  · exact fun d hd=>actualThresholdFits F ho pref false d hd
  · exact fun d hd=>actualThresholdFits G ho pref true d hd
theorem applyThresholdRow {K f c S a b} (ho:∀u,Owns K.A K.B u (f u)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (al:(core K.A K.B c).card=a) (bl:(core K.A K.B (!c)).card=b)
    (sh:(a=9 ∧ b=10) ∨ (a=9 ∧ b=11) ∨ (a=10 ∧ b=10)) (edge:edges (core K.A K.B c) (core K.A K.B (!c))=16)
    (rows:List SignedRow)
    (no:∀w∈rows,thresholdCase (leftModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor a b) w)
      (rightModel a b (if b=11 then 3 else 4) (if a=9 ∧ b=10 then 5 else 4) (tailFor b a) w)):
    actualRow K f c∉rows:=by
  intro yes
  have ap:(core K.A K.B c)⊆sameColor c:=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have bp:(core K.A K.B (!c))⊆sameColor (!c):=fun _ h=>mem_sameColor.mpr (SixCore.coreMem.mp h).1
  have geo:=caps ap bp al bl edge (by tauto)
  have tail:=sizeTails ap bp al bl edge sh
  apply thresholdSound ho pref tight geo.1 geo.2 tail.1 tail.2
  have eq:=no _ yes
  simpa only [paramsOf,actualRow,leftModel,rightModel,Bool.false_eq_true,ite_false,ite_true,Bool.not_not,al,bl,
    actualFlip K f c] using eq
end Cached8101.Cross.BlockBudget.Front21
#print axioms Cached8101.Cross.BlockBudget.Front21.applyThresholdRow
