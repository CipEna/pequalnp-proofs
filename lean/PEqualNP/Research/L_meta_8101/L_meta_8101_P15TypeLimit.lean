import PEqualNP.Research.L_meta_8101.L_meta_8101_P15StateCuts
namespace Cached8101.Cross.BlockBudget
open ProfileRoute (h)
attribute [local irreducible] near vertices pureSigns
set_option maxHeartbeats 900000
def occMode (solo pair:Nat):Nat:=if solo=0 then if pair=0 then 0 else 1 else 5
theorem fromMode {x y o l b:Nat} (left:0<x → y=0 → 0<l) (pair:0<x → 0<y → 0<b)
    (five:o≤5) (both:0<y → o≤1):mixLimit (occMode l b) x o:=by
  unfold mixLimit occMode
  by_cases a:l=0 <;> by_cases q:b=0 <;> simp only [a,q,ite_true,ite_false] <;> omega
theorem modeBounds (K:Candidate) {f S} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (tight:Matching.TightSet K (paired f).card S) (c:Bool):
    let t:=countTypes K f c
    Allowed K f c (occMode t.l t.b) ∧ Allowed K f (!c) (occMode t.r t.b):=by
  classical
  let M:=mixed K f c;let x:=h K f c;let y:=h K f (!c)
  let t:=countTypes K f c
  have floor (s) (sm:s∈M):
      leftTag (x s) (y s)≤t.l ∧ rightTag (x s) (y s)≤t.r ∧ pairTag (x s) (y s)≤t.b:=
    ⟨Finset.single_le_sum (f:=fun i=>leftTag (x i) (y i)) (fun _ _=>Nat.zero_le _) sm,Finset.single_le_sum (f:=fun i=>rightTag (x i) (y i)) (fun _ _=>Nat.zero_le _) sm,
     Finset.single_le_sum (f:=fun i=>pairTag (x i) (y i)) (fun _ _=>Nat.zero_le _) sm⟩
  constructor
  · intro s sm
    have ⟨l,_,b⟩:=floor s sm
    apply fromMode (y:=y s) _ _ (mixedFive K sm) (mixedOtherCap K ho pref tight sm)
    · intro _ nil;change 0<t.l;simp only [leftTag,nil,ite_true] at l;omega
    · intro px py;change 0<x s at px;change 0<y s at py;change 0<t.b;simp only [pairTag,ite_eq_right (Nat.ne_of_gt py),ite_eq_right (Nat.ne_of_gt px)] at b;omega
  · intro s sm
    have im:s∈M:=by rwa [mixed_swap] at sm
    have ⟨_,r,b⟩:=floor s im
    apply fromMode (y:=x s) _ _ (mixedFive K sm) (by simpa only [Bool.not_not] using mixedOtherCap K ho pref tight sm)
    · intro py nil;change 0<y s at py;change x s=0 at nil;change 0<t.r;simp only [rightTag,ite_eq_right (Nat.ne_of_gt py),nil,ite_true] at r;omega
    · intro py px;change 0<y s at py;change 0<x s at px;change 0<t.b;simp only [pairTag,ite_eq_right (Nat.ne_of_gt py),ite_eq_right (Nat.ne_of_gt px)] at b;omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.modeBounds
