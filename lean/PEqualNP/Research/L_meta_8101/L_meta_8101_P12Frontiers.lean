import PEqualNP.Research.L_meta_8101.L_meta_8101_P12Floors
import PEqualNP.Research.L_meta_8101.L_meta_8101_P11WindowFacts
namespace Cached8101.Cross.BlockBudget
open SixCore (core coreMem)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 1000000
theorem nextDegree (K : Candidate) (c) {b : Nat}
    (ha : (core K.A K.B c).card=9) (hb : (core K.A K.B (!c)).card=b) (pick : b=9 ∨ b=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=9+b-4) :
    (∀q∈core K.A K.B (!c),degree (core K.A K.B c) q≤4) ∧
    (∀q∈core K.A K.B c,degree (core K.A K.B (!c)) q≤4) := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c)
  have ap : A⊆sameColor c:=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have bp : B⊆sameColor (!c):=fun _ hm => mem_sameColor.mpr (coreMem.mp hm).1
  have t1 : ∀d : Fin 6,admissibleDegree 9 b (9+b-4) d.val=true → d.val≤4:=by rcases pick with rfl|rfl <;> decide
  have t2 : ∀d : Fin 6,admissibleDegree b 9 (9+b-4) d.val=true → d.val≤4:=by rcases pick with rfl|rfl <;> decide
  constructor
  · intro v vb; have deg:=selectedDegree ap bp vb; change admissibleDegree A.card B.card (edges A B) _=true at deg
    change A.card=9 at ha; change B.card=b at hb; change edges A B=_ at e
    rw [ha,hb,e] at deg; exact t1 ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ deg
  · intro v va; have deg:=selectedDegree bp (by simpa only [Bool.not_not] using ap) va
    change admissibleDegree B.card A.card (edges B A) _=true at deg
    change A.card=9 at ha; change B.card=b at hb; change edges A B=_ at e
    rw [hb,ha,symmetric B A,e] at deg; exact t2 ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ deg

def eightList9 : List Caps:= [⟨14,0,0,0⟩,⟨8,3,3,0⟩,⟨7,3,4,0⟩,⟨7,4,3,0⟩,⟨6,4,4,0⟩]
def eightList10 : List Caps:= [⟨15,0,0,0⟩,⟨14,0,0,1⟩,⟨14,0,1,0⟩,⟨14,1,0,0⟩,⟨13,1,1,0⟩,⟨12,1,2,0⟩,⟨12,2,1,0⟩,⟨11,2,2,0⟩,⟨10,2,3,0⟩,⟨10,3,2,0⟩,⟨9,3,3,0⟩,⟨8,3,3,1⟩,⟨8,3,4,0⟩,⟨7,3,4,1⟩,⟨7,3,5,0⟩,⟨8,4,3,0⟩,⟨7,4,4,0⟩,⟨6,4,5,0⟩,⟨5,4,6,0⟩,⟨4,4,7,0⟩]

def frontList (b:Nat):=if b=9 then eightList9 else eightList10
theorem frontierEight (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f) (c:Bool) {b}
    (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (a:(core K.A K.B c).card=9) (bb:(core K.A K.B (!c)).card=b) (pick:b=9 ∨ b=10)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=9+b-4) : actual K f c∈frontList b:=by
  obtain ⟨col,row⟩:=nextDegree K c a bb pick e
  obtain ⟨sz,lu,lv⟩:=shape K ho pref c col row
  rw [e] at sz; rw [bb,k] at lu; rw [a,k] at lv
  let D:=actual K f c
  change D.z+D.x+D.y+D.w=9+b-4 at sz; change D.y+D.w≤4*(b-8) at lu; change D.x+D.w≤4 at lv
  have front:=eightFloor K ho pref c k p q
  have back:=eightFloor K ho pref (!c) k q (by simpa only [Bool.not_not] using p)
  rw [actualFlip] at back
  have checked:∀(z:Fin (9+b-4+1)) (x:Fin 5) (y:Fin (4*(b-8)+1)),
      let w:=9+b-4-z.val-x.val-y.val
      let u:Caps:=⟨z,x,y,w⟩
      z.val+x.val+y.val≤9+b-4 → x.val+w≤4 → y.val+w≤4*(b-8) → ScoreFloor u → ScoreFloor u.flip → u∈frontList b:=by
    rcases pick with rfl|rfl <;> decide +kernel
  have pass:=checked ⟨D.z,by omega⟩ ⟨D.x,by omega⟩ ⟨D.y,by change D.y<4*(b-8)+1; omega⟩
  dsimp only at pass
  rw [show 9+b-4-D.z-D.x-D.y=D.w by omega] at pass
  exact pass (by omega) lv lu front back
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.frontierEight
