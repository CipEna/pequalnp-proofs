import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TagCharge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P14FirmFrontier
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open PrimaryHist
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 900000
def Base8 (u v z x:Nat):Prop:=if v=1 then 14≤z ∨ (12≤z ∧ u≤x) else 8≤z
instance (u v z x):Decidable (Base8 u v z x):=by unfold Base8;split <;> infer_instance

theorem eighthist {u v z x} (sz:v=1 ∨ v=2) (ok:PrimaryWindow 8 3 v u z x):Base8 u v z x:=by
  obtain ⟨g,gm,e,em,count,cost,fr⟩:=ok
  rcases sz with rfl|rfl
  · have t:∀g∈all 3,∀e∈all 1,g.mass+e.mass=8 →
        14≤g.energy+e.energy+g.low*e.mass ∨ (12≤g.energy+e.energy+g.low*e.mass ∧ 1≤g.low):=by decide +kernel
    change 14≤z ∨ (12≤z ∧ u≤x)
    rcases t g gm e em count with a|⟨a,b⟩
    · exact Or.inl (a.trans cost)
    · exact Or.inr ⟨a.trans cost,(by simpa only [Nat.one_mul] using (Nat.mul_le_mul_right u b).trans fr)⟩
  · have t:∀g∈all 3,∀e∈all 2,g.mass+e.mass=8 → 8≤g.energy+e.energy+g.low*e.mass:=by decide +kernel
    exact (t g gm e em count).trans cost

def Next8 (u v:Nat) (D:Caps):Prop:=
  Base8 u v D.z D.x ∧ demandBound u 8 3 D ∧ allTagRule u 8 3 D ∧ ScoreFloor D
instance (u v D):Decidable (Next8 u v D):=by unfold Next8;infer_instance

theorem fromEight (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) {a b} (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (ac:(core K.A K.B c).card=a) (bc:(core K.A K.B (!c)).card=b) (sz:b-8=1 ∨ b-8=2):
    Next8 (a-8) (b-8) (actual K f c):=by
  have m:(mixed K f c).card=0:=by have h:=partsCount K ho c;omega
  have size:(fringe K f c).card=a-8:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref c),taggedCount ho,ac,k]
  have prim:=actualPrimaryWindow K ho pref c;dsimp only at prim
  rw [k,ac,bc,m,p,Nat.zero_add] at prim
  have dem:=fringeDemand K ho pref c m
  dsimp only at dem;rw [size,k,p] at dem
  refine ⟨eighthist sz prim,dem,?_,eightFloor K ho pref c k p q⟩
  intro few;have tight:=allTagDemand K ho pref c m few
  dsimp only at tight; rwa [size,k,p] at tight

theorem edgeProduct (A B:Finset V):edges A B≤A.card*B.card:=by
  have h:=Finset.sum_le_sum (s:=B) (fun p _ =>Finset.card_le_card (Finset.filter_subset (fun q=>q∈near p) A))
  simp only [Finset.sum_const,smul_eq_mul] at h
  change edges A B≤B.card*A.card at h
  simpa only [Nat.mul_comm] using h

theorem eightCriteria (K:Candidate) {f} (ho:∀v,Owns K.A K.B v (f v)) (pref:PrefersSingles K.A K.B f)
    (c:Bool) {b} (k:(paired f).card=8) (p:(pureSigns K f c).card=3) (q:(pureSigns K f (!c)).card=3)
    (ac:(core K.A K.B c).card=9) (bc:(core K.A K.B (!c)).card=b) (sz:b=9 ∨ b=10):
    let D:=actual K f c
    Next8 1 (b-8) D ∧ Next8 (b-8) 1 D.flip ∧ D.w≤b-8 ∧
      D.z+D.x+D.y+D.w=edges (core K.A K.B c) (core K.A K.B (!c)):=by
  have a:=fromEight K ho pref c k p q ac bc (by omega)
  have rev:=fromEight K ho pref (!c) k q (by simpa only [Bool.not_not] using p) bc (by simpa only [Bool.not_not] using ac) (by decide)
  rw [actualFlip] at rev
  have w:=edgeProduct (fringe K f c) (fringe K f (!c))
  have size (d):(fringe K f d).card=(core K.A K.B d).card-8:=by unfold fringe;rw [Finset.card_sdiff_of_subset (taggedInCore ho pref d),taggedCount ho,k]
  rw [size,size,ac,bc] at w
  rw [show 9-8=1 by decide,Nat.one_mul] at w
  have ⟨tot,_,_⟩:=shape K ho pref c (fun _ _=>maxDegree _ _) (fun _ _=>maxDegree _ _)
  exact ⟨a,rev,w,tot⟩
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.eightCriteria

