import PEqualNP.Research.L_meta_8101.L_meta_8101_P10RectangleCapacity
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10TwoCrowns
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 950000

theorem squareUniqueDemand (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    (full : ∀d,core K.A K.B d=tagged f d) (one : ∀d,(pureSigns K f d).card=1) (c) :
    let k:=(paired f).card; let z:=edges (core K.A K.B c) (core K.A K.B (!c))
    8*(k*k-k)≤8*z+(mixed K f c).card*max (8*k) (k*k+4) := by
  classical
  let k:=(paired f).card
  let z:=edges (core K.A K.B c) (core K.A K.B (!c))
  let M:=mixed K f c
  have cv (d) : (core K.A K.B d).card=k:=by rw [full,taggedCount ho]
  have once (d) : k*k-k≤edges (core K.A K.B d) (core K.A K.B (!d))+∑s∈mixed K f d,pencilCost K f d s:=by
    have h:=pencilRectangleDemand K ho pref d
    have empty : unpairedCoreSigns K f d=∅:=by unfold unpairedCoreSigns; rw [full,Finset.sdiff_self,Finset.image_empty]
    rw [pureBlockedUnique K ho d (one d) (full d),Finset.offDiag_card,taggedCount ho,empty,Finset.union_empty,←full] at h
    exact h
  have L:=once c; have R:=once (!c)
  rw [Bool.not_not,symmetric (core K.A K.B (!c)) (core K.A K.B c),mixed_swap] at R
  change k*k-k≤z+∑s∈M,pencilCost K f c s at L
  change k*k-k≤z+∑s∈M,pencilCost K f (!c) s at R
  have per (s) (_ : s∈M) : 4*(pencilCost K f c s+pencilCost K f (!c) s)≤max (8*k) (k*k+4):=by
    have h:=twoShoreRectangle K ho pref c s; dsimp only at h
    rw [cv,cv,max_self,show 4*(k+k)=8*k by omega] at h; exact h
  have total:=Finset.sum_le_sum per
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at total
  change 8*(k*k-k)≤8*z+M.card*max (8*k) (k*k+4); omega

theorem squareNineTwelveClosed (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) (c)
    (k : (paired f).card=9) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=12) : False := by
  obtain ⟨p,q,m⟩:=squareNineRemaining K ho pref c k a b e
  have all (s) : (core K.A K.B s).card=(paired f).card := by
    by_cases eq : s=c
    · exact eq ▸ a.trans k.symm
    · exact (boolOpposite (Ne.symm eq)) ▸ b.trans k.symm
  have full (s) : core K.A K.B s=tagged f s:=(Finset.eq_of_subset_of_card_le (taggedInCore ho pref s) (by rw [all,taggedCount ho])).symm
  have one (s) : (pureSigns K f s).card=1:=by
    by_cases eq : s=c
    · exact eq ▸ p
    · exact (boolOpposite (Ne.symm eq)) ▸ q
  have h:=squareUniqueDemand K ho pref full one c
  dsimp only at h; rw [k,e,m] at h
  exact (by decide : ¬8*(9*9-9)≤8*12+5*max (8*9) (9*9+4)) h

end Cached8101.Cross
#print axioms Cached8101.Cross.squareUniqueDemand
#print axioms Cached8101.Cross.squareNineTwelveClosed
