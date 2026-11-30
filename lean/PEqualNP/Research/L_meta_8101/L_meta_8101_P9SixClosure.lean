import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Asymmetric
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9FullPalette
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9LabelOccupancy
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 900000
theorem sixAtThirteenImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13) (k : (paired f).card=6) : False := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let T:=tagged f c
  let M:=tagged f (!c)
  let U:=A \ T
  let V':=B \ M
  have ta : T⊆A:=taggedInCore ho pref c
  have mb : M⊆B:=taggedInCore ho pref (!c)
  have tc : T.card=6:=(taggedCount ho _).trans k
  have mc : M.card=6:=(taggedCount ho _).trans k
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have col:=(thirteenProfile ap bp a b e).inside
  have row (x) (xm : x∈A) : degree B x≤3 := by
    have h:=selectedDegree bp (by simpa only [Bool.not_not] using ap) xm
    rw [symmetric B A,e,b,a] at h
    exact (by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ h
  have labs:=thirteenLabels K ho pref a b e
  have pure:=sixThirteenPure K ho pref a b e k
  have oc:=occupiedOrSpare K ho pref (!c)
  simp only [Bool.not_not] at oc
  have us:=(unpairedSize K ho pref (!c)); simp only [Bool.not_not] at us
  have z : 4≤edges T M := by
    rw [symmetric M T] at oc
    rcases oc with h|h <;> omega
  obtain ⟨D⟩:=actualPalette (n:=2) (by decide) K ho pref c (by omega)
  obtain ⟨F⟩:=actualPalette (n:=2) (by decide) K ho pref (!c) (by omega)
  simp only [Bool.not_not] at F
  have l:=twoScores D row col
  have r:=twoScores F col row
  have uc : U.card=3:=by have u:=Finset.card_sdiff_add_card_eq_card ta; change A.card=9 at a; change U.card+T.card=A.card at u; omega
  have vc : V'.card=4:=by have v:=Finset.card_sdiff_add_card_eq_card mb; change B.card=10 at b; change V'.card+M.card=B.card at v; omega
  change TwoScores 3 2 T.card U.card (edges T M) (edges T V') (edges U M) (edges U V') at l
  change TwoScores 2 3 M.card V'.card (edges M T) (edges M U) (edges V' T) (edges V' U) at r
  rw [tc,uc] at l
  rw [mc,vc,symmetric M T,symmetric M U,symmetric V' T,symmetric V' U] at r
  have s₀ := splitShore ta M
  have s₁ := splitShore ta V'
  have s₂ : edges A V'+edges A M=edges A B:=Finset.sum_sdiff mb
  have s₃ : edges U V'+edges U M=edges U B:=Finset.sum_sdiff mb
  have cx:=twoPerCol (A:=A) (Z:=V') (fun y ym => col y (Finset.mem_sdiff.mp ym).1)
  have cy:=Finset.sum_le_sum (s:=U) (fun x xm => row x (Finset.mem_sdiff.mp xm).1)
  rw [Finset.sum_const,smul_eq_mul,uc] at cy
  change edges B U≤9 at cy; rw [symmetric B U] at cy
  rw [vc] at cx
  change edges U M+edges T M=edges A M at s₀
  change edges U V'+edges T V'=edges A V' at s₁
  change edges A B=13 at e
  have lx:=(imbalance l (by omega) z (Or.inl ⟨rfl,rfl,rfl,by omega,by omega⟩)).1 rfl
  have rx:=(imbalance r (by omega) z (Or.inr ⟨rfl,rfl,rfl,by omega,by omega⟩)).2 rfl
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.sixAtThirteenImpossible
