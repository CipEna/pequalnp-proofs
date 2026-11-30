import PEqualNP.Research.L_meta_8101.L_meta_8101_P9Allocation
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9FullPalette
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9LabelOccupancy
import PEqualNP.Research.L_meta_8101.L_meta_8101_P9JointScores
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open ScoreTable
attribute [local irreducible] core near vertices pureSigns unusedSigns
set_option maxHeartbeats 1250000
private theorem roomBound (K : Candidate) {f : V→OperandId 20} (ho : ∀v,Owns K.A K.B v (f v)) (c : Bool)
    (short : (liveLabels K f c).card+4≤(paired f).card)
    (one : (pureSigns K f (!c)).card=1 → (liveLabels K f c).card+5≤(paired f).card) :
    (liveLabels K f c).card≤room (paired f).card (pureSigns K f (!c)).card := by
  have l : (liveLabels K f c).card≤(freeFor K f c).card:=Finset.card_le_card (Finset.filter_subset _ _)
  have h:=freePartition K f c
  have holes : (unusedSigns f).card+2=(paired f).card := by unfold unusedSigns; exact sharedUnusedCount ho
  unfold room; apply le_min (by omega)
  split <;> omega
private theorem rangeColors {k} (kk : k=7 ∨ k=8) (p : Nat) : colors k p=2 ∨ colors k p=3 ∨ colors k p=4 := by
  unfold colors room; split <;> omega
theorem actualShape (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c k}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=10)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=13)
    (hk : (paired f).card=k) (kk : k=7 ∨ k=8)
    (QA : Table k 3 2 (9-k)) (QB : Table k 2 3 (10-k))
    (cert : ∀p q,0<p → 0<q → p+q≤k-2 → joint k p q (QA.get (colors k q)) (QB.get (colors k p))=true) :
    shape k (pureSigns K f c).card (pureSigns K f (!c)).card (edges (tagged f c) (tagged f (!c))) := by
  let A:=core K.A K.B c
  let B:=core K.A K.B (!c)
  let T:=tagged f c
  let M:=tagged f (!c)
  let U:=A \ T
  let V':=B \ M
  let p:=(pureSigns K f c).card
  let q:=(pureSigns K f (!c)).card
  have ta : T⊆A:=taggedInCore ho pref c
  have mb : M⊆B:=taggedInCore ho pref (!c)
  have tc : T.card=k:=(taggedCount ho _).trans hk
  have mc : M.card=k:=(taggedCount ho _).trans hk
  have ap : A⊆sameColor c:=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor (!c):=fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have col:=(thirteenProfile ap bp a b e).inside
  have row (x) (xm : x∈A) : degree B x≤3 := by
    have h:=selectedDegree bp (by simpa only [Bool.not_not] using ap) xm
    rw [symmetric B A,e,b,a] at h
    exact (by decide : ∀i : Fin 6,admissibleDegree 10 9 13 i.val=true → i.val≤3)
      ⟨_,Nat.lt_succ_of_le (maxDegree _ _)⟩ h
  have labs:=thirteenLabels K ho pref a b e
  have l : (liveLabels K f c).card≤room k q:=by
    rw [←hk]; exact roomBound K ho c labs.1 (thirteenOtherUnique K ho pref a b e)
  have r : (liveLabels K f (!c)).card≤room k p:=by
    rw [←hk]; simpa only [Bool.not_not] using roomBound K ho (!c) labs.2.1 (by simpa only [Bool.not_not] using labs.2.2)
  have pos (s) : 0<(pureSigns K f s).card := by
    obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f s).card by rw [taggedCount ho,hk]; omega)
    obtain ⟨j,jm,_⟩:=corePureSign K ho (taggedInCore ho pref s xt)
    exact Finset.card_pos.mpr ⟨j,jm⟩
  have hsum:=partsCount K ho c
  change p+q+_+2=(paired f).card at hsum
  have hcert:=cert p q (pos _) (pos _) (by omega)
  obtain ⟨D⟩:=actualPalette (n:=colors k q) (show 0<max 2 (room k q) by omega) K ho pref c (l.trans (le_max_right _ _))
  obtain ⟨F⟩:=actualPalette (n:=colors k p) (show 0<max 2 (room k p) by omega) K ho pref (!c) (r.trans (le_max_right _ _))
  simp only [Bool.not_not] at F
  have uc : U.card=9-k:=by change A.card=9 at a; rw [Finset.card_sdiff_of_subset ta,tc,a]
  have vc : V'.card=10-k:=by change B.card=10 at b; rw [Finset.card_sdiff_of_subset mb,mc,b]
  have incl : edges A M≤13:=(edgesMono (Finset.Subset.refl _) mb).trans e.le
  have rev : edges B T≤13:=(edgesMono (Finset.Subset.refl _) ta).trans ((symmetric B A).trans e).le
  obtain ⟨v,vm,hv⟩:=paletteReceipt D QA (rangeColors kk _) tc uc incl row col
  obtain ⟨w,wm,hw⟩:=paletteReceipt F QB (rangeColors kk _) mc vc rev col row
  change Receipt v k (9-k) (edges T M) (edges T V') (edges U M) (edges U V') at hv
  change Receipt w k (10-k) (edges M T) (edges M U) (edges V' T) (edges V' U) at hw
  rw [symmetric M T,symmetric M U,symmetric V' T,symmetric V' U] at hw
  have s₀ := splitShore ta M
  have s₁ := splitShore ta V'
  have s₂ : edges A V'+edges A M=edges A B:=Finset.sum_sdiff mb
  have s₃ : edges U V'+edges U M=edges U B:=Finset.sum_sdiff mb
  have cx:=twoPerCol (A:=A) (Z:=V') (fun y ym => col y (Finset.mem_sdiff.mp ym).1)
  have cy:=Finset.sum_le_sum (s:=U) (fun x xm => row x (Finset.mem_sdiff.mp xm).1)
  rw [Finset.sum_const,smul_eq_mul,uc] at cy
  change edges B U≤(9-k)*3 at cy; rw [symmetric B U] at cy
  rw [vc] at cx
  change edges U M+edges T M=edges A M at s₀
  change edges U V'+edges T V'=edges A V' at s₁
  change edges A B=13 at e
  have ol:=occupiedOrSpare K ho pref c
  have orr:=occupiedOrSpare K ho pref (!c)
  simp only [unpairedVertices,Bool.not_not] at orr
  change _≤edges T M+p ∨ _≤edges T M+2*((liveLabels K f c).card+V'.card) at ol
  change _≤edges M T+q ∨ _≤edges M T+2*((liveLabels K f (!c)).card+U.card) at orr
  rw [hk,vc] at ol
  rw [hk,uc,symmetric M T] at orr
  exact @sound k p q (edges T M) (edges T V') (edges U M) (edges U V') _ _ v w hcert vm wm hv.tags hw.tags hv.cleanTags hw.cleanTags hv.cleanOthers hw.cleanOthers
    hv.tagCost hw.tagCost hv.otherCost hw.otherCost (by omega) (by omega) (by omega) (by omega) (by omega)
end Cached8101.Cross
#print axioms Cached8101.Cross.actualShape

