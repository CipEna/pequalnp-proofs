import PEqualNP.Research.L_meta_8101.L_meta_8101_P10TwoLabelSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10CertSIXLIMITED
namespace Cached8101.Cross
open SixCore (core taggedInCore)
open LinearBudget
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 800000
theorem sixSquareImpossible (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c)
    (k : (paired f).card=6) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9)
    (p : (pureSigns K f c).card=2) (q : (pureSigns K f (!c)).card=2) (m : (mixed K f c).card=0)
    (col : ∀v∈core K.A K.B (!c),degree (core K.A K.B c) v≤4)
    (row : ∀v∈core K.A K.B c,degree (core K.A K.B (!c)) v≤4)
    (e : edges (core K.A K.B c) (core K.A K.B (!c))=12) : False := by
  let A:=core K.A K.B c; let B:=core K.A K.B (!c); let T:=tagged f c; let M:=tagged f (!c)
  let U:=A \ T; let Vv:=B \ M
  have ta : T⊆A:=taggedInCore ho pref c
  have mb : M⊆B:=taggedInCore ho pref (!c)
  have tc : T.card=6:=(taggedCount ho c).trans k
  have mc : M.card=6:=(taggedCount ho (!c)).trans k
  have uc : U.card=3:=by change (A \ T).card=3; rw [Finset.card_sdiff_of_subset ta,tc]; change (core K.A K.B c).card-6=3; omega
  have vc : Vv.card=3:=by change (B \ M).card=3; rw [Finset.card_sdiff_of_subset mb,mc]; change (core K.A K.B (!c)).card-6=3; omega
  have few (s) (pr : (pureSigns K f s).card=2) (mi : (mixed K f s).card=0) : (liveLabels K f s).card≤2:=by
    have part:=Finset.card_sdiff_add_card_eq_card (pureSubsetFree (K:=K) (f:=f) (c:=s))
    change (mixed K f s).card+(pureSigns K f s).card=(freeFor K f s).card at part
    exact (Finset.card_le_card (Finset.filter_subset _ _ : liveLabels K f s⊆freeFor K f s)).trans (by omega)
  obtain ⟨D⟩:=actualPalette (n:=2) (by decide) K ho pref c (few c p m)
  obtain ⟨F⟩:=actualPalette (n:=2) (by decide) K ho pref (!c) (few (!c) q (by rwa [mixed_swap]))
  simp only [Bool.not_not] at F
  have l:=twoScores D row col; have r:=twoScores F col row
  change TwoScores 4 4 T.card U.card (edges T M) (edges T Vv) (edges U M) (edges U Vv) at l
  change TwoScores 4 4 M.card Vv.card (edges M T) (edges M U) (edges Vv T) (edges Vv U) at r
  rw [tc,uc] at l
  rw [mc,vc,symmetric M T,symmetric M U,symmetric Vv T,symmetric Vv U] at r
  have i : edges U M+edges T M=edges A M:=splitShore ta M
  have j : edges U Vv+edges T Vv=edges A Vv:=splitShore ta Vv
  have t : edges A Vv+edges A M=edges A B:=Finset.sum_sdiff mb
  change edges A B=12 at e
  have bound : edges T M≤4:=by
    by_cases side : edges T Vv≤edges U M
    · exact sixCheapTags l (by omega) side
    · exact sixCheapTags r (by omega) (by omega)
  exact reject K ho pref tight c SIXLIMITED.checked k a b p q m col row (Nat.zero_le _) bound e.le
end Cached8101.Cross
#print axioms Cached8101.Cross.sixSquareImpossible

