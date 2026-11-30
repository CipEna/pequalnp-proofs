import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SortedSquare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17FiveShore
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBank
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15TypeLimit
namespace Cached8101.Cross.BlockBudget.Cert17
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns paired mixed actual countTypes
set_option maxHeartbeats 1500000

theorem squareBoth (K:Candidate) {f S c} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=15):
    (pureSigns K f c).card=2 ∧ (pureSigns K f (!c)).card=2 ∧
    ((paired f).card=6 ∨ (paired f).card=7) ∧
    (countTypes K f c,actual K f c)∈squareRows (paired f).card:=by
  have sort (s) (a':(core K.A K.B s).card=9) (b':(core K.A K.B (!s)).card=9)
      (e':edges (core K.A K.B s) (core K.A K.B (!s))=15) :=
    sortedSquareRows K ho pref tight rfl rfl rfl rfl a' b' e'
  apply sort c a b e
  rcases le_total (pureSigns K f c).card (pureSigns K f (!c)).card with good|rev
  · exact good
  have b':(core K.A K.B (!(!c))).card=9:=by simpa only [Bool.not_not] using a
  have e':edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=15:=by
    rw [Bool.not_not,symmetric];exact e
  obtain ⟨q,p,_⟩:=sort (!c) b b' e' (by simpa only [Bool.not_not] using rev)
  simp only [Bool.not_not] at p
  omega

def bounds (k:Nat) (v:TypeCount×Caps):Prop:=
  occMode v.1.l v.1.b=k-6 ∧ occMode v.1.r v.1.b=k-6 ∧ v.2.z≤12 ∧
    v.2.y+v.2.w≤6 ∧ v.2.x+v.2.w≤6
instance (k) (v:TypeCount×Caps):Decidable (bounds k v):=by unfold bounds;infer_instance

theorem physicalBoth (K:Candidate) {f S c k} (ho:∀v,Owns K.A K.B v (f v))
    (pref:PrefersSingles K.A K.B f) (tight:Matching.TightSet K (paired f).card S)
    (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (hk:(paired f).card=k) (signs:k=6 ∨ k=7) (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2)
    (member:(countTypes K f c,actual K f c)∈squareRows k):
    Five17.SmallProfile SquareBank17.bound 9 k (9-k) 2 (k-6) (actual K f c) ∧
    Five17.SmallProfile SquareBank17.bound 9 k (9-k) 2 (k-6) (actual K f c).flip:=by
  have data:bounds k (countTypes K f c,actual K f c):=by
    rcases signs with rfl|rfl
    · exact (by decide +kernel : ∀v∈squareRows 6,bounds 6 v) _ member
    · exact (by decide +kernel : ∀v∈squareRows 7,bounds 7 v) _ member
  obtain ⟨ml,mr,z,oy,ox⟩:=data
  have lim:=modeBounds K ho pref tight c
  change Allowed K f c (occMode (countTypes K f c).l (countTypes K f c).b) ∧
      Allowed K f (!c) (occMode (countTypes K f c).r (countTypes K f c).b) at lim
  rw [ml,mr] at lim
  have cardinal:=partsCount K ho c
  have small:(mixed K f c).card≤1:=by omega
  have applyTo (s:Bool) (aa:(core K.A K.B s).card=9) (bb:(core K.A K.B (!s)).card=9)
      (pp:(pureSigns K f s).card=2) (mm:(mixed K f s).card≤1) (good:Allowed K f s (k-6))
      (zc:(actual K f s).z≤12) (oc:(actual K f s).y+(actual K f s).w≤6):
      Five17.SmallProfile SquareBank17.bound 9 k (9-k) 2 (k-6) (actual K f s):=by
    have bank:BankOK SquareBank17.bound (core K.A K.B s).card 7 5 3 12 6:=by rw [aa];exact SquareBank17.checked
    have res:=Five17.finiteShore K ho pref s bank (fun v _=>maxDegree _ v) (fun v _=>maxDegree _ v)
      good (by omega) (by omega) zc oc pp.le mm
    simpa only [aa,hk,bb,pp] using res
  refine ⟨applyTo c a b p small lim.1 z oy,?_⟩
  rw [←actualFlip]
  apply applyTo (!c) b (by simpa only [Bool.not_not] using a) q (by rwa [mixed_swap]) lim.2
  · rw [actualFlip];exact z
  · rw [actualFlip];exact ox
end Cached8101.Cross.BlockBudget.Cert17
#print axioms Cached8101.Cross.BlockBudget.Cert17.physicalBoth
