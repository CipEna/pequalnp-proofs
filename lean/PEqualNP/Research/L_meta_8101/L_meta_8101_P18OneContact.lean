import PEqualNP.Research.L_meta_8101.L_meta_8101_P18OneRows
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SeparatedCost
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
open ProfileRoute (h v)
attribute [local irreducible] core near vertices pureSigns SquareBank17.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1400000
theorem tagFloor {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (R:ProfileRoute K f c) (k:(paired f).card=6) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅):4≤(actual K f c).z:=by
  let X:=unpairedCoreSigns K f c;let N:=R.n;let H:=h K f c
  have xc:X.card≤3:=(show X.card≤(fringe K f (!c)).card from Finset.card_image_le).trans (by rw [fringeCount ho pref,b,k])
  have cap:=threeOwnerEnergy ho pref R xc
  have total:=R.toPacking.groupSum;have cost:=R.totalCharges.1
  have sumAll (g:OperandId 20→Nat):(∑s∈labelsAll K f c,g s)=g i+g j+∑s∈X,g s:=by
    rw [sumParts K f c,pair,nil,Finset.sum_pair ij,Finset.sum_empty,Nat.add_zero]
  rw [sumAll,taggedCount ho,k] at total;rw [sumAll] at cost
  change N i+N j+(∑s∈X,N s)=6 at total
  change 2*(∑s∈X,N s)≤(∑s∈X,en (N s) (H s))+6 at cap
  change en (N i) (H i)+en (N j) (H j)+(∑s∈X,en (N s) (H s))≤(actual K f c).z at cost
  have per (s):2*N s≤en (N s) (H s)+2:=by
    obtain ⟨nh,hi,_⟩:=R.holdBounds ho pref (fun p _=>maxDegree _ p) s
    change N s≤H s at nh;change N s≤3 at hi
    rcases (show N s=0 ∨ N s=1 ∨ N s=2 ∨ N s=3 by omega) with eq|eq|eq|eq <;>
      rw [eq] at nh ⊢ <;> unfold en <;> omega
  have enH (s) (p:1≤N s):H s-1≤en (N s) (H s):=by
    change H s-1≤N s*(H s-1);simpa only [Nat.one_mul] using Nat.mul_le_mul_right (H s-1) p
  by_cases i0:N i=0
  · have jcap:=per j;omega
  by_cases j0:N j=0
  · have icap:=per i;omega
  have pure:=(pureNeeds K ho pref c).1
  rw [taggedCount ho,k,pair,Finset.sum_pair ij] at pure;change 6≤H i+H j at pure
  have li:=enH i (by omega);have lj:=enH j (by omega);omega

theorem listedAtOne (D:Caps) (z:4≤D.z) (small:3≤D.y) (sorted:D.y≤D.x) (w:D.w=1) (total:D.z+D.x+D.y+D.w=16):
    D∈oneRows ∨ D=contactD:=by
  obtain ⟨zz,x,y,ww⟩:=D
  change 4≤zz at z;change 3≤y at small;change y≤x at sorted;change ww=1 at w;change zz+x+y+ww=16 at total
  subst ww
  have test:∀x y:Fin 12,3≤y.val → y.val≤x.val → x.val+y.val≤11 →
    (⟨15-x.val-y.val,x.val,y.val,1⟩:Caps)∈oneRows ∨ (⟨15-x.val-y.val,x.val,y.val,1⟩:Caps)=contactD:=by decide +kernel
  rw [show zz=15-x-y by omega];exact test ⟨x,by omega⟩ ⟨y,by omega⟩ small sorted (show x+y≤11 by omega)

theorem sortedOne {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2)
    (low:3≤(actual K f c).y) (ord:(actual K f c).y≤(actual K f c).x)
    (w:(actual K f c).w=1) (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):False:=by
  classical
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp lc
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  have floor:=tagFloor ho pref R k b ij pair nil
  let D:=actual K f c
  have mass:D.z+D.x+D.y+D.w=16:=((shape K ho pref c (fun p _=>maxDegree _ p) (fun p _=>maxDegree _ p)).1).trans e
  rcases listedAtOne D floor low ord w mass with listed|eq
  · have bank:BankOK SquareBank17.bound (core K.A K.B c).card 7 5 3 12 6:=by rw [a];exact SquareBank17.checked
    change 3≤D.y at low;change D.y≤D.x at ord;change D.w=1 at w;change 4≤D.z at floor
    have data:=Five17.namedBareShore K ho pref c bank (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
      (emptyMode K (Finset.card_eq_zero.mpr nil)) (by rw [k];decide) (by rw [b,k] <;> decide)
      (show D.z≤12 by omega) (show D.y+D.w≤6 by omega) ij pair nil R F
    dsimp only at data;rw [a,b,k] at data
    exact forbiddenRows listed data.1 data.2.1 data.2.2.1 data.2.2.2
  · exact contactClosed ho pref k a b lc rc eq

theorem atLeastTwoContacts {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):2≤(actual K f c).w:=by
  classical
  let D:=actual K f c
  have noZero:D.w≠0:=fun zero=>Nat.not_le_of_gt (show 16<18 by decide) (e ▸ (separatedEighteen ho pref k a b lc rc zero).2.2.2)
  by_contra! few
  have one:D.w=1:=by change D.w<2 at few;omega
  have pos (s) (a':(core K.A K.B s).card=9) (b':(core K.A K.B (!s)).card=9) (ll:(pureSigns K f s).card=2)
      (rr:(pureSigns K f (!s)).card=2) (ee:edges (core K.A K.B s) (core K.A K.B (!s))=16):3≤(actual K f s).y:=by
    by_contra! sm;have bad:=(narrowSeventeen ho pref k a'.ge b'.ge ll rr (by omega)).2.2.2;omega
  by_cases sorted:D.y≤D.x
  · exact sortedOne ho pref k a b lc rc (pos c a b lc rc e) sorted one e
  · have aa:(core K.A K.B (!(!c))).card=9:=by simpa only [Bool.not_not] using a
    have rr:(pureSigns K f (!(!c))).card=2:=by simpa only [Bool.not_not] using lc
    have ee:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=16:=by rw [Bool.not_not,symmetric];exact e
    apply sortedOne ho pref k b aa rc rr (pos (!c) b aa rc rr ee) _ _ ee
    · rw [actualFlip];change D.x≤D.y;omega
    · rw [actualFlip];exact one
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.atLeastTwoContacts
