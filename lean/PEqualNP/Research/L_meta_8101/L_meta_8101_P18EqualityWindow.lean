import PEqualNP.Research.L_meta_8101.L_meta_8101_P18OneContact
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18LowRows
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
attribute [local irreducible] core near vertices pureSigns LowBank18.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1800000

theorem listedLow (D:Caps) (floor:4≤D.z) (cap:D.z≤5) (lower:3≤D.y) (sorted:D.y≤D.x)
    (ww:2≤D.w) (total:D.z+D.x+D.y+D.w=16):D∈lowRows:=by
  obtain ⟨z,x,y,w⟩:=D
  change 4≤z at floor;change z≤5 at cap;change 3≤y at lower
  change y≤x at sorted;change 2≤w at ww;change z+x+y+w=16 at total
  have test:∀z:Fin 6,∀x y:Fin 8,4≤z.val → 3≤y.val → y.val≤x.val → z.val+x.val+y.val+2≤16 →
      (⟨z.val,x.val,y.val,16-z.val-x.val-y.val⟩:Caps)∈lowRows:=by decide +kernel
  rw [show w=16-z-x-y by omega]
  exact test ⟨z,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ floor lower sorted (show z+x+y+2≤16 by omega)

theorem sortedLow {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2)
    (low:3≤(actual K f c).y) (ord:(actual K f c).y≤(actual K f c).x)
    (w:2≤(actual K f c).w) (lim:(actual K f c).z≤5) (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):False:=by
  classical
  have cnt:=partsCount K ho c
  have nil:mixed K f c=∅:=Finset.card_eq_zero.mp (by omega)
  obtain ⟨i,j,ij,pair⟩:=Finset.card_eq_two.mp lc
  obtain ⟨R⟩:=getProfile K ho pref c;obtain ⟨F⟩:=blockedFreeRoute K ho pref R
  have floor:=tagFloor ho pref R k b ij pair nil
  let D:=actual K f c
  have mass:D.z+D.x+D.y+D.w=16:=((shape K ho pref c (fun p _=>maxDegree _ p) (fun p _=>maxDegree _ p)).1).trans e
  have listed:=listedLow D floor lim low ord w mass
  have bank:BankOK LowBank18.bound (core K.A K.B c).card 6 5 3 5 9:=by rw [a];exact LowBank18.checked
  change 3≤D.y at low;change D.y≤D.x at ord;change 4≤D.z at floor
  have data:=Five17.namedBareShore K ho pref c bank (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
    (emptyMode K (Finset.card_eq_zero.mpr nil)) (by rw [k]) (by rw [b,k] <;> decide)
    lim (show D.y+D.w≤9 by omega) ij pair nil R F
  dsimp only at data;rw [a,b,k] at data
  exact forbiddenLow listed data.1 data.2.1 data.2.2.1 data.2.2.2

def nextShapes:List Caps:=[⟨8,3,3,2⟩,⟨7,3,3,3⟩,⟨7,3,4,2⟩,⟨7,4,3,2⟩,⟨6,3,3,4⟩,
    ⟨6,3,4,3⟩,⟨6,4,3,3⟩,⟨6,3,5,2⟩,⟨6,5,3,2⟩,⟨6,4,4,2⟩]

theorem sixteenList (D:Caps) (tag:6≤D.z) (left:3≤D.x) (right:3≤D.y) (contact:2≤D.w)
    (total:D.z+D.x+D.y+D.w=16):D∈nextShapes:=by
  obtain ⟨z,x,y,w⟩:=D
  change 6≤z at tag;change 3≤x at left;change 3≤y at right;change 2≤w at contact;change z+x+y+w=16 at total
  have test:∀x y:Fin 6,∀w:Fin 5,3≤x.val → 3≤y.val → 2≤w.val → x.val+y.val+w.val≤10 →
     (⟨16-x.val-y.val-w.val,x.val,y.val,w.val⟩:Caps)∈nextShapes:=by decide +kernel
  rw [show z=16-x-y-w by omega]
  exact test ⟨x,by omega⟩ ⟨y,by omega⟩ ⟨w,by omega⟩ left right contact (show x+y+w≤10 by omega)

theorem squareWindow {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (lc:(pureSigns K f c).card=2) (rc:(pureSigns K f (!c)).card=2)
    (left:3≤(actual K f c).x) (right:3≤(actual K f c).y)
    (e:edges (core K.A K.B c) (core K.A K.B (!c))=16):(actual K f c)∈nextShapes:=by
  let D:=actual K f c
  have w:=atLeastTwoContacts ho pref k a b lc rc e
  have total:D.z+D.x+D.y+D.w=16:=((shape K ho pref c (fun p _=>maxDegree _ p) (fun p _=>maxDegree _ p)).1).trans e
  apply sixteenList D _ left right w total
  by_contra! few
  by_cases sorted:D.y≤D.x
  · exact sortedLow ho pref k a b lc rc right sorted w (Nat.le_of_lt_succ few) e
  · have aa:(core K.A K.B (!(!c))).card=9:=by simpa only [Bool.not_not] using a
    have rr:(pureSigns K f (!(!c))).card=2:=by simpa only [Bool.not_not] using lc
    have ee:edges (core K.A K.B (!c)) (core K.A K.B (!(!c)))=16:=by rw [Bool.not_not,symmetric];exact e
    apply sortedLow ho pref k b aa rc rr _ _ _ _ ee
    · rw [actualFlip];exact left
    · rw [actualFlip];change D.x≤D.y;omega
    · rw [actualFlip];exact w
    · rw [actualFlip];exact Nat.le_of_lt_succ few
end Cached8101.Cross.BlockBudget.Fringe18
#print axioms Cached8101.Cross.BlockBudget.Fringe18.squareWindow
