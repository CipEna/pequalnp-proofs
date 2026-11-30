import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SixTests
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17NamedBare
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquareBank
namespace Cached8101.Cross.BlockBudget.Six18
open SixCore (core)
attribute [local irreducible] near core vertices pureSigns actual paired SquareBank17.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1600000
theorem physically {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (alloc:actual K f c=six ∨ actual K f c=seven):
    resultRow (actual K f c) (pureItem R F i) (pureItem R F j):=by
  have bank:BankOK SquareBank17.bound (core K.A K.B c).card 7 5 3 12 6:=by rw [a];exact SquareBank17.checked
  have bound:(actual K f c).z≤12 ∧ (actual K f c).y+(actual K f c).w≤6:=by
    rcases alloc with eq|eq <;> rw [eq] <;> decide
  have data:=Five17.namedBareShore K ho pref c bank (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
    (emptyMode K (Finset.card_eq_zero.mpr nil)) (by rw [k];decide) (by rw [b,k] <;> decide) bound.1 bound.2 ij pair nil R F
  dsimp only at data
  rw [a,b,k] at data
  obtain ⟨rr,ss,fit,tag⟩:=data
  rcases alloc with eq|eq <;> rw [eq] at rr ss fit tag ⊢
  · exact allSix _ (Z6.checked rr ss fit tag)
  · exact allSeven _ (Z7.checked rr ss fit tag)
end Cached8101.Cross.BlockBudget.Six18
