import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Contact7
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18SixPhysical
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
attribute [local irreducible] near core vertices pureSigns actual paired SquareBank17.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1400000
abbrev contactD:Caps:=Six18.Contact7.D
def starProfile (wide rest:Item):Prop:=wide.n=0 ∧ wide.t=5 ∧ wide.g=1 ∧ wide.b=0 ∧ rest.n=1 ∧ 1≤rest.g ∧ 2≤rest.b
instance (w r):Decidable (starProfile w r):=by unfold starProfile;infer_instance
theorem contactProfile {K f c i j} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (ij:i≠j) (pair:pureSigns K f c={i,j}) (nil:mixed K f c=∅)
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (eq:actual K f c=contactD):
    ∃w l:OperandId 20,w≠l ∧ pureSigns K f c={w,l} ∧ starProfile (pureItem R F w) (pureItem R F l):=by
  have bank:BankOK SquareBank17.bound (core K.A K.B c).card 7 5 3 12 6:=by rw [a];exact SquareBank17.checked
  have data:=Five17.namedBareShore K ho pref c bank (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
    (emptyMode K (Finset.card_eq_zero.mpr nil)) (by rw [k];decide) (by rw [b,k] <;> decide) (by rw [eq];decide)
    (by rw [eq];decide) ij pair nil R F
  dsimp only at data;rw [a,b,k,eq] at data
  obtain ⟨rr,ss,fit,tag⟩:=data
  have yes:=Six18.Contact7.checked rr ss fit tag
  have alt:=(by decide +kernel : ∀v∈Six18.Contact7.T,starProfile v.1 v.2 ∨ starProfile v.2 v.1) _ yes
  rcases alt with ws|sw
  · exact ⟨i,j,ij,pair,ws⟩
  · exact ⟨j,i,ij.symm,pair.trans (Finset.pair_comm _ _),sw⟩
end Cached8101.Cross.BlockBudget.Fringe18
