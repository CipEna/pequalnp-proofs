import PEqualNP.Research.L_meta_8101.L_meta_8101_P18D10
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18D11
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18D12
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18Obligations
import PEqualNP.Research.L_meta_8101.L_meta_8101_P17SquarePhysical
namespace Cached8101.Cross.BlockBudget.Fringe18
open SixCore (core)
open ProfileRoute (h v)
open Scheme18
attribute [local irreducible] near core vertices pureSigns actual paired SquareBank17.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1400000

def offered (D:Caps):Prop:=D=D10.D ∨ D=D11.D ∨ D=D12.D

theorem sevenProfile {K f c i j m} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=7) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (limit:Allowed K f c 1) (ij:i≠j) (pair:pureSigns K f c={i,j}) (one:mixed K f c={m})
    (R:ProfileRoute K f c) (F:FreeRoute K f c R) (casesD:offered (actual K f c)):
    small (actual K f c) (pureItem R F i) (pureItem R F j) (mixItem R F m) (v K f c m):=by
  classical
  have bank:BankOK SquareBank17.bound (core K.A K.B c).card 7 5 3 12 6:=by rw [a];exact SquareBank17.checked
  have bound:(actual K f c).z≤12 ∧ (actual K f c).y+(actual K f c).w≤6:=by
    rcases casesD with eq|eq|eq <;> rw [eq] <;> decide
  have data:=Five17.namedFullShore K ho pref c bank (fun q _=>maxDegree _ q) (fun q _=>maxDegree _ q)
      limit k.le (by rw [b,k];decide) bound.1 bound.2 ij pair one R F
  rw [a,b,k] at data
  obtain ⟨rr,ss,ll,fit,tag⟩:=data
  have fr:(fringe K f c).card=2:=by rw [fringeCount ho pref,a,k]
  have v2:v K f c m≤2:=(Finset.card_le_card (Finset.inter_subset_left : fringeHeld K f c m⊆fringe K f c)).trans fr.le
  obtain ⟨cover,charge⟩:=physical ho pref ij pair one R F
  rw [fr] at cover
  rcases casesD with eq|eq|eq <;> rw [eq] at rr ss ll fit tag charge ⊢
  · exact D10.checked rr ss ll fit tag v2 cover charge
  · exact D11.checked rr ss ll fit tag v2 cover charge
  · exact D12.checked rr ss ll fit tag v2 cover charge

theorem lowExtra {K f c i j m} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (pair:pureSigns K f c={i,j}) (one:mixed K f c={m}) (R:ProfileRoute K f c) (F:FreeRoute K f c R)
    (oneSide:side (pureItem R F i) (pureItem R F j) ∨ side (pureItem R F j) (pureItem R F i)):
    (v K f c m<(fringe K f c).card → ∃s∈unpairedCoreSigns K f (!c), h K f (!c) s≤1) ∧
    (v K f c m=0 → ∀s∈unpairedCoreSigns K f (!c), h K f (!c) s≤1):=by
  classical
  have thin (p) (pu:p∈fringe K f c) (out:p∉fringeHeld K f c m):h K f (!c) (f p)≤1:=by
    rcases oneSide with ⟨many,empty⟩|⟨many,empty⟩
    · exact thinUnlessMixed ho pref pu pair one many empty out
    · exact thinUnlessMixed ho pref pu (pair.trans (Finset.pair_comm i j)) one many empty out
  have owner:unpairedCoreSigns K f (!c)=(fringe K f c).image f:=by unfold unpairedCoreSigns fringe;rw [Bool.not_not]
  constructor
  · intro fewer
    have bad:¬fringe K f c⊆fringeHeld K f c m:=fun sub=>Nat.not_le_of_gt fewer (Finset.card_le_card sub)
    obtain ⟨p,pu,out⟩:=Finset.not_subset.mp bad
    exact ⟨f p,owner ▸ Finset.mem_image_of_mem f pu,thin p pu out⟩
  · intro zero s hs
    rw [owner] at hs;obtain ⟨p,pu,rfl⟩:=Finset.mem_image.mp hs
    exact thin p pu (by rw [Finset.card_eq_zero.mp zero];exact Finset.notMem_empty _)
end Cached8101.Cross.BlockBudget.Fringe18
