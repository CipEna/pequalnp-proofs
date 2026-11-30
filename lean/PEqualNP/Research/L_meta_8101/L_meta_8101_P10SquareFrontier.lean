import PEqualNP.Research.L_meta_8101.L_meta_8101_P10SquareBound
import PEqualNP.Research.L_meta_8101.L_meta_8101_P10WidePalette
namespace Cached8101.Cross
open SixCore (core taggedInCore)
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 750000
theorem squareNinePastThirteen (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f)
    {S} (tight : Matching.TightSet K (paired f).card S) (c : Bool)
    (k : (paired f).card=9) (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) :
    14≤edges (core K.A K.B c) (core K.A K.B (!c)) ∧
      2≤(pureSigns K f c).card ∧ 2≤(pureSigns K f (!c)).card := by
  have all (s) : (core K.A K.B s).card=(paired f).card := by
    by_cases eq : s=c
    · exact eq ▸ a.trans k.symm
    · exact (boolOpposite (Ne.symm eq)) ▸ b.trans k.symm
  have full (s) : core K.A K.B s=tagged f s:=(Finset.eq_of_subset_of_card_le (taggedInCore ho pref s) (by rw [all,taggedCount ho])).symm
  have two (s) : 2≤(pureSigns K f s).card:=by
    obtain ⟨x,xt⟩:=Finset.card_pos.mp (show 0<(tagged f s).card by rw [taggedCount ho,k]; decide)
    obtain ⟨j,jp,_⟩:=corePureSign K ho (taggedInCore ho pref s xt)
    have pos : 0<(pureSigns K f s).card:=Finset.card_pos.mpr ⟨j,jp⟩
    by_contra! lo; exact uniqueNineSquareImpossible K ho pref tight s k full (by omega)
  refine ⟨?_,two c,two (!c)⟩
  by_contra! low
  have h:=(squareTwelve K ho pref all c).1 k (by omega)
  have parts:=partsCount K ho c
  have p:=two c; have q:=two (!c)
  have z : edges (tagged f c) (tagged f (!c))≤13:=by rw [←full,←full]; omega
  have zz : edges (tagged f (!c)) (tagged f (!(!c)))≤13:=by rw [Bool.not_not,symmetric]; exact z
  obtain ⟨U,D,big,C⟩:=fullSquareCrown ho pref c full k z (by omega) (by omega)
  obtain ⟨W,E,small,B⟩:=fullSquareCrown ho pref (!c) full k zz (by omega) (by rw [mixed_swap]; omega)
  exact crownsCollide C B ho pref (by omega)

end Cached8101.Cross
#print axioms Cached8101.Cross.squareNinePastThirteen
