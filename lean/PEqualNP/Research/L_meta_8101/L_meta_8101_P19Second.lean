import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Compatibility
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Test6343
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Test6433
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Six18 (dep)
attribute [local irreducible] core near vertices pureSigns actual FourBank18.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1800000

theorem second {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):actual K f c≠Rows19.D6343.D:=by
  intro eq
  have flip:actual K f (!c)=Rows19.D6433.D:=by rw [actualFlip,eq];rfl
  have aa:(core K.A K.B (!(!c))).card=9:=by rwa [Bool.not_not]
  have pp:(pureSigns K f (!(!c))).card=2:=by rwa [Bool.not_not]
  obtain ⟨r,s,E,L⟩:=links ho pref k a b p q eq FourBank18.checked (by decide) (by decide) (by decide)
  obtain ⟨u,v,F,H⟩:=links ho pref k b aa q pp flip FourBank18.checked (by decide) (by decide) (by decide)
  have lm:=Rows19.D6343.checked L.left L.right L.fit L.tag
  have rm:=Rows19.D6433.checked H.left H.right H.fit H.tag
  have lc:=fromFast ((List.all_eq_true.mp Test6343.table) _ lm) L.aligned L.u L.v L.w L.owners
  have rc:=fromFast ((List.all_eq_true.mp Test6433.table) _ rm) H.aligned H.u H.v H.w H.owners
  have comp:=linkedCompatible L H eq flip
  obtain ⟨ll,rr⟩:=bothLight comp
  simp only [leftClause,decide_eq_true ll,Bool.not_true,Bool.false_or,List.all_eq_true] at lc
  simp only [rightClause,decide_eq_true rr,Bool.not_true,Bool.false_or,List.any_eq_true] at rc
  obtain ⟨label,mem,ok⟩:=rc
  have bad:=lc label mem
  have good:=weakened comp (of_decide_eq_true ok)
  simp only [decide_eq_true good,Bool.not_true] at bad
  exact Bool.noConfusion bad
theorem secondBoth {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):
    actual K f c≠Rows19.D6343.D ∧ actual K f c≠Rows19.D6433.D:=by
  refine ⟨second ho pref k a b p q,?_⟩
  intro eq
  apply second ho pref k b (by rwa [Bool.not_not]) q (by rwa [Bool.not_not])
  rw [actualFlip,eq];rfl
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.secondBoth
