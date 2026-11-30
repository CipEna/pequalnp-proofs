import PEqualNP.Research.L_meta_8101.L_meta_8101_P19PhysicalState
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Test6352
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Test6532
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Six18 (dep)
attribute [local irreducible] core near vertices pureSigns actual FourBank18.bound Five17.Valid Fits Five17.TagFit
set_option maxHeartbeats 1800000

theorem asymmetric {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):actual K f c≠Rows19.D6352.D:=by
  intro eq
  have flip:actual K f (!c)=Rows19.D6532.D:=by rw [actualFlip,eq];rfl
  have aa:(core K.A K.B (!(!c))).card=9:=by rwa [Bool.not_not]
  have pp:(pureSigns K f (!(!c))).card=2:=by rwa [Bool.not_not]
  obtain ⟨r,s,E,L⟩:=extract ho pref k a b p q eq FourBank18.checked (by decide) (by decide) (by decide)
  obtain ⟨u,v,F,H⟩:=extract ho pref k b aa q pp flip FourBank18.checked (by decide) (by decide) (by decide)
  have lm:=Rows19.D6352.checked L.left L.right L.fit L.tag
  have rm:=Rows19.D6532.checked H.left H.right H.fit H.tag
  have l:=fromFast ((List.all_eq_true.mp Test6352.table) _ lm) L.aligned L.u L.v L.w L.owners
  have h:=fromTest ((List.all_eq_true.mp Test6532.table) _ rm) H.aligned H.u H.v H.w H.owners
  have impossible:¬starRoom Rows19.D6352.D r s E:=of_decide_eq_true l
  have rich:within Rows19.D6532.D u v F → 1 ≤ incoming Rows19.D6532.D u v 3:=of_decide_eq_true h
  have right:=withinActual (K:=K) H.outward
  rw [flip] at right
  have high:1≤dep f c 3:=by simpa only [Bool.not_not] using (rich right).trans (H.inward 3)
  have allow:=roomActual (K:=K) L.outward high
  rw [eq] at allow;exact impossible allow

theorem asymmetricBoth {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):
    actual K f c≠Rows19.D6352.D ∧ actual K f c≠Rows19.D6532.D:=by
  refine ⟨asymmetric ho pref k a b p q,?_⟩
  intro eq
  apply asymmetric ho pref k b (by rwa [Bool.not_not]) q (by rwa [Bool.not_not])
  rw [actualFlip,eq];rfl
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.asymmetricBoth
