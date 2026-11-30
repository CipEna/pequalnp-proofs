import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Any
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19KeyBridge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Empty7333
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Bank7333
attribute [local irreducible] core near vertices pureSigns actual SquareBank17.bound Five17.Valid Five17.TagFit Fits
attribute [local irreducible] Bank7333.numbered Rows19.D7333.T Bank7333.lists
attribute [local irreducible] List.all List.map List.any List.flatMap panels testWith fastTest fastTest7 sigOf signature compatible
set_option maxHeartbeats 450000

theorem lookup7333 (t:Key) (o:ordered t.r t.s t.E) (h:light 7 (sigOf Rows19.D7333.D t))
      (ok: Five17.Valid 6 3 Rows19.D7333.D t.r ∧ Five17.Valid 6 3 Rows19.D7333.D t.s ∧
         Fits SquareBank17.bound 9 6 3 0 Rows19.D7333.D t.r t.s zero ∧ Five17.TagFit SquareBank17.bound 6 3 0 Rows19.D7333.D t.r t.s zero ∧
         alignFit Rows19.D7333.D t.r t.s ∧ legal t.E.u ∧ legal t.E.v ∧ legal t.E.w ∧ ownerFit Rows19.D7333.D t.r t.s t.E):
      ∃i,(t,i)∈numbered:=by
    obtain ⟨va,vb,fits,tag,ag,u,v,w,owner⟩:=ok
    exact indexed7 (t:=t) (D:=Rows19.D7333.D) (rows:=Rows19.D7333.T) (numbers:=Bank7333.numbered)
      Bank7333.catalogOK (Rows19.D7333.checked va vb fits tag) o h ag u v w owner

theorem closedSeven {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):actual K f c≠Rows19.D7333.D:=by
  intro eq
  obtain ⟨l,r,lo,ro,ll,rr,lf,rf,poss⟩:=physicalAny ho pref k a b p q eq SquareBank17.checked (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨i,im⟩ :=lookup7333 l lo ll lf
  obtain ⟨j,jm⟩ :=lookup7333 r ro rr rf
  have le:panels Rows19.D7333.D l.r l.s=lists i:=valid _ im
  have re:panels Rows19.D7333.D r.r r.s=lists j:=valid _ jm
  change potential Rows19.D7333.D l r (panels Rows19.D7333.D l.r l.s) (panels Rows19.D7333.D r.r r.s)=true at poss
  have yes:=congrArg₂ (fun A B=>potential Rows19.D7333.D l r A B) le re
  have passed:=yes.symm.trans poss
  exact tableContradiction (predicate:=potential Rows19.D7333.D)
    (L:=Bank7333.numbered) (R:=Bank7333.numbered) (V:=Bank7333.lists) (U:=Bank7333.lists) empty im jm passed
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.closedSeven
