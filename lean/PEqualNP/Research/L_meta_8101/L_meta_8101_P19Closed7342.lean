import PEqualNP.Research.L_meta_8101.L_meta_8101_P19NarrowPair
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19KeyBridge
import PEqualNP.Research.L_meta_8101.L_meta_8101_P19Empty7342
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
open Cross7342
attribute [local irreducible] core near vertices pureSigns actual SquareBank17.bound Five17.Valid Five17.TagFit Fits
attribute [local irreducible] Bank7342.numbered Rows19.D7342.T Bank7342.lists
attribute [local irreducible] List.all List.map List.any List.flatMap panels testWith fastTest fastTest7 sigOf signature compatible
set_option maxHeartbeats 450000

theorem lookup7342L (t:Key) (o:ordered t.r t.s t.E) (h:light 7 (sigOf Rows19.D7342.D t))
      (ok: Five17.Valid 6 3 Rows19.D7342.D t.r ∧ Five17.Valid 6 3 Rows19.D7342.D t.s ∧
         Fits SquareBank17.bound 9 6 3 0 Rows19.D7342.D t.r t.s zero ∧ Five17.TagFit SquareBank17.bound 6 3 0 Rows19.D7342.D t.r t.s zero ∧
         alignFit Rows19.D7342.D t.r t.s ∧ legal t.E.u ∧ legal t.E.v ∧ legal t.E.w ∧ ownerFit Rows19.D7342.D t.r t.s t.E):
      ∃i,(t,i)∈Bank7342.numbered:=by
    obtain ⟨va,vb,fits,tag,ag,u,v,w,owner⟩:=ok
    exact indexed7 (t:=t) (D:=Rows19.D7342.D) (rows:=Rows19.D7342.T) (numbers:=Bank7342.numbered)
      Bank7342.catalogOK (Rows19.D7342.checked va vb fits tag) o h ag u v w owner
theorem lookup7342R (t:Key) (o:ordered t.r t.s t.E) (h:light 7 (sigOf Rows19.D7432.D t))
      (ok: Five17.Valid 6 3 Rows19.D7432.D t.r ∧ Five17.Valid 6 3 Rows19.D7432.D t.s ∧
         Fits SquareBank17.bound 9 6 3 0 Rows19.D7432.D t.r t.s zero ∧ Five17.TagFit SquareBank17.bound 6 3 0 Rows19.D7432.D t.r t.s zero ∧
         alignFit Rows19.D7432.D t.r t.s ∧ legal t.E.u ∧ legal t.E.v ∧ legal t.E.w ∧ ownerFit Rows19.D7432.D t.r t.s t.E):
      ∃i,(t,i)∈Bank7432.numbered:=by
    obtain ⟨va,vb,fits,tag,ag,u,v,w,owner⟩:=ok
    exact indexed7 (t:=t) (D:=Rows19.D7432.D) (rows:=Rows19.D7432.T) (numbers:=Bank7432.numbered)
      Bank7432.catalogOK (Rows19.D7432.checked va vb fits tag) o h ag u v w owner

theorem closedOff {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):actual K f c≠Rows19.D7342.D:=by
  intro eq
  obtain ⟨l,r,lo,ro,ll,rr,lf,rf,poss⟩:=physicalNarrow ho pref k a b p q eq SquareBank17.checked (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨i,im⟩ :=lookup7342L l lo ll lf
  obtain ⟨j,jm⟩ :=lookup7342R r ro rr rf
  have le:panels Rows19.D7342.D l.r l.s=Bank7342.lists i:=Bank7342.valid _ im
  have re:panels Rows19.D7432.D r.r r.s=Bank7432.lists j:=Bank7432.valid _ jm
  change fitsBoth Rows19.D7342.D l r (panels Rows19.D7342.D l.r l.s) (panels Rows19.D7432.D r.r r.s)=true at poss
  have yes:=congrArg₂ (fun A B=>fitsBoth Rows19.D7342.D l r A B) le re
  have passed:=yes.symm.trans poss
  exact tableContradiction (predicate:=fitsBoth Rows19.D7342.D)
    (L:=Bank7342.numbered) (R:=Bank7432.numbered) (V:=Bank7342.lists) (U:=Bank7432.lists) empty im jm passed
theorem closedOffBoth {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (a:(core K.A K.B c).card=9) (b:(core K.A K.B (!c)).card=9)
    (p:(pureSigns K f c).card=2) (q:(pureSigns K f (!c)).card=2):
    actual K f c≠Rows19.D7342.D ∧ actual K f c≠Rows19.D7432.D:=by
  refine ⟨closedOff ho pref k a b p q,?_⟩
  intro eq;apply closedOff ho pref k b (by rwa [Bool.not_not]) q (by rwa [Bool.not_not])
  rw [actualFlip,eq];rfl
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.closedOff
