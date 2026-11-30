import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ColumnModel
namespace Cached8101.Cross.BlockBudget.Owner19
open SixCore (core)
def itemCode (r:Item):Nat:=(((((r.n*8+r.h)*8+r.v)*8+r.t)*8+r.g)*8+r.b)
def ownCode (u:Owner):Nat:=u.n*8+u.h
def ordered (r s:Item) (E:Extras):Prop:=itemCode r≤ itemCode s ∧ ownCode E.u≤ ownCode E.v ∧ ownCode E.v≤ ownCode E.w
instance (r s E):Decidable (ordered r s E):=by unfold ordered;infer_instance
structure Key where
  r:Item
  s:Item
  E:Extras
deriving DecidableEq
def sigOf (D:Caps) (k:Key):Sig:=signature D k.r k.s k.E
def penOK (D:Caps) (k:Key):Prop:=
  (k.E.u.n=k.E.u.h ∧ k.E.v.n=k.E.v.h ∧ k.E.w.n=k.E.w.h) →
    penalty 6 1 k.r k.s+penalty 6 1 k.s k.r≤D.x
instance (D k):Decidable (penOK D k):=by unfold penOK;infer_instance
theorem sortRoutes {K f c} (P:Routes K f c):∃Q:Routes K f c,itemCode Q.left≤ itemCode Q.right:=by
  by_cases h:itemCode P.left≤ itemCode P.right
  · exact ⟨P,h⟩
  · exact ⟨⟨P.j,P.i,P.ij.symm,P.pair.trans (Finset.pair_comm ..),P.nil,P.R,P.F,P.agree⟩,(Nat.le_of_not_ge h)⟩
def Frame.applySwap {U} (J:Frame U) (a b:Fin 3):Frame U:=
  ⟨fun i=>J.p (Equiv.swap a b i),J.inj.comp (Equiv.swap a b).injective,by
    apply Eq.trans _ J.image;ext u
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨i,m⟩=>⟨_,m⟩,fun ⟨i,m⟩=>⟨Equiv.swap a b i,by simpa using m⟩⟩⟩
theorem sortedFrame {U} (J:Frame U) (g:V→Nat):∃H:Frame U,g (H.p 0)≤g (H.p 1) ∧ g (H.p 1)≤g (H.p 2):=by
  let A:=if g (J.p 0)≤g (J.p 1) then J else J.applySwap 0 1
  let B:=if g (A.p 1)≤g (A.p 2) then A else A.applySwap 1 2
  let C:=if g (B.p 0)≤g (B.p 1) then B else B.applySwap 0 1
  refine ⟨C,?_⟩
  have a:g (A.p 0)≤g (A.p 1):=by dsimp [A];split <;> simp_all [Frame.applySwap,Equiv.swap_apply_def] <;> omega
  have b:g (B.p 1)≤g (B.p 2) ∧ g (B.p 0)≤g (B.p 2):=by
    dsimp only [B];split <;> simp_all [Frame.applySwap,Equiv.swap_apply_def] <;> omega
  dsimp only [C];split <;> simp_all [Frame.applySwap,Equiv.swap_apply_def] <;> omega

theorem actualPenalty {K f c U D} (P:Routes K f c) (J:Frame U) (side:U=fringe K f (!c))
    (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (k:(paired f).card=6) (eq:actual K f c=D) (thin:∀u∈U,degree (fringe K f c) u≤1):
    penOK D ⟨P.left,P.right,extrasFor P J⟩:=by
  rintro ⟨a,b,d⟩
  obtain ⟨_,_,_,three⟩:=frameOwned J side ho
  have full (s) (sm:s∈unpairedCoreSigns K f c):ProfileRoute.h K f c s=P.R.n s:=by
    rw [three] at sm;simp only [Finset.mem_insert,Finset.mem_singleton] at sm
    rcases sm with rfl|rfl|rfl;exact a.symm;exact b.symm;exact d.symm
  have result:=singleBudget ho pref P.agree P.ij P.pair P.nil full (fun u um=>thin u (side.symm.subset um))
  dsimp only at result;rw [eq,k] at result;exact result
end Cached8101.Cross.BlockBudget.Owner19
#print axioms Cached8101.Cross.BlockBudget.Owner19.actualPenalty
