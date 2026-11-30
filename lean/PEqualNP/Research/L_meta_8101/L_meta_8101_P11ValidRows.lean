import PEqualNP.Research.L_meta_8101.L_meta_8101_P11RowRules
namespace Cached8101.Cross.BlockBudget
open SixCore (core taggedInCore)
open ProfileRoute (h v)
open FreeRoute (g b)
attribute [local irreducible] near core vertices pureSigns
set_option maxHeartbeats 1100000
noncomputable def actual (K : Candidate) (f : V→OperandId 20) (c : Bool) : Caps :=
  ⟨edges (tagged f c) (tagged f (!c)),edges (fringe K f c) (tagged f (!c)),
   edges (tagged f c) (fringe K f (!c)),edges (fringe K f c) (fringe K f (!c))⟩
def Within (D C : Caps) : Prop := D.z≤C.z ∧ D.x≤C.x ∧ D.y≤C.y ∧ D.w≤C.w
theorem actualFlip (K : Candidate) (f : V→OperandId 20) (c : Bool) : actual K f (!c)=(actual K f c).flip:=by
  unfold actual Caps.flip; simp only [Bool.not_not]; congr 1 <;> exact symmetric _ _

theorem validRows (K : Candidate) {f : V→OperandId 20} (ho : ∀p,Owns K.A K.B p (f p)) (pref : PrefersSingles K.A K.B f)
    {c : Bool} (R : ProfileRoute K f c) (F : FreeRoute K f c R) {C d r}
    (cap : ∀y∈core K.A K.B (!c),degree (core K.A K.B c) y≤d)
    (row : ∀p∈core K.A K.B c,degree (core K.A K.B (!c)) p≤r) (window : Within (actual K f c) C) :
    (∀s∈labelsAll K f c, primary C d (R.n s) (h K f c s) (v K f c s)) ∧
    (∀s∈freeFor K f c, clear C d r (h K f c s) (v K f c s) (F.t s) (g K f c s) (b K f c s)) := by
  classical
  obtain ⟨z,x,y,w⟩:=window
  have before:=R.totalCharges; have after:=F.totals ho pref
  constructor
  · intro s sj; obtain ⟨nt,_,lim,small⟩:=R.holdBounds ho pref cap s
    exact ⟨⟨nt,lim,small⟩,(Finset.single_le_sum (fun _ _ => Nat.zero_le _) sj).trans (before.1.trans z),
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) sj).trans (before.2.trans x)⟩
  · intro s sf; have clearB:=FreeRoute.clearBounds K f c s; have cut:=F.cuts ho pref s; have lim:=F.limits ho pref s cap row
    exact ⟨clearB.2.2.1.trans (Nat.add_le_add_left y _),clearB.2.2.2.trans (Nat.add_le_add_left w _),
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) sf).trans (after.1.trans z),
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) sf).trans (after.2.trans x),cut.1,cut.2,lim⟩
theorem primaryZero {C d n h v} (h0 : primary C d n h v) : primary C d n h 0:=by
  obtain ⟨⟨a,z,w⟩,b,_⟩:=h0
  exact ⟨⟨a,fun nz => by have s:=z nz; omega,fun nz => by have s:=w nz; omega⟩,b,by simp⟩
theorem clearZero {C d r h v t g b} (cw : clear C d r h v t g b) : clear C d r h 0 t g 0:=by
  obtain ⟨tag,_,en,_,x,y,e,f,i,_⟩:=cw
  refine ⟨tag,by omega,en,by simp,fun two => ?_,fun two => ?_,fun pos => ?_,fun lt => ?_,i,by omega⟩
  · have s:=x two; omega
  · have s:=y (by omega); omega
  · have s:=e pos; omega
  · have s:=f lt; omega
end Cached8101.Cross.BlockBudget
#print axioms Cached8101.Cross.BlockBudget.validRows
