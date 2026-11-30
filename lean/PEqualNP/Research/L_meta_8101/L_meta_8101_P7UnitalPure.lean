import PEqualNP.Research.L_meta_8101.L_meta_8101_P7EvenCrossings
import PEqualNP.Research.L_meta_8101.L_meta_8101_P7NineStrict
namespace Cached8101.Cross
open SixCore (core coreMem taggedInCore)
open Restricted
attribute [local irreducible] core near vertices pureSigns
set_option maxHeartbeats 500000
theorem nineAtLeastEleven (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B c).card=9) (b : (core K.A K.B (!c)).card=9) :
    11≤edges (core K.A K.B c) (core K.A K.B (!c)) := by
  have ap : core K.A K.B c⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : core K.A K.B (!c)⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have z := noTenInPlane ap bp a b
  have t := nineStrict K ho pref a b
  omega

/-- At (9,10) and twelve crossings, the nine-point shore also needs
at least two pure signs. Only one of the ten lines is a trisecant. -/
theorem smallTwelveNeedsTwo (K : Candidate) {f : V→OperandId 20}
    (ho : ∀v,Owns K.A K.B v (f v)) (pref : PrefersSingles K.A K.B f) {c}
    (a : (core K.A K.B (!c)).card=9) (b : (core K.A K.B c).card=10)
    (eq : edges (core K.A K.B (!c)) (core K.A K.B c)=12) : 2≤(pureSigns K f (!c)).card := by
  classical
  let A := core K.A K.B (!c)
  let B := core K.A K.B c
  have ap : A⊆sameColor (!c) := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp : B⊆sameColor c := fun _ h => mem_sameColor.mpr (coreMem.mp h).1
  have bp' : B⊆sameColor (!(!c)) := by simpa only [Bool.not_not] using bp
  obtain ⟨deg,one⟩ := twelvePencils ap bp' a b eq
  simp only [Bool.not_not] at deg
  have positive : 0<(pureSigns K f (!c)).card := by
    obtain ⟨p,pm⟩ := Finset.card_pos.mp (show 0<A.card by change A.card=9 at a; omega)
    obtain ⟨s,sm,_⟩ := corePureSign K ho pm
    exact Finset.card_pos.mpr ⟨s,sm⟩
  by_contra! few
  obtain ⟨fr⟩ := NineAxes.frameOfPure K ho (show (pureSigns K f (!c)).card=1 by omega)
  have maximum (y) (yc : color y=c) : degree A y≤3 := by have h := deg y (mem_sameColor.mpr yc); omega
  have sub : tagged f c⊆B.filter (fun y => degree A y=3) := by
    intro m mt
    have md := taggedInCore ho pref c mt
    have mc : color m=c := (coreMem.mp md).1
    obtain ⟨p,pc,pm,_⟩ := tagPartner ho mt
    have pt : p∈tagged f (!c) := Finset.mem_filter.mpr ⟨mem_sameColor.mpr pc,pm ▸ (Finset.mem_filter.mp mt).2⟩
    have lim := taggedLoad K ho pref fr pt mc pm.symm maximum
    change A.card≤1+degree A m+2*3 at lim
    have profile := deg m (mem_sameColor.mpr mc)
    exact Finset.mem_filter.mpr ⟨md,by change A.card=9 at a; omega⟩
  have total := Finset.card_le_card sub
  change (tagged f c).card≤frequency A B 3 at total
  have t := taggedCount ho c; have six := allAtLeastSix K ho pref
  omega
end Cached8101.Cross
#print axioms Cached8101.Cross.nineAtLeastEleven
#print axioms Cached8101.Cross.smallTwelveNeedsTwo

