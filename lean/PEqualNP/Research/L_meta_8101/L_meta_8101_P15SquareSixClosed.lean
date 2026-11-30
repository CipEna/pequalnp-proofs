import PEqualNP.Research.L_meta_8101.L_meta_8101_P15RouteWing
import PEqualNP.Research.L_meta_8101.L_meta_8101_P15SquareSixActual
namespace Cached8101.Cross.BlockBudget.SquareSix
open SixCore (core)
attribute [local irreducible] core vertices near pureSigns
set_option maxHeartbeats 1000000
theorem oneWing {K f S c} (C:State K f S c 6 9 9 2 2 0 D) (R:ProfileRoute K f c):
    Nonempty (Wing (tagged f c) (fringe K f c) (fringe K f (!c)) R.toPacking.mate):=by
  obtain ⟨F⟩:=blockedFreeRoute K C.owns C.prefers R
  obtain ⟨i,j,ne,pair,s,l⟩:=actualPair C R F
  exact routeWing C.owns C.prefers (Finset.card_eq_zero.mp C.mixedSize) R F ne pair s l
theorem mateBack {K f c} (ho:∀v,Owns K.A K.B v (f v)) (R:ProfileRoute K f c) (L:ProfileRoute K f (!c))
    (p) (pt:p∈tagged f c):L.toPacking.mate (R.toPacking.mate p)=p:=by
  let y:=R.toPacking.mate p
  have yt:y∈tagged f (!c):=R.toPacking.mates p pt
  have bt:=L.toPacking.mates y yt
  have bc:=mem_sameColor.mp (Finset.mem_filter.mp bt).1
  have pc:=mem_sameColor.mp (Finset.mem_filter.mp pt).1
  exact sameOwnerInjective ho (by simpa only [Bool.not_not,pc] using bc) ((L.same y yt).trans (R.same p pt))
attribute [local irreducible] tagged fringe labelsAll
theorem crossBetween {K f} (ho:∀v,Owns K.A K.B v (f v))
    (R:ProfileRoute K f false) (L:ProfileRoute K f true)
    (W:Wing (tagged f false) (fringe K f false) (fringe K f true) R.toPacking.mate)
    (B:Wing (tagged f true) (fringe K f true) (fringe K f false) L.toPacking.mate):
    8≤(actual K f false).z:=
  Wing.eight W B R.toPacking.mates (mateBack ho R L) L.toPacking.mates (mateBack ho L R)
private theorem closeFalse {K f S} (C:State K f S false 6 9 9 2 2 0 D):False:=by
  obtain ⟨R⟩:=getProfile K C.owns C.prefers false
  obtain ⟨L⟩:=getProfile K C.owns C.prefers true
  obtain ⟨W⟩:=oneWing C R
  have opposite:State K f S true 6 9 9 2 2 0 D:=C.flip
  obtain ⟨B⟩:=oneWing opposite L
  have e:=crossBetween C.owns R L W B
  rw [C.allocation] at e;exact (by decide : ¬8≤D.z) e
theorem closed {K f S c} (C:State K f S c 6 9 9 2 2 0 D):False:=by
  cases c with
  | false => exact closeFalse C
  | true => exact closeFalse C.flip
end Cached8101.Cross.BlockBudget.SquareSix
#print axioms Cached8101.Cross.BlockBudget.SquareSix.closed
