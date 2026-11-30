import PEqualNP.Research.L_meta_8101.L_meta_8101_P19ClearPacking
import PEqualNP.Research.L_meta_8101.L_meta_8101_P18EqualityExample
namespace Cached8101.Cross.Reserve19
open SixCore (core)
open EqualityExample18 (points lines tagPoints tagLines fringePoints fringeLines)

def fourLines:Finset V:={37,38,39,23}

theorem exampleSeparated {K f c} (ho:∀p,Owns K.A K.B p (f p)) (pref:PrefersSingles K.A K.B f)
    (lc:core K.A K.B c=lines) (rc:core K.A K.B (!c)=points)
    (lt:tagged f c=tagLines) (rt:tagged f (!c)=tagPoints)
    (palette:(freeFor K f c).card≤2):False:=by
  have k:(paired f).card=6:=by rw [←taggedCount ho c,lt];decide +kernel
  have clear:fourLines⊆clearOf (core K.A K.B c) (fringe K f (!c)):=by
    rw [lc,fringe,rc,rt];decide +kernel
  have sep:∀m∈tagged f (!c),(fourLines∩near m).card≤1:=by rw [rt];decide +kernel
  have fr:(fourLines\tagged f c).card≤2:=by rw [lt];decide +kernel
  have bound:=clearPacking ho pref clear sep fr (by omega)
  have sz:fourLines.card=4:=by decide +kernel
  omega
end Cached8101.Cross.Reserve19
#print axioms Cached8101.Cross.Reserve19.exampleSeparated
